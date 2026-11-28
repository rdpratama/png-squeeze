// PNG Squeeze — a lossless PNG re-encoder for 1280x720 screenshots.
//
// main.ts at the repository root, run as `node /bot/main.ts` on Node 22.
// It reads /input/<id>/image.png for each instance of a set and writes
// /output/<id>/image.png, losslessly, in as few bytes as it can.
//
// Pipeline, all from a prose specification of the task (no copied code):
//   1. decode the input PNG to RGBA (general decoder: any filter, any of
//      the accepted colour types);
//   2. reduce the colour type: palette when the image holds at most 256
//      colours (ordered by count and by luminance), grey / grey+alpha when
//      every pixel is grey, RGB / RGBA otherwise, with a single transparent
//      colour keyed by tRNS instead of an alpha channel when possible;
//   3. screen every form with every filter choice (fixed filters, the
//      minimum-sum and fewest-distinct-pairs heuristics, and brute force:
//      each row's filter weighed by a real deflate of that row after the
//      32 KiB written before it), keeping the smallest by zlib level 6;
//   4. re-encode the winner with a from-scratch optimal-parse DEFLATE
//      (hash-chain LZ77, dynamic-programming parse, length-limited Huffman
//      costs refined over two passes, fixed-size blocks).
// Deterministic: fixed work budgets only — no clock, no randomness, no
// environment-dependent variation — so two runs write byte-identical files.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

// ---------------------------------------------------------------- PNG codec

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

/** Decode a PNG the contest accepts into {width, height, rgba}. */
function decodePng(bytes) {
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(`${type} CRC`);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') {
      palette = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      ended = true;
    } else {
      throw new Error(`unexpected chunk ${type}`);
    }
  }
  if (!header || idat.length === 0) throw new Error('incomplete PNG');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  if (raw.length !== height * (stride + 1)) throw new Error('bad IDAT length');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
      }
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error(`bad filter ${ft}`);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ------------------------------------------------------- colour-type analysis

function wordsOf(rgba) {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}

/** What the image holds: opaque?, grey?, and its colours when at most 256. */
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.keys()].map((c) => {
        const b = new Uint8Array(Uint32Array.of(c).buffer);
        return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
      });
  return { opaque, grey, colours };
}

/** The one fully transparent value the image may key by tRNS (null if none). */
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

/** The forms an image can be written in: each {colourType, bpp, samples, plte, trns, filters}. */
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0]],
      ['luminance', [0, 'minsum', 'brute']],
    ]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'] });
  return forms;
}

// ------------------------------------------------------------------ filtering

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

/**
 * The raw data of an image of `samples`, each row behind its filter byte, by
 * `choice`: a filter type (0-4) for every row, or 'minsum', 'pairs', 'brute'.
 */
function filtered(samples, width, height, bpp, choice, raw = new Uint8Array(height * (width * bpp + 1))) {
  const stride = width * bpp;
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

const SCREEN = { level: 6, memLevel: 8 };
const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

/** The screen's winner for an image: its form, filter choice and filtered data. */
function screen(rgba, width, height) {
  let best = null;
  let spare = null;
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice, spare !== null && spare.length === size ? spare : new Uint8Array(size));
      spare = null;
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, choice, data, bytes };
      } else spare = data;
    }
  }
  return best;
}

// ---------------------------------------------------------- optimal DEFLATE
//
// A from-scratch optimal-parse DEFLATE encoder in the manner of zopfli:
// hash-chain LZ77 matching, a dynamic-programming parse scored by
// length-limited Huffman code lengths, refined over two passes, in
// fixed-size blocks. Deterministic: every budget is a fixed constant.

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// Length-code boundaries: the lengths whose code (or extra-bit count) changes.
const LEN_BOUNDS = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];

function lenSymbol(len) {
  if (len === 258) return 285;
  let lo = 0;
  let hi = 28;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return 257 + lo;
}

function distSymbol(dist) {
  let lo = 0;
  let hi = 29;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 144; i++) FIXED_LIT_LEN[i] = 8;
for (let i = 144; i < 256; i++) FIXED_LIT_LEN[i] = 9;
for (let i = 256; i < 280; i++) FIXED_LIT_LEN[i] = 7;
for (let i = 280; i < 288; i++) FIXED_LIT_LEN[i] = 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

/**
 * Length-limited Huffman code lengths from symbol frequencies, max length
 * `maxLen`. First a two-queue Huffman tree; when its longest code fits,
 * that is the answer. When it does not, the package-merge algorithm
 * (Larmore & Hirschberg): sort the symbols by frequency; repeat maxLen-1
 * times — package the list into consecutive pairs (dropping the last when
 * odd) and merge the packages with the singletons, keeping the 2m-2
 * cheapest; the length of a symbol is then its total multiplicity over
 * the final list's items (a package is a multiset: a symbol packaged in
 * twice counts twice). The result is a complete prefix code (Kraft sum
 * exactly 1) with no length over maxLen.
 */
function huffmanLengths(freqs, maxLen) {
  const n = freqs.length;
  const lengths = new Uint8Array(n);
  const active = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) active.push(i);
  const m = active.length;
  if (m === 0) return lengths;
  if (m === 1) {
    lengths[active[0]] = 1;
    return lengths;
  }
  if (m === 2) {
    lengths[active[0]] = 1;
    lengths[active[1]] = 1;
    return lengths;
  }
  // A code with m symbols needs maxLen >= ceil(log2(m)) to exist at all;
  // (in this program m and maxLen always satisfy that — 288 symbols at 15,
  // 30 at 15, 19 at 7 — but never emit an invalid code if they did not).
  const limit = Math.max(maxLen, Math.ceil(Math.log2(m)));
  const q1 = active.map((s) => ({ f: freqs[s], s })).sort((a, b) => a.f - b.f || a.s - b.s);
  const q2 = [];
  let i1 = 0;
  let i2 = 0;
  const take = () => {
    if (i2 >= q2.length) return q1[i1++];
    if (i1 >= q1.length) return q2[i2++];
    return q1[i1].f <= q2[i2].f ? q1[i1++] : q2[i2++];
  };
  while (q1.length - i1 + (q2.length - i2) > 1) {
    const a = take();
    const b = take();
    q2.push({ f: a.f + b.f, s: -1, l: a, r: b });
  }
  const root = take();
  let maxUsed = 0;
  const walk = (node, depth) => {
    if (node.s >= 0) {
      lengths[node.s] = depth;
      if (depth > maxUsed) maxUsed = depth;
      return;
    }
    walk(node.l, depth + 1);
    walk(node.r, depth + 1);
  };
  walk(root, 0);
  if (maxUsed <= limit) return lengths;
  // Package-merge (only when the Huffman tree runs over the length limit).
  const words = m;
  const singletons = active
    .map((s, k) => {
      const counts = new Uint8Array(words);
      counts[k] = 1;
      return { w: freqs[s], counts };
    })
    .sort((a, b) => a.w - b.w);
  const keep = 2 * m - 2;
  let cur = singletons;
  const merge = (a, b) => {
    const out = [];
    let i = 0;
    let j = 0;
    while (out.length < keep && (i < a.length || j < b.length)) {
      if (j >= b.length || (i < a.length && a[i].w <= b[j].w)) out.push(a[i++]);
      else out.push(b[j++]);
    }
    return out;
  };
  for (let r = 1; r < limit; r++) {
    const packaged = [];
    for (let i = 0; i + 1 < cur.length; i += 2) {
      const counts = new Uint8Array(words);
      for (let k = 0; k < words; k++) counts[k] = cur[i].counts[k] + cur[i + 1].counts[k];
      packaged.push({ w: cur[i].w + cur[i + 1].w, counts });
    }
    cur = merge(packaged, singletons);
  }
  lengths.fill(0);
  for (const item of cur) {
    for (let k = 0; k < m; k++) lengths[active[k]] += item.counts[k];
  }
  return lengths;
}

/** Canonical Huffman codes (bit-reversed for DEFLATE's MSB-first packing). */
function canonicalCodes(lengths) {
  const n = lengths.length;
  const maxLen = Math.max(0, ...lengths);
  const blCount = new Int32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  const codes = new Uint32Array(n);
  for (let i = 0; i < n; i++) {
    const len = lengths[i];
    if (len === 0) continue;
    let c = nextCode[len]++;
    let r = 0;
    for (let b = 0; b < len; b++) {
      r = (r << 1) | (c & 1);
      c >>>= 1;
    }
    codes[i] = r;
  }
  return codes;
}

/** A bit writer over a growable byte buffer, DEFLATE LSB-first order. */
class BitWriter {
  constructor(capacity) {
    this.out = new Uint8Array(capacity);
    this.pos = 0;
    this.bitBuf = 0;
    this.bitLen = 0;
  }
  grow() {
    const bigger = new Uint8Array(this.out.length * 2 + 64);
    bigger.set(this.out.subarray(0, this.pos));
    this.out = bigger;
  }
  bits(value, count) {
    this.bitBuf |= (value & ((count === 32 ? 0xffffffff : (1 << count) - 1))) << this.bitLen;
    this.bitLen += count;
    while (this.bitLen >= 8) {
      if (this.pos >= this.out.length) this.grow();
      this.out[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf >>>= 8;
      this.bitLen -= 8;
    }
  }
  huff(code, len) {
    this.bits(code, len);
  }
  flush() {
    if (this.bitLen > 0) {
      if (this.pos >= this.out.length) this.grow();
      this.out[this.pos++] = this.bitBuf & 0xff;
      this.bitBuf = 0;
      this.bitLen = 0;
    }
    return this.out.subarray(0, this.pos);
  }
  /** Total bits written so far (flushed bytes plus the pending partial byte). */
  totalBits() {
    return this.pos * 8 + this.bitLen;
  }
  /** Replay every bit written so far into another writer, in order. */
  writeTo(w) {
    for (let i = 0; i < this.pos; i++) w.bits(this.out[i], 8);
    if (this.bitLen > 0) w.bits(this.bitBuf, this.bitLen);
  }
}

const CHAIN = 32; // three-byte hash-chain candidates visited per position
const CHAIN4 = 96; // four-byte hash-chain candidates visited per position
const BLOCK = 1048576; // bytes of input per deflate block
const COST_SCALE = 256; // DP costs are bits * COST_SCALE

/**
 * Optimal-parse one block: returns {symbols, litFreq, distFreq} where
 * symbols is an Int32Array of parse steps (literal >= 0, or -(len) with a
 * parallel dist array), plus the two frequency tables of that parse.
 */
function parseBlock(data, start, end, litCost, distCost, lenCost) {
  const n = end - start;
  const HASH_BITS = 15;
  const HASH_SIZE = 1 << HASH_BITS;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  // A second table hashed on four bytes: its chains are far shorter than
  // the three-byte table's (a repeated triple recurs constantly in
  // screenshots), so the long matches are found without walking hundreds
  // of three-byte candidates. The three-byte table is still walked, with a
  // small cap, for the length-3 matches the four-byte table cannot see.
  const HASH4_BITS = 16;
  const HASH4_SIZE = 1 << HASH4_BITS;
  const head4 = new Int32Array(HASH4_SIZE).fill(-1);
  const prev4 = new Int32Array(n).fill(-1);
  // The relaxation loop runs once per position and once per length bound, so
  // its inner cost must be a couple of table lookups, not function calls.
  // Length-symbol costs are the same at every position (only the bound
  // changes); distance costs depend only on the distance, so both are
  // precomputed here, once per block and per cost pass.
  const lenCostByBound = new Int32Array(LEN_BOUNDS.length);
  for (let b = 0; b < LEN_BOUNDS.length; b++) {
    const s = lenSymbol(LEN_BOUNDS[b]) - 257;
    lenCostByBound[b] = lenCost[s] + LEN_EXTRA[s] * COST_SCALE;
  }
  const distCostByDist = new Int32Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const s = distSymbol(d);
    distCostByDist[d] = distCost[s] + DIST_EXTRA[s] * COST_SCALE;
  }
  const cost = new Int32Array(n + 1);
  cost.fill(1 << 29);
  cost[0] = 0;
  const decLen = new Int32Array(n + 1); // 0 = literal, else match length (by end position)
  const decDist = new Int32Array(n + 1);
  const bestDist = new Int32Array(259);
  const hashAt = (i) => (((data[start + i] << 10) ^ (data[start + i + 1] << 5) ^ data[start + i + 2]) & (HASH_SIZE - 1));
  const hash4At = (i) =>
    (((data[start + i] * 257 + data[start + i + 1]) * 257 + data[start + i + 2]) * 257 + data[start + i + 3]) & (HASH4_SIZE - 1);
  // Walk one chain, updating bestDist for every length the candidates reach.
  // Returns [longest match, distance of the first candidate that matches at
  // least minLen bytes]. Candidates run most-recent first, so the first
  // candidate to reach a length holds the smallest distance for it. The
  // first distance is only recorded once a candidate's bytes are actually
  // compared: a hash collision matches fewer than minLen bytes and must not
  // stand in for a real match of that length.
  const walkChain = (i, first, prevArr, cap, minLen) => {
    let p = first;
    let chain = 0;
    let maxLen = 0;
    let firstDist = 0;
    const limit = Math.min(258, n - i);
    while (p >= 0 && chain < cap) {
      chain++;
      const dist = i - p;
      // DEFLATE's window is 32 KiB: the decoder holds no more history.
      // Chains run most-recent first, so distances only grow: stop.
      if (dist > 32768) break;
      // A candidate can only improve the parse by beating the best length
      // found so far. That requires matching the byte just past it, so check
      // that one byte first (or byte zero when nothing is found yet) and
      // skip the full comparison when it differs: most candidates die here.
      // A skipped candidate cannot supply a length the parse lacks, because
      // the candidate that set the best length already did so at a smaller
      // distance.
      if (maxLen >= limit) break;
      if (maxLen > 0) {
        if (data[start + p + maxLen] !== data[start + i + maxLen]) { p = prevArr[p]; continue; }
      } else if (data[start + p] !== data[start + i]) {
        p = prevArr[p];
        continue;
      }
      let len = 0;
      while (len < limit && data[start + p + len] === data[start + i + len]) len++;
      if (firstDist === 0 && len >= minLen) firstDist = dist;
      if (len > maxLen) {
        for (let L = maxLen + 1; L <= len; L++) bestDist[L] = dist;
        maxLen = len;
        if (len >= 258) break;
      }
      p = prevArr[p];
    }
    return [maxLen, firstDist];
  };
  for (let i = 0; i < n; i++) {
    const base = cost[i];
    if (base >= 1 << 29) {
      // Unreachable (cannot happen with literals), but keep the chains fresh.
      if (i + 2 < n) {
        const h = hashAt(i);
        prev[i] = head[h];
        head[h] = i;
      }
      if (i + 3 < n) {
        const h4 = hash4At(i);
        prev4[i] = head4[h4];
        head4[h4] = i;
      }
      continue;
    }
    // Literal option.
    const lit = base + litCost[data[start + i]];
    if (lit < cost[i + 1]) {
      cost[i + 1] = lit;
      decLen[i + 1] = 0;
    }
    // Match options: the four-byte chain first (its candidates all match at
    // least four bytes, and its chains are short); only when it finds no
    // match at all does the three-byte chain run, for the length-3 matches
    // the four-byte table cannot see.
    if (i + 3 <= n) {
      let maxLen = 0;
      if (i + 4 <= n) {
        const [ml, fd] = walkChain(i, head4[hash4At(i)], prev4, CHAIN4, 3);
        maxLen = ml;
        if (ml >= 4 && fd > 0) bestDist[3] = fd;
      }
      if (maxLen < 4) {
        const [ml] = walkChain(i, head[hashAt(i)], prev, CHAIN, 3);
        if (ml > maxLen) maxLen = ml;
      }
      if (maxLen >= 3) {
        for (let b = 0; b < LEN_BOUNDS.length; b++) {
          const L = LEN_BOUNDS[b];
          if (L > maxLen) break;
          const c = base + lenCostByBound[b] + distCostByDist[bestDist[L]];
          if (c < cost[i + L]) {
            cost[i + L] = c;
            decLen[i + L] = L;
            decDist[i + L] = bestDist[L];
          }
        }
        if (LEN_BOUNDS[LEN_BOUNDS.length - 1] !== maxLen && maxLen > 3) {
          const L = maxLen;
          const s = lenSymbol(L) - 257;
          const c = base + lenCost[s] + LEN_EXTRA[s] * COST_SCALE + distCostByDist[bestDist[L]];
          if (c < cost[i + L]) {
            cost[i + L] = c;
            decLen[i + L] = L;
            decDist[i + L] = bestDist[L];
          }
        }
      }
      // Insert this position into both chains.
      const h = hashAt(i);
      prev[i] = head[h];
      head[h] = i;
      if (i + 3 < n) {
        const h4 = hash4At(i);
        prev4[i] = head4[h4];
        head4[h4] = i;
      }
    }
  }
  // Backtrack the parse into a forward symbol list: a literal is its byte
  // value (>= 0); a match is -(length) followed by its distance.
  const litFreq = new Int32Array(288);
  const distFreq = new Int32Array(30);
  const rev = [];
  let i = n;
  while (i > 0) {
    const L = decLen[i];
    if (L === 0) {
      rev.push(data[start + i - 1]);
      litFreq[data[start + i - 1]]++;
      i -= 1;
    } else {
      const d = decDist[i];
      rev.push(d);
      rev.push(-L);
      distFreq[distSymbol(d)]++;
      litFreq[lenSymbol(L)]++;
      i -= L;
    }
  }
  rev.reverse();
  litFreq[256]++; // end of block
  return { symbols: rev, litFreq, distFreq };
}

// --------------------------------------------------------- block emission

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** RLE-encode code lengths into (symbol, extraValue, extraBits) triples. */
function rleLengths(lengths) {
  const out = [];
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    if (v === 0) {
      let run = 0;
      while (i + run < n && lengths[i + run] === 0) run++;
      let r = run;
      while (r > 0) {
        if (r >= 11) {
          const take = Math.min(r, 138);
          out.push([18, take - 11, 7]);
          r -= take;
        } else if (r >= 3) {
          const take = Math.min(r, 10);
          out.push([17, take - 3, 3]);
          r -= take;
        } else {
          out.push([0, 0, 0]);
          r -= 1;
        }
      }
      i += run;
    } else {
      out.push([v, 0, 0]);
      let run = 0;
      while (i + 1 + run < n && lengths[i + 1 + run] === v) run++;
      let r = run;
      while (r >= 3) {
        const take = Math.min(r, 6);
        out.push([16, take - 3, 2]);
        r -= take;
      }
      for (let k = 0; k < r; k++) out.push([v, 0, 0]);
      i += 1 + run;
    }
  }
  return out;
}

/** Emit one dynamic-Huffman block's symbols into the writer. */
function emitDynamic(w, symbols, litLengths, distLengths) {
  const litCodes = canonicalCodes(litLengths);
  const distCodes = canonicalCodes(distLengths);
  // Trim trailing zero lengths.
  let litCount = 288;
  while (litCount > 257 && litLengths[litCount - 1] === 0) litCount--;
  let distCount = 30;
  while (distCount > 1 && distLengths[distCount - 1] === 0) distCount--;
  const allLengths = new Uint8Array(litCount + distCount);
  allLengths.set(litLengths.subarray(0, litCount), 0);
  allLengths.set(distLengths.subarray(0, distCount), litCount);
  const rle = rleLengths(allLengths);
  const clFreq = new Int32Array(19);
  for (const [s] of rle) clFreq[s]++;
  const clLengths = huffmanLengths(clFreq, 7);
  // A code-length code needs at least two symbols; borrow a zero-frequency one.
  let clNonzero = 0;
  for (let i = 0; i < 19; i++) if (clLengths[i] > 0) clNonzero++;
  if (clNonzero < 2) {
    for (let i = 0; i < 19; i++) {
      if (clLengths[i] === 0) {
        clLengths[i] = 1;
        if (++clNonzero >= 2) break;
      }
    }
  }
  let hclen = 19;
  while (hclen > 4 && clLengths[CL_ORDER[hclen - 1]] === 0) hclen--;
  const clCodes = canonicalCodes(clLengths);
  w.bits(litCount - 257, 5);
  w.bits(distCount - 1, 5);
  w.bits(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.bits(clLengths[CL_ORDER[i]], 3);
  for (const [s, extra, extraBits] of rle) {
    w.huff(clCodes[s], clLengths[s]);
    if (extraBits > 0) w.bits(extra, extraBits);
  }
  emitSymbols(w, symbols, litCodes, litLengths, distCodes, distLengths);
}

/** Emit one fixed-Huffman block's symbols into the writer. */
function emitFixed(w, symbols) {
  const litCodes = canonicalCodes(FIXED_LIT_LEN);
  const distCodes = canonicalCodes(FIXED_DIST_LEN);
  emitSymbols(w, symbols, litCodes, FIXED_LIT_LEN, distCodes, FIXED_DIST_LEN);
}

function emitSymbols(w, symbols, litCodes, litLengths, distCodes, distLengths) {
  for (let i = 0; i < symbols.length; i++) {
    const s = symbols[i];
    if (s >= 0) {
      w.huff(litCodes[s], litLengths[s]);
    } else {
      const len = -s;
      const dist = symbols[++i];
      const lsym = lenSymbol(len);
      w.huff(litCodes[lsym], litLengths[lsym]);
      const le = LEN_EXTRA[lsym - 257];
      if (le > 0) w.bits(len - LEN_BASE[lsym - 257], le);
      const dsym = distSymbol(dist);
      w.huff(distCodes[dsym], distLengths[dsym]);
      const de = DIST_EXTRA[dsym];
      if (de > 0) w.bits(dist - DIST_BASE[dsym], de);
    }
  }
  w.huff(litCodes[256], litLengths[256]); // end of block
}

/** Encode one block's symbols with the better of dynamic / fixed Huffman. */
function emitBlock(w, symbols, litFreq, distFreq, isLast) {
  // Dynamic candidate.
  const litLengths = huffmanLengths(litFreq, 15);
  let distLengths = huffmanLengths(distFreq, 15);
  let distNonzero = 0;
  for (let i = 0; i < 30; i++) if (distFreq[i] > 0) distNonzero++;
  if (distNonzero === 0) {
    // No matches: one dummy distance code so the header stays valid.
    distLengths = new Uint8Array(30);
    distLengths[0] = 1;
  }
  const dyn = new BitWriter(symbols.length * 2 + 1024);
  dyn.bits(isLast ? 1 : 0, 1);
  dyn.bits(2, 2); // BTYPE dynamic
  emitDynamic(dyn, symbols, litLengths, distLengths);
  const fix = new BitWriter(symbols.length * 2 + 1024);
  fix.bits(isLast ? 1 : 0, 1);
  fix.bits(1, 2); // BTYPE fixed
  emitFixed(fix, symbols);
  // Blocks concatenate at the bit level (only the final block is padded to
  // a byte boundary, by the outer writer's flush), so replay the winner's
  // bits — never its padded bytes.
  if (dyn.totalBits() <= fix.totalBits()) dyn.writeTo(w);
  else fix.writeTo(w);
}

/** Optimal-parse DEFLATE of `data`, returned as a zlib stream. */
function deflateOptimal(data) {
  const w = new BitWriter(data.length + 1024);
  for (let start = 0; start < data.length; start += BLOCK) {
    const end = Math.min(data.length, start + BLOCK);
    const isLast = end === data.length;
    // Pass 1 with fixed-Huffman costs.
    const litCost1 = new Int32Array(288);
    const distCost1 = new Int32Array(30);
    for (let i = 0; i < 288; i++) litCost1[i] = FIXED_LIT_LEN[i] * COST_SCALE;
    for (let i = 0; i < 30; i++) distCost1[i] = FIXED_DIST_LEN[i] * COST_SCALE;
    // Length-symbol cost = fixed length of the symbol itself (extra bits added at use).
    const lenCostFixed = new Int32Array(29);
    for (let s = 0; s < 29; s++) lenCostFixed[s] = FIXED_LIT_LEN[257 + s] * COST_SCALE;
    const pass1 = parseBlock(data, start, end, litCost1, distCost1, lenCostFixed);
    // Pass 2 with costs from pass 1's frequencies. Symbols pass 1 never
    // used keep their fixed-Huffman cost (never a near-free 1 bit), so the
    // second parse cannot lean on a code the first parse never priced.
    const litLengths = huffmanLengths(pass1.litFreq, 15);
    const distLengths = huffmanLengths(pass1.distFreq, 15);
    const litCost2 = new Int32Array(288);
    const distCost2 = new Int32Array(30);
    const lenCost2 = new Int32Array(29);
    for (let i = 0; i < 288; i++) litCost2[i] = (litLengths[i] > 0 ? litLengths[i] : FIXED_LIT_LEN[i]) * COST_SCALE;
    for (let i = 0; i < 30; i++) distCost2[i] = (distLengths[i] > 0 ? distLengths[i] : FIXED_DIST_LEN[i]) * COST_SCALE;
    for (let s = 0; s < 29; s++) lenCost2[s] = (litLengths[257 + s] > 0 ? litLengths[257 + s] : FIXED_LIT_LEN[257 + s]) * COST_SCALE;
    const pass2 = parseBlock(data, start, end, litCost2, distCost2, lenCost2);
    // Emit the pass whose parse is smaller: compare each pass emitted with
    // its own Huffman lengths (dynamic block, header bit 0 here; the final
    // emit re-does this with the right BFINAL and fixed/dynamic choice).
    const litLengths2 = huffmanLengths(pass2.litFreq, 15);
    const distLengths2 = huffmanLengths(pass2.distFreq, 15);
    const probe1 = new BitWriter(1024);
    probe1.bits(0, 1);
    probe1.bits(2, 2);
    emitDynamic(probe1, pass1.symbols, litLengths, distLengths);
    const n1 = probe1.totalBits();
    const probe2 = new BitWriter(1024);
    probe2.bits(0, 1);
    probe2.bits(2, 2);
    emitDynamic(probe2, pass2.symbols, litLengths2, distLengths2);
    const n2 = probe2.totalBits();
    if (n1 <= n2) emitBlock(w, pass1.symbols, pass1.litFreq, pass1.distFreq, isLast);
    else emitBlock(w, pass2.symbols, pass2.litFreq, pass2.distFreq, isLast);
  }
  const deflated = w.flush();
  const out = new Uint8Array(deflated.length + 6);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(deflated, 2);
  const view = new DataView(out.buffer);
  view.setUint32(deflated.length + 2, adler32(data));
  return out;
}

// ------------------------------------------------------------ PNG assembly

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

/** The squeezed PNG of one RGBA image. */
function squeezePng(rgba, width, height) {
  const winner = screen(rgba, width, height);
  const optimal = deflateOptimal(winner.data);
  const level9 = deflateSync(winner.data, { level: 9, memLevel: 9 });
  const idat = optimal.length <= level9.length ? optimal : new Uint8Array(level9.buffer, level9.byteOffset, level9.length);
  return pngOfForm(width, height, winner.form, idat);
}

// ---------------------------------------------------------------------- main

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeezePng(image.rgba, image.width, image.height));
}
