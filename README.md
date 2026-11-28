# PNG Squeeze — lossless screenshot re-encoder

[![Squeeze screenshots into the smallest PNG, 27 November 2026](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![Rank](https://make.fun/badge/png-squeeze-01-run-20261127/rdpratama/png-squeeze/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![Reward](https://make.fun/badge/png-squeeze-01-run-20261127/rdpratama/png-squeeze/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

A lossless PNG re-encoder that squeezes 1280×720 screenshots into as few
bytes as it can, built for the make.fun bounty
[png-squeeze-01-run-20261127](https://make.fun/bounty/png-squeeze-01-run-20261127).

`main.ts` (Node 22, no dependencies, only Node built-ins) reads each
`/input/<id>/image.png`, and writes `/output/<id>/image.png`, losslessly,
in one run over the whole set of 8 instances:

- **Colour-type reduction** — palette (colour type 3, ordered by count and
  by luminance, transparent entries first) when the image holds at most 256
  colours; grey (type 0) or grey+alpha (type 4) when every pixel is grey;
  RGB (type 2) or RGBA (type 6) otherwise; a single transparent colour is
  keyed with `tRNS` instead of an alpha channel when possible.
- **Per-row filter search** — every fixed filter, the minimum-sum and
  fewest-distinct-pairs heuristics, and brute force (each filter weighed by
  a real deflate of the row after the 32 KiB before it); the winner is the
  form+filter choice whose zlib stream is smallest.
- **Optimal-parse DEFLATE** — a from-scratch optimal parser in the manner of
  zopfli: hash-chain LZ77 matching, dynamic-programming parse with
  length-limited Huffman costs refined over two passes, and fixed-size
  block splitting, all in deterministic, work-bounded steps (no clock, no
  randomness, so two runs write byte-identical files).

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Licence

MIT — see [LICENSE](LICENSE).
