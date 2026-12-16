# Density of Planar Sets Avoiding a Unit Equilateral Triangle (`C_100a <= 546519445/1000000000`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving the upper bound

$$C_{100a} \le \frac{546519445}{1000000000} = 0.546519445$$

for square upper Banach density (over $u + [0, L]^2$, matching constant `100a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/100a.html)), ball upper Banach density, and origin-centered upper Lebesgue density of every measurable subset of $\mathbb{R}^2$ avoiding unit-side-length equilateral triangles.

## Contents

| Directory | Bound | Main Theorem | Comparator Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{100a} \le \frac{546519445}{1000000000} = 0.546519445$ | `C100a.c100a_upper_bound` | `upper-bound-lean/comparator.json` |

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, comparison with prior bounds, proof architecture, scope, and verification details.

## Building

```bash
cd upper-bound-lean
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).

**TDM Reservation Notice (EU Directive 2019/790, Art. 4(3)):** The rights holder expressly reserves the right to reproduce and extract content from this repository for commercial text and data mining.
