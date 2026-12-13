# Density of Planar Sets Avoiding a Unit Equilateral Triangle (`C_100a <= 5494172/10000000`)

Self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving the unconditional upper bound

$$C_{100a} \le \frac{5494172}{10000000} = 0.5494172$$

on both the square upper Banach density (over $u + [0, L]^2$, matching constant `100a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/100a.html)) and the ball upper Banach density / upper Lebesgue density of any measurable subset of $\mathbb{R}^2$ avoiding unit-side-length equilateral triangles, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`.

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`upper-bound-lean/`](upper-bound-lean/) | $C_{100a} \le \frac{5494172}{10000000} = 0.5494172$ | `C100a.c100a_upper_bound` | `upper-bound-lean/comparator.json` |

See [`upper-bound-lean/README.md`](upper-bound-lean/README.md) for mathematical background, comparison with prior bounds, full proof architecture, scope, and build instructions.

## Building

```bash
cd upper-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This repository is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
