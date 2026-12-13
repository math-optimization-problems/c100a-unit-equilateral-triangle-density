# Planar Sets Avoiding a Unit Equilateral Triangle (`C_100a <= 5494172/10000000`)

This directory contains a self-contained Lean 4.36.0 (`Mathlib v4.36.0`) formalization establishing the unconditional upper bound

$$C_{100a} \le \frac{5494172}{10000000} = 0.5494172$$

on the supremum square upper Banach density (`C_100a_square`, over axis-aligned squares $u + [0, L]^2$, matching `constants/100a.md`), ball upper Banach density (`C_100a`), and origin-centered upper Lebesgue density of any measurable subset $A \subset \mathbb{R}^2$ containing no three points forming a unit-side-length equilateral triangle (constant `100a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/100a.html)).

## Comparison with Prior Literature

The constant $C_{100a} = m_\Delta(\mathbb{R}^2)$ is the supremum upper Banach density of measurable planar sets containing no unit equilateral triangle:

- **Elementary averaging**: $2/3 \approx 0.6667$.
- **Recursive Lovász theta (`[CSOSV2022]`)**: $\approx 0.64355$.
- **Czifra et al. / Varga (`[CDMVZ2026]`, `[Varga2026]`)**: $5/8 = 0.625$ (elementary probe in `[CDMVZ2026]`) and $9/16 = 0.5625$ (`[Varga2026]` Theorem 4; `[CDMVZ2026]` Theorem 1.2).
- **Recent Fourier + finite-probe candidate bounds on `constants/100a.md`** (the `*` marks the catalog verification status on `teorth/optimizationproblems`): `[RoeTriangle2026]` ($554087/1000000 = 0.554087^*$, 18 points), `[Eri100a2026]` ($552712/1000000 = 0.552712^*$, 21 points, with `Init`-only Lean clearing checks), `[Pin2026]` ($276167/500000 = 0.552334^*$, 21 points), `[Mil2026]` ($138079361/250000000 = 0.552317444^*$, 24 points), our earlier 17-point Lean formalization (`5509101/10000000 = 0.5509101*`, whose 17 points are retained and extended by 2 points here), and `[RoeTriangle25]` ($0.549921200356064^*$, a 25-point periodic-density candidate whose Lean certificate checks rely on `native_decide`).

Adapting the Fourier-analytic Bochner positivity and finite Euclidean configuration averaging framework of **de Oliveira Filho and Vallentin (2010)** ([doi:10.4171/jems/236](https://doi.org/10.4171/jems/236)), **Bachoc, Passuello, and Thiery (2015)** ([doi:10.1007/s00454-015-9668-z](https://doi.org/10.1007/s00454-015-9668-z)), and **Ambrus, Csiszárik, Matolcsi, Varga, and Zsámboki (2024)** ([doi:10.1007/s10107-023-02012-9](https://doi.org/10.1007/s10107-023-02012-9)) to unit-equilateral-triangle avoidance, this proof combines a certified Bessel $J_0$ bound, an $L^2$ radial Bochner inequality, and $E(2)$-averaging over a 19-point Moser-ring configuration in $\mathbb{R}^2$ whose pairwise squared distances lie in $\mathbb{Q}(\sqrt{33})$ (using 20 pair distance classes; individual vertex coordinates involve $\sqrt{3}$ and $\sqrt{11}$) in Lean 4.36.0 without `native_decide` to prove $C_{100a} \le 5494172 / 10000000 = 0.5494172$ (strictly below `[RoeTriangle25]` by $0.000504000356064$). Whereas a general periodic-set upper bound extends to arbitrary planar sets via large-square periodic tiling with vanishing boundary loss, this repository proves the full planar square and ball upper Banach density bridge directly inside Lean without relying on a periodic reduction or `native_decide`.

## Main Result & Proof Architecture

The target theorem `C100a.c100a_upper_bound` is stated in `Challenge.lean` directly over Mathlib's `EuclideanSpace ℝ (Fin 2)` and Lebesgue `volume`. For every measurable set avoiding unit equilateral triangles, it establishes the upper bound $5494172 / 10000000$ on square upper Banach density, ball upper Banach density, and upper Lebesgue density; it then deduces the same bound for both extremal suprema `C_100a_square` and `C_100a`. The Lean project contains 152 `.lean` source files (`Solution.lean` does not import `Challenge.lean`) and is audited via `comparator.json` and `AxiomAudit.lean` under standard axioms (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide`:

1. **Challenge Definitions (`C100a.Defs`)**:
   Mirrors `Challenge.lean` (`AvoidsUnitEquilateralTriangle`, `squareAt`, `squareDensity`, `squareUpperBanachDensity`, `C_100a_square`, `ballDensity`, `upperDensity`, `upperBanachDensity`, `C_100a`, `TargetStatement`).
2. **Certified Fixed-Point & Bessel $J_0$ Arithmetic (`FixedIv`, `TransTrig`, `BesselCore`, `BesselODE`, `BesselIntegral`, `BesselLyap`, `BesselAsymp`, `BesselAnchor`, `BesselTail`, `BesselSegCheck`)**:
   Proves the Bessel ODE, Sonine–Lyapunov envelope $|J_0(z)| \le 0.7980 / \sqrt{z}$ for $z \ge 30$, first-order phase-amplitude asymptotics, and upscaled series evaluation at `base = 2^256`.
3. **Global Radial Bochner Positivity (`BochnerData`, `BochnerLip`, `BochnerSound`, `BochnerShard0`–`26`, `BochnerCheck`, `GaussBochner`, `BochnerPos`, `BochnerL2`)**:
   Certifies $g(\xi) = c_0 + \sum_{m=1}^{20} c_m J_0(r_m \xi) \ge 0$ for all $\xi \ge 0$ via 512 adaptive segments on $[0, 205]$ (split across 27 shards `BochnerShard0`–`26`) and the analytic Sonine–Lyapunov tail on $[205, \infty)$, then proves 2D radial Bochner positivity for all $h \in L^2(\mathbb{R}^2)$ via Gaussian–Fubini regularization and $L^2$-density of $C_c(\mathbb{R}^2)$.
4. **19-Point Moser-Ring Combinatorial Certificate (`CombData`, `CongData0`–`15`, `CongCheck0`–`15`, `CombAggData0`–`15`, `CombAggCheck0`–`15`, `CombShard0`–`31`, `CombCore`, `CombSound`, `CombCheck`, `PlaneGeom`, `E2Avg`, `CombAvg`)**:
   Certifies 14,526 real Euclidean `E(2)` congruences via exact comparisons of pairwise squared distances in $\mathbb{Q}(\sqrt{33})$ (`CongCheck0`–`15`, using a verified $19 \times 19$ distance-class matrix and bucket-sorted guarded chunks) and all $159{,}060$ unit-triangle-avoiding subsets of the 19-point Moser-ring configuration across 128 sharded 12-bit Sum-Over-Subsets hypercubes (`CombShard0`–`31`, `CombAggCheck0`–`15`, with high-bit unit-triangle short-circuiting), then averages over $E(2)$ Haar measure.
5. **Density Bridge & Audit (`DensityBridge`, `Solution`, `AxiomAudit`)**:
   Combines the $L^2$ Bochner inequality on $h = \mathbf{1}_{S \cap W} - d \mathbf{1}_W$ with the $E(2)$-averaged combinatorial bound to derive $A d^2 + E d \le B + O(1/R)$ uniformly over ball centers, then averages disks $B(x, R)$ over axis-aligned squares $u + [0, L]^2$ via Tonelli's theorem to conclude all five conjuncts of `C100a.c100a_upper_bound`.

### Arithmetic and Tactics

All 27 Bochner shards, 16 congruence shards, 16 aggregation shards, and 32 combinatorial hypercube shards are checked inside the Lean 4.36.0 kernel using `decide +kernel` and `decide` (without `native_decide`); ODE, Bessel, Bochner, measure-theoretic, and fixed-point soundness proofs use `simp`, `omega`, `linarith`, `ring`, `positivity`, `nlinarith`, `norm_num`, and `field_simp`.

## Scope & Limitations

- The proof unconditionally certifies $C_{100a} \le 5494172 / 10000000$ (both `C_100a_square` and `C_100a`, plus per-set bounds) for all Borel-measurable (`MeasurableSet`) planar sets avoiding unit equilateral triangles under standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The same mathematical bound extends immediately to arbitrary Lebesgue-measurable (`NullMeasurableSet`) sets by passing to an almost-everywhere equal Borel subset (Mathlib `MeasureTheory.NullMeasurableSet.exists_measurable_subset_ae_eq`), which preserves unit-triangle avoidance and every window density; that corollary is not written explicitly in `Solution.lean`.
- Offline numerical search for the 19-point Moser-spindle-based dual weights and 20-distance Bessel coefficients lies outside Lean; every congruence, subset-cover, Bessel, Bochner, and density-bridge inequality is verified inside Lean 4.36.0.
- This formalization does not formalize lower-bound constructions or higher-dimensional generalizations and does not determine the exact value of $C_{100a}$.

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
