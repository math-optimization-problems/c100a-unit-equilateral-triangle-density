# Density of Planar Sets Avoiding a Unit Equilateral Triangle (`C_100a <= 546519445/1000000000`)

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving the upper bound

$$C_{100a} \le \frac{546519445}{1000000000} = 0.546519445$$

on the supremum square upper Banach density (`C_100a_square`, over axis-aligned squares $u + [0, L]^2$, matching constant `100a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/100a.html)), ball upper Banach density (`C_100a`), and origin-centered upper Lebesgue density of every Borel-measurable subset $A \subset \mathbb{R}^2$ containing no three points forming a unit-side-length equilateral triangle. Note that `C_100a` in `Challenge.lean` names the ball upper Banach density supremum while `C_100a_square` corresponds to `constants/100a.md`; equality of the two suprema is not proved.

## Comparison with Prior Literature

For $C_{100} = m_\Delta(\mathbb{R}^2)$ (an asterisk `*` denotes an unrefereed entry on `teorth/optimizationproblems`):

- **Elementary averaging**: $2/3 \approx 0.6667$.
- **Castro-Silva, de Oliveira Filho, Slot, and Vallentin (2022)** (`[CSOSV2022]`, [doi:10.1090/proc/15940](https://doi.org/10.1090/proc/15940)): $\approx 0.64355$ (recursive Lovász theta bound).
- **Varga (2026)** (`[Varga2026]`, Oberwolfach Report 21/2026, pp. 1341–1344) and **Czifra, Dúcz, Madarasi, Varga, and Zsámboki (2026)** (`[CDMVZ2026]`, [arXiv:2611.23097](https://arxiv.org/abs/2611.23097)): $5/8 = 0.625$ and $9/16 = 0.5625$.
- **Prior Fourier and finite-probe entries on `constants/100a.md`**: `[RoeTriangle2026]` ($554087/1000000 = 0.554087^*$), `[Eri100a2026]` ($552712/1000000 = 0.552712^*$), `[Pin2026]` ($276167/500000 = 0.552334^*$), `[Mil2026]` ($138079361/250000000 = 0.552317444^*$), `[Du2026-100a]` (17-point $5509101/10000000 = 0.5509101^*$ and 19-point $5494172/10000000 = 0.5494172^*$), `[RoeTriangle25]` ($0.549921200356064^*$, periodic densities, Lean 4.36.0 with `native_decide`), `[RoeTriangleJoint]` ($0.547646912173^*$, 36-point and 28-point joint probes, periodic densities, Lean 4.36.0 with `native_decide`), `[Son2026f]` ($546540641/1000000000 = 0.546540641^*$, triple probe of 36, 36, and 33 points with 329 congruence transfers and 94 Bessel radii), and `[NW2026-100a]` (D. Wright / NIGHTFALL, $0.546537737493^*$, refining `[Son2026f]` with five auxiliary inequalities).

Building on the radial Bochner positivity and finite Euclidean configuration averaging framework of **de Oliveira Filho and Vallentin (2010)** ([doi:10.4171/jems/236](https://doi.org/10.4171/jems/236)), **Bachoc, Passuello, and Thiery (2015)** ([doi:10.1007/s00454-015-9668-z](https://doi.org/10.1007/s00454-015-9668-z)), and **Ambrus, Csiszárik, Matolcsi, Varga, and Zsámboki (2024)** ([doi:10.1007/s10107-023-02012-9](https://doi.org/10.1007/s10107-023-02012-9)), and extending the coupled multi-probe $\frac{1}{36}\mathbb{Z}[\sqrt{33}, i\sqrt{3}]$ geometric configurations of `[Du2026-100a]`, `[RoeTriangleJoint]`, and `[Son2026f]` (see [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md) for upstream coordinate provenance and licenses), this formalization proves $C_{100a,\text{square}}, C_{100a} \le 546519445 / 1000000000 = 0.546519445$ (strictly below `[NW2026-100a]` by $0.000018292493$) for all Borel-measurable planar sets (not restricted to periodic sets).

## Proof Architecture

The target theorem `C100a.c100a_upper_bound` is stated in `Challenge.lean` over Mathlib's `EuclideanSpace ℝ (Fin 2)` and Lebesgue `volume`. It bounds square upper Banach density, ball upper Banach density, and upper Lebesgue density for every Borel-measurable unit-triangle-avoiding set by $546519445 / 1000000000$, and deduces the same bound for `C_100a_square` and `C_100a`. The project comprises 325 `.lean` files (`Challenge.lean`, `Solution.lean`, `AxiomAudit.lean`, and 322 modules under `C100a/`); several modules carry cross-layer private `import` edges solely to throttle parallel `lake build` peak memory usage:

1. **Definitions (`C100a/Defs.lean`)**:
   Mirrors `Challenge.lean` (`AvoidsUnitEquilateralTriangle`, `squareAt`, `squareDensity`, `squareUpperBanachDensity`, `C_100a_square`, `ballDensity`, `upperDensity`, `upperBanachDensity`, `C_100a`, `TargetStatement`).
2. **Certified Fixed-Point & Bessel $J_0$ Arithmetic (`FixedIv`, `TransTrig`, `BesselCore`, `BesselODE`, `BesselIntegral`, `BesselLyap`, `BesselAsymp`, `BesselAnchor`, `BesselTail`, `BesselSegCheck`)**:
   Establishes the Bessel ODE, Sonine–Lyapunov envelope $|J_0(z)| \le 0.7980 / \sqrt{z}$ for $z \ge 30$ (`lyapunovU_30_le`, `abs_besselJ0_le_of_U`), first-order phase-amplitude asymptotics (`asymp_j0_approx_bound`), and interval arithmetic at `bochBase = 2^96` with upscaled `bochHiScale = 2^160` ($2^{256}$ combined scale).
3. **Global Radial Bochner Positivity (`BochnerData`, `BochnerLip`, `BochnerSound`, `BochnerShard0`–`63`, `BochnerCheck`, `GaussBochner`, `BochnerPos`, `BochnerL2`)**:
   Proves $g(\xi) = c_0 / D + \sum_{m=1}^{108} (c_m / D) J_0(r_m \xi) \ge 0$ for all $\xi \ge 0$ (`D = dRat = 100000000005`, `c0Int = 7658350829`, `radDen = 63504000000`, 108 radii with squared values $r_m^2 \in \mathbb{Q}(\sqrt{33})$ and $\max r_m \approx 3.372281323269$, where $\max r_m^2 = (17 + \sqrt{33})/2 \approx 11.372281323269$) via 1,032 variable-width adaptive segments partitioning $[0, 610]$ with endpoints aligned to the base grid spacing `gridStep / bochBase` $= 2^{78} / 2^{96} = 2^{-18}$ ($610 = 159{,}907{,}840 \cdot 2^{-18}$), distributed across 64 shards (`BochnerShard0`–`63`), paired with the analytic Sonine–Lyapunov tail `bochner_tail_nonneg` on $[610, \infty)$. Gaussian–Fubini regularization and $L^2$-density of $C_c(\mathbb{R}^2)$ yield the 2D radial Bochner inequality in `BochnerL2`.
4. **Triple-Probe Combinatorial, Congruence & Hypermetric Certificate (`CoordsV2`, `PlaneGeom`, `ProbeCoords`, `ProbeHelpers`, `SwarCore`, `SwarCoreSound`, `SwarLeafSound`, `SwarProbe`, `SwarProbeBridge`, `SwarProbeSound`, `SwarShardSound`, `Hypermetric`, `MonoDataP0`–`P2`, `CongData0`–`31`, `AggData0`–`31`, `AggCheck0`–`31`, `AggMid*`, `AggFinal*`, `BridgeShard*`, `SwarShard*`, `CapData*`, `CombGeomCheck`, `CombGeomSound`, `CombPairsSound`, `CombVerify`, `CombMetaCheck`, `CombVerifyWrap`, `E2Avg`, `CombAvgHelpers`, `CombAvg`)**:
   Uses three probes with involutive Euclidean symmetries in $\frac{1}{36}\mathbb{Z}[\sqrt{33}, i\sqrt{3}]$ totaling 117 points and 164 unit equilateral triangles (two reflection-symmetric, Probe 0 and Probe 2, and one half-turn-symmetric, Probe 1):
   - Probe 0 (`coordsP0`, reflection-symmetric, extending `X36`): 38 points ($n_C = 14$, $n_L = n_R = 12$, $k_B = 9$), 52 unit triangles, cap $17{,}302{,}638{,}979$.
   - Probe 1 (`coordsP1`, half-turn-symmetric / $180^\circ$ rotation, extending `D36`): 40 points ($n_C = 10$, $n_L = n_R = 15$, $k_B = 6$), 54 unit triangles, cap $17{,}236{,}176{,}413$.
   - Probe 2 (`coordsP2`, reflection-symmetric, extending `D19_refl33`): 39 points ($n_C = 5$, $n_L = n_R = 17$, $k_B = 11$), 58 unit triangles, cap $15{,}927{,}889{,}872$.

   Checks 768 exact $E(2)$ congruence transfer blocks (`CongData0`–`31`, `AggCheck0`–`31`), 16 auxiliary 2D-grid hypermetrics (`auxGrid2d`), 3 auxiliary 7-point hypermetrics (`auxTri7`), exact pair-weight accounting (`CombPairsSound`), and upper caps over all unit-triangle-avoiding subsets of each probe via bit-packed Sum-Over-Subsets aggregation and symmetry-based bridge verification (`SwarShard*`, `BridgeShard*`, `CapData*`, `AggMid*`, `AggFinal*`), then averages over $E(2)$ Haar measure (`E2Avg`, `CombAvg`).
5. **Density Bridge & Audit (`DensityBridge`, `Solution`, `AxiomAudit`)**:
   Combines `BochnerL2` on $h = \mathbf{1}_{S \cap W} - d \mathbf{1}_W$ with the $E(2)$-averaged combinatorial bound (`kTotalInt = 100000000005`, `aInt = 664319`, `eInt = 92341649176`, `bInt = 50466705264`) to obtain

   $$664319\, d^2 + 92341649176\, d \le 50466705264 + O(1/R)$$

   uniformly over disk centers, whose positive root is strictly below $546519445 / 1000000000$. Averaging disks $B(x, R)$ over axis-aligned squares $u + [0, L]^2$ via Tonelli's theorem proves `c100a_target_proved`, exported by `Solution.lean` as `C100a.c100a_upper_bound`.

## Scope & Limitations

- **Borel vs. Lebesgue measurability**: `MeasurableSet A` in `Challenge.lean` uses Mathlib's default Borel `MeasurableSpace` instance on `EuclideanSpace ℝ (Fin 2)`, whereas `constants/100a.md` quantifies over Lebesgue-measurable sets. Extending the bound to every Lebesgue-measurable set $A$ is an unformalized corollary: take a Borel subset $B \subseteq A$ with $A \setminus B$ null (e.g. via `NullMeasurableSet.exists_measurable_subset_ae_eq`), which preserves unit-triangle avoidance and leaves all square and ball densities unchanged.
- **Square vs. ball naming**: `C_100a_square` matches the square upper Banach density of `constants/100a.md`, while `C_100a` denotes the ball upper Banach density supremum. Both are bounded in `TargetStatement`; equality of the two suprema is not proved.
- Offline search scripts that produced the triple-probe coordinates, congruence transfers, auxiliary hypermetrics, and Bessel coefficients lie outside Lean; every geometric, arithmetic, Bochner, and combinatorial inequality in the proof is checked inside Lean 4.36.0.
- Lower-bound constructions and higher-dimensional generalizations are outside the scope of this formalization.

## Building & Verification

Only the Comparator placeholder declaration in `Challenge.lean` (never imported by `Solution.lean`) contains a `sorry`; `Solution.lean` and its entire import closure contain 0 `sorry`, and no file uses `native_decide` or `set_option`. `AxiomAudit.lean` uses `#guard_msgs` to check that `C100a.c100a_upper_bound` depends only on `propext`, `Classical.choice`, and `Quot.sound`. External Comparator checking is configured in `comparator.json`.

```bash
lake exe cache get
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International). See [`../THIRD_PARTY_NOTICES.md`](../THIRD_PARTY_NOTICES.md) and [`../LICENSES/`](../LICENSES/) for upstream geometric configuration provenance and MIT license notices.
