# Third-Party Notices and Geometric Configuration Provenance

All Lean 4.36.0 source files in `upper-bound-lean/` are licensed under
[CC-BY-NC-SA-4.0](LICENSE) (Copyright (c) 2026 G. Du). The three coupled
finite point configurations (`coordsP0`, `coordsP1`, `coordsP2` in
`upper-bound-lean/C100a/ProbeCoords.lean`) lie in the lattice
`(1/36) Z[sqrt(33), i*sqrt(3)]` and extend the geometric probe coordinates
and multi-probe framework developed across the following upstream works
(as documented in Sonny's `LICENSES/UPSTREAM-CREDITS.md` at commit
`f6fcf2da04493caa564b45b05d9116cc574c9f7a`):

- **Sonny (`@SonnyChecksIn`, `[Son2026f]`)**:
  [unit-triangle-density-100a @ `f6fcf2d`](https://github.com/SonnyChecksIn/unit-triangle-density-100a/tree/f6fcf2da04493caa564b45b05d9116cc574c9f7a)
  (15 December 2026), licensed under `CC-BY-NC-SA-4.0` (ShareAlike).
  Coupled the 36-point reflected probe `X36`, the 36-point half-turn-symmetric
  probe `D36`, and the 33-point reflection-symmetric probe `D19_refl33`.
  The present formalization extends those three probes to 38, 40, and 39 points
  (`coordsP0`, `coordsP1`, `coordsP2`, respectively) and computes new LP
  certificate weights, 768 congruence transfers, 19 auxiliary hypermetrics, and
  108 Bessel radii.
- **André Röhrig (`@AndreRoehrig`, `[RoeTriangle2026]`, `[RoeTriangle25]`, `[RoeTriangleJoint]`)**:
  [optimization-constants-certificates @ `cc69a9e`](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/cc69a9e677b76c47e353db26b5dd86a19e188eea/unit-equilateral-density-joint)
  (December 2026). Introduced the 18-point, 25-point (`P25`), and joint
  36-point + 28-point (`X36 + D28`) multi-probe certificates in `Q(sqrt(33))`,
  including `X36` (36 sites, 48 unit triangles) and the congruent
  subconfiguration transfer formulation.
- **Lluís Eriksson (`@lluiseriksson`, `[Eri100a2026]`, MIT License)**:
  [equilateral-triangle-density-c100 @ `1938400`](https://github.com/lluiseriksson/equilateral-triangle-density-c100/tree/19384005f81dc6a36a0f7da86d6a802f23c615f5)
  (9 December 2026). Constructed `P21_DeadCenter`, contributing vertices to
  the 25-point base union behind `X36`. Full MIT license preserved in
  [`LICENSES/ERIKSSON-LICENSE.txt`](LICENSES/ERIKSSON-LICENSE.txt).
- **Ricardo Pinho (`@rpinho`, `[Pin2026]`, MIT License)**:
  [c100-triangle-certificate @ `9fc6c4c`](https://github.com/rpinho/c100-triangle-certificate/tree/9fc6c4c26915cf9631688fccb841da9d5d659730)
  (9 December 2026). Constructed `P21_hi_all`, contributing vertices to the
  25-point base union behind `X36`. Full MIT license preserved in
  [`LICENSES/PINHO-LICENSE.txt`](LICENSES/PINHO-LICENSE.txt).
- **Milo (`@milo417`, `[Mil2026]`)**:
  [optimizationproblems-certificates @ `6d5035d`](https://github.com/milo417/optimizationproblems-certificates/tree/6d5035d1adf8526d5f754285a537f0fb05e45446/c100a)
  (10 December 2026). Constructed the 24-point union probe contributing
  vertices to the 25-point base union behind `X36`, as well as occupancy-pattern
  transfer moves.
- **G. Du (`[Du2026-100a]`, CC-BY-NC-SA-4.0)**:
  Prior version of this repository (`daec52a64fc1e4d487759c9a8457801e6a407dfa`),
  contributing the 19-point Moser-ring configuration (`D19`, 15 unit equilateral
  triangles) extended by `D36` and `D19_refl33`.
