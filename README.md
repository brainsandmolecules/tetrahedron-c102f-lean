# `tetrahedron-c102f-lean`: Cohn–Elkies Degree-38 Upper Bound for $\delta_T(T) \le 367384240 / 1000000000$

Self-contained Lean 4.36.0 (Mathlib `v4.36.0`) formalization proving `Tet.upper_bound` and `Tet.tet_beats_prior_records` in [`Solution.lean`](Solution.lean) for the 3D translative packing density $\delta_T(T)$ of the regular tetrahedron $T = \operatorname{conv}\{(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)\} \subset \mathbb{R}^3$:

- **`Tet.upper_bound`**:
  $$\delta_T(T) \le \frac{367384240}{1000000000} = 0.367384240$$
  for arbitrary translative packings $X \subseteq \mathbb{R}^3$ (permitting boundary contact and making no periodicity, discreteness, countability, or measurability assumption on $X$).
- **`Tet.tet_beats_prior_records`**: strictly improves `[Tir2026-102f]` (`0.367419733*`, by $-3.5493 \times 10^{-5}$), `[Hou2026-102f]` (`0.367565074`, `PALOMAR-2026-12-22-000166` v1, by $-1.80834 \times 10^{-4}$), Alexander Pütz (2016, `0.368333384`), and Dostert, Guzmán, de Oliveira Filho, and Vallentin (*DCG* 58, 2017, `0.374568355`), closing `99.48%` of Dostert et al.'s gap to the conjectured optimal density $18/49 \approx 0.367346939$.

The underlying exact integer SDP certificate (`certificate/cert_102f_D19_s21_20_polish.json`) achieves an exact rational upper bound with 12-decimal ceiling `0.367384239830`.

## Proof Architecture & Attribution

This repository **extends** Anders Houlberg's Palomar-verified degree $D = 15$ ($2D = 30$) Lean 4.36.0 formalization [`joangorting/ainders-tetrahedron-translative-palomar`](https://github.com/joangorting/ainders-tetrahedron-translative-palomar/tree/ddef4fb033bf03bdf1c40950f9eba33886c5857e) (`[Hou2026-102f]`, `PALOMAR-2026-12-22-000166` v1, commit `ddef4fb033bf03bdf1c40950f9eba33886c5857e`, licensed under CC-BY-NC-SA-4.0), reusing its analytic Cohn–Elkies chain (`Tet.Defs`, `Tet.CholeskyNat`, `Tet.HermiteFourier`, `Tet.CohnElkies`, `Tet.Geometry`, `Tet.PackingBound`, `Tet.PolyInterp`, `Tet.BernsteinNat`, `Tet.BernsteinTree`, `Tet.Kronecker`) and generalizing `Tet.GramCore`, `Tet.BernBridge`, and `Tet.Chart2Core` to degree $D = 19$ ($2D = 38$) under CC-BY-NC-SA-4.0:

- **Degree-38 $B_3$-Invariant Witness ($s = 21/20$)**: `644` Gram rows across all 10 $B_3$ irreducible representations (`A1g`: 53, `A2g`: 23, `Eg`: 72, `A1u`: 41, `A2u`: 16, `Eu`: 54, `T1u`: 125, `T2u`: 95, `T2g`: 95, `T1g`: 70) and `314` even-Hermite orbits (`D_Q = 2^{145}`).
- **Exact Integer PSD Certification (`Tet/CertW1..7.lean`)**: Scaled integer Cholesky ($S = 2^{42}$, $S^2 = 2^{84}$) with exact residual diagonal dominance ($E_{ii} \ge \sum_{j \ne i} |E_{ij}|$) proving $W_\rho \succeq 0$ for all 10 blocks.
- **Exact Polynomial Identities (`Tet/CheckGram1..8.lean`, `Tet/PolyIdentities.lean`)**: `40` Kronecker-packed Gram evaluations ($W = 2^{149}$) and `40` Hermite-to-monomial evaluations ($W = 2^{140}$) certifying $Q_{\mathrm{Gram}} \equiv Q_{\mathrm{Hermite}}$ and $P_{\mathrm{Hermite}} \equiv P_{\mathrm{monom}}$ via simplicial Lagrange interpolation on all `314` sorted integer nodes.
- **Exact Exterior Negativity**:
  - **Chart 1 (`Tet/BernBridge.lean`, `Tet/CertExt1*.lean`, $y_0 \ge 21/10$)**: Checkpointed degree-19 exact-`Nat` `2D-simplex × 1D-interval` ($\Delta_2 \times [0, 1]$) triangular-radial Bernstein subdivision tree (`441` checkpoints across `37` grid shards, `289` leaves across `16` worker shards), all coefficients $\le -1$. (The companion JSON certificate `certificate/cert_102f_D19_s21_20_polish.json` independently certifies the exact same polynomial $P$ on Chart 1 via a `[0, 1]^3` tensor Bernstein tree with `602` leaves, `601` splits, max depth `19`.)
  - **Chart 2 (`Tet/Chart2Core.lean`, `Tet/CertExt2*.lean`, $0 \le y_2 \le y_1 \le y_0 < 21/10$, $y_0+y_1+y_2 \ge 21/5$)**: Exact 1-split 3D-simplex negativity certificate over the $(\lambda_1, \lambda_2)$ edge bisection (`10,660` degree-38 coefficients on each half, `21,320` total, all $\le -1$).

See [`REPLAY_SPEC.md`](REPLAY_SPEC.md) for the standalone clean-room JSON schema and exact zero-float verification equations so an independent replayer can verify `certificate/cert_102f_D19_s21_20_polish.json` from scratch without reading any author verifier code.

## Scope, Axioms & Measured Footprint

- **Main theorems**: `Tet.upper_bound` and `Tet.tet_beats_prior_records` in [`Solution.lean`](Solution.lean) (matching [`Challenge.lean`](Challenge.lean) and [`comparator.json`](comparator.json) verbatim).
- **Toolchain**: `leanprover/lean4:v4.36.0` + `mathlib` `v4.36.0`.
- **Axioms** (enforced by `#guard_msgs` in [`AxiomAudit.lean`](AxiomAudit.lean)):
  ```text
  'Tet.upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Tet.tet_beats_prior_records' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
  Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`. The sole placeholder `sorry` stubs are the two challenge declarations in `Challenge.lean` (outside the `Solution.lean` import closure). Zero `native_decide`, `unsafe`, `partial`, or `extern` anywhere.
- **Measured local workstation footprint** (AMD Ryzen 7 3800X 8C/16T, 31.9 GiB RAM, Windows 10, `leanprover/lean4:v4.36.0`):
  - `lake --wfail build` (`Tet` + `Solution`, batched in 4–6 concurrent workers for 32 GiB RAM): `exit 0`, `0` warnings (`4,592.4s` / `1h 16m 32s` across batches, peak ~`1.5 GiB`/worker).
  - `lake build Challenge`: `exit 0` (`8.8s`).
  - `lake env lean AxiomAudit.lean`: `exit 0` (`420.5s`).
  - `lake env leanchecker --fresh -v Solution`: `exit 0` (`9,176.5s` / `2h 32m 57s`, `9,670.3 MiB` / `9.44 GiB` peak working set).
  - Cross-check with Nakul Tiruviluamala's unmodified `[Tir2026-102f]` standalone zero-float Python 3 stdlib verifier (`verify_102f.py` @ `2c23ad9`, SHA-256 `067f16311ec87699c6cf3afd848f3a6b3e981df7a1fc179ec5e7f95df16d6226`, not bundled; runs all `15/15` planted-error negative controls unconditionally): `exit 0` (`40.1s`).
  - Repo footprint: `114` `.lean` files, max `1,961` physical lines/file (`Tet/GramW.lean`, `< 10,000`), `57.21 MiB` total payload (`< 500 MiB`), LF-only.

### Key Pinned SHA-256 Digests

| File | SHA-256 |
|---|---|
| `certificate/cert_102f_D19_s21_20_polish.json` | `12753dc5886b7a44535c310f2491a6f968acced86a0a140cbb13017588e36ca1` |
| `Solution.lean` | `c7319d37d18c9c4ffdfa9eb31a89fa9db4016acfdc7320f06d527b0d638dd62d` |
| `Challenge.lean` | `ac4643b566419c9210bf1d96a01e13db5a72bf548dd6a853b2a37af32edeadc0` |

Full checksums for all `125` payload files are listed in [`SHA256SUMS.txt`](SHA256SUMS.txt).

### Build and Verify

```bash
sha256sum -c SHA256SUMS.txt
lake --wfail build
lake build Challenge
lake env lean AxiomAudit.lean
lake env leanchecker --fresh -v Solution
# Optional cross-check with Nakul Tiruviluamala's unmodified [Tir2026-102f] verifier (not bundled):
curl -fsSL https://raw.githubusercontent.com/theslyprofessor/opt-certs-2026-12/2c23ad9e8aaf3cea253842fe8b0950d6d6e2f8d3/C_102f_ub_v1/verify_102f.py -o /tmp/verify_102f.py
echo "067f16311ec87699c6cf3afd848f3a6b3e981df7a1fc179ec5e7f95df16d6226  /tmp/verify_102f.py" | sha256sum -c -
python3 -B -O -W error /tmp/verify_102f.py certificate/cert_102f_D19_s21_20_polish.json
```

## Prior Literature

- **Cohn, Elkies (2003)**, *New upper bounds on sphere packings I*, Ann. of Math. 157, 689–714, [`arXiv:math/0110009`](https://arxiv.org/abs/math/0110009).
- **Dostert, Guzmán, de Oliveira Filho, Vallentin (2017)**, *New upper bounds for the density of translative packings of three-dimensional convex bodies with tetrahedral symmetry*, Discrete Comput. Geom. 58, 449–481, [`arXiv:1510.02331`](https://arxiv.org/abs/1510.02331) (`0.374568355`).
- **Pütz (2016)**, University of Cologne (`0.368333384`).
- **Houlberg (2026)**, [`ainders-tetrahedron-translative-palomar`](https://github.com/joangorting/ainders-tetrahedron-translative-palomar/tree/ddef4fb033bf03bdf1c40950f9eba33886c5857e), Lean 4.36.0 formalization of $\delta_T(T) \le 367565074 / 1000000000 = 0.367565074$ (`[Hou2026-102f]`, `PALOMAR-2026-12-22-000166` v1, [`doi:10.5281/zenodo.25543641`](https://doi.org/10.5281/zenodo.25543641)).
- **Tiruviluamala (2026)**, `[Tir2026-102f]`, degree-34 ($D = 17, s = 1$) provisional upper bound `367419733 / 1000000000 = 0.367419733*`.
- **Optimization Problems Ledger**: [Constant 102f](https://teorth.github.io/optimizationproblems/constants/102f.html).

## AI Assistance Disclosure

Prepared by Felix Kamieth with AI assistance (Google DeepMind Antigravity / Gemini) for the degree-38 SDP witness synthesis, exact integer certificate polishing, Lean 4.36.0 generalization from $D = 15$ to $D = 19$ with exact 1-split Chart 2 verification, clean-room documentation, and independent pre-submission red-team auditing. Every proof claim is mechanically verified end-to-end by Lean 4.36.0 (`lake --wfail build`, `AxiomAudit.lean`, `lake env leanchecker --fresh -v Solution`) and cross-checked against Nakul Tiruviluamala's unmodified `[Tir2026-102f]` standalone zero-float Python verifier (`15/15` negative controls rejected; not bundled).

## License

Adapted from Anders Houlberg's `ainders-tetrahedron-translative-palomar` (`Copyright (c) 2026 Anders Houlberg`) with an independent degree $D = 19$ ($2D = 38$) witness and exact 1-split Chart 2 formalization by Felix Kamieth (`Copyright (c) 2026 Felix Kamieth`). Licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
