# MathOverflow 506322: Off-Diagonal Word-Trace Randomness Does Not Force a Unitary Design

[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.35.0--rc2-blue.svg)](lean-toolchain)

A self-contained Lean 4 (`v4.35.0-rc2`, Mathlib `v4.35.0-rc2`) formalization and companion AMS LaTeX article resolving in the negative [MathOverflow Question 506322](https://mathoverflow.net/questions/506322) (*"Does off-diagonal trace randomness force a $t$-design?"*, posed by Ernie Meyers on December 25, 2025) across both proposed asymptotic regimes.

## Problem and Main Results

For a finite family `U = {U_1, ..., U_K}` of distinct unitaries in `U(d)` (`d >= 2`) and an integer `t >= 1`, compare the empirical and normalized Haar `(t, t)` mixed tensor moment operators on `(C^d)^(tensor t) tensor (C^d)^(tensor t)`,

```text
M_t(U) = (1 / K) * sum_{a = 1..K} U_a^(tensor t) tensor conj(U_a)^(tensor t),
P_t    = integral_{U(d)} U^(tensor t) tensor conj(U)^(tensor t) dU,
```

with the alternating word-trace coefficients `w_t(I, J) = (1 / d) Tr(U_{i_1}^* U_{j_1} ... U_{i_t}^* U_{j_t})` for `I, J in [K]^t`. An ensemble is stratified Haar-like at level `t` with constant `C` if there exists `B_t subset [K]^t x [K]^t` of size `|B_t| <= C K^t` such that `|w_t(I, J)| <= C d^(-1/2)` for all `(I, J)` outside `B_t`. MathOverflow Question 506322 asks whether this hypothesis forces `||M_t(U) - P_t||_op -> 0` as `d -> infinity`, either for fixed `t` with moderately growing `K(d)` or for fixed `K` with `t(d) ~ c log d`, or whether representation-theoretic pseudodesigns obstruct convergence.

We construct explicit deterministic real-orthogonal and genuinely complex compact-symplectic Brauer pseudodesigns achieving the maximal operator-norm defect `||M_t(U) - P_t||_op = 1` (with stronger `O(1 / d)` off-locus word-trace decay) in both regimes:

- **Haar Schur-Weyl fixed space, frame-potential identity, and sharp cardinality thresholds** (`Mathoverflow506322.lean#L231`, `Mathoverflow506322.lean#L990`, `Mathoverflow506322.lean#L1120`): `P_t` is a self-adjoint idempotent absorbing every `M_t(U)` with `||M_t(U) - P_t||_op <= 1` and equality whenever `M_t(U)` fixes a nonzero vector in `ker(P_t)`. For `t <= d`, `range(P_t)` has dimension `t!` (spanned by the linearly independent walled permutation vectors of `S_t`), `||M_t(U) - P_t||_HS^2 = Phi_t(U) - t!`, pairwise `O(1 / d)` decay forces a design when `K >> d^(2t)`, and every ensemble satisfies `||M_t(U) - P_t||_op >= sqrt(max(0, 1 / K - t! / d^(2t)))` (with `K >= d^(2t) / t!` for exact designs).
- **Weighted Sanov free-group entry bounds and Catalan/Kesten geometry** (`Mathoverflow506322.lean#L2620`): explicit Sanov generators in `SL_2(Z)` satisfy entry bounds `2 K (1 + 8 K)^(2t)`, inject modulo every prime `p > 2 K (1 + 8 K)^(2t)` up to word length `2t`, and yield exact balanced alternating word-locus bounds `C_t (K - 1)^t <= |B_t(K)| <= C_t K^t` (Catalan numbers `C_t`), exact formulas at `t = 1, 2, 3` and `K = 2` (`|B_t(2)| = choose(2t, t)`), `lim_{K -> infinity} |B_t(K)| / K^t = C_t`, and Kesten decay `lim_{t -> infinity} |B_t(K)| / K^(2t) = 0` for all `K >= 2`.
- **Real-orthogonal Sanov-Steinberg pseudodesigns and level-1 dichotomy** (`Mathoverflow506322.lean#L3390`, `Mathoverflow506322.lean#L4115`): every nonempty `O(d)` ensemble (`d >= 2`) has `||M_t(U) - P_t||_op = 1` for all `t >= 2` via the isotropic Brauer fixed vector in `ker(P_t)`. Realizing the `p`-dimensional Steinberg representation of `PGL_2(F_p)` in `O(p)` through an explicit Householder basis produces injective `K`-tuples with `|w_t(I, J)| <= 1 / p` off `B_t(K)` and `||M_t - P_t||_op = 1` (`t >= 2`), while the unreduced `P^1(F_p)` permutation representation gives `|w_1| <= 2 / (p + 1)` and `||M_1 - P_1||_op = 1` at `t = 1`.
- **Compact-symplectic Swierczkowski-Steinberg pseudodesigns and frame-potential hierarchy** (`Mathoverflow506322.lean#L4935`, `Mathoverflow506322.lean#L6029`): every nonempty `USp(2m)` ensemble (`m >= 1`) has `||M_t(V) - P_t||_op = 1` for all `t >= 2` via the skew-symmetric symplectic singlet vector. Tensoring rational Swierczkowski `SU(2) = USp(2)` generators with the orthogonal Steinberg representation gives genuinely complex injective pseudodesigns in `USp(2p) subset U(2p)` (separated from projective `O(2p)` by the Dyson transpose-trace invariant `|tr_{2p}(V_0^T V_0)|^2 = 49 / 625 < 1`) with `|w_t(I, J)| <= 2 / (2p)` off `B_t(K)` and exact `Phi_2` comparisons across `O(d)`, `USp(2m)`, `std_d(S_{d+1})` (`Phi_2 = 4`), and `PGL_2(F_p)` (`Phi_2 = p + 1`).
- **Complete two-regime negative resolution** (`Mathoverflow506322.lean#L6760`): refutes convergence in Regime I for every `t >= 1` and `alpha > 0` (constructing `K(d) -> infinity` with `K(d) <= d^alpha`, constant `C > 0`, and cofinally many `d` carrying injective `C`-stratified Haar-like `U` with `||M_t(U) - P_t||_op = 1`) and in Regime II for every `K >= 2` and every `0 < c < (2 log(1 + 8 K))^(-1)` (with `C(t) / K^t -> 0` and cofinally many prime dimensions in both `O(p)` and `USp(2p)` achieving `||M_{floor(c log d)} - P_{floor(c log d)}||_op = 1`).

## Exported Theorems

| Declaration | Location | Summary |
| :--- | :--- | :--- |
| `Mathoverflow506322.haarMomentOp_isOrthogonalProjection` | `Mathoverflow506322.lean#L231` | Self-adjoint idempotence, invariance, absorption, and unit-gap criterion for `P_t` |
| `Mathoverflow506322.schur_weyl_haar_fixed_space` | `Mathoverflow506322.lean#L990` | Unitary Schur-Weyl fixed space (`t <= d`), walled permutation basis, dimension `t!` |
| `Mathoverflow506322.frame_potential_and_sharp_pairwise_threshold` | `Mathoverflow506322.lean#L1120` | Defect `Phi_t(U) - t!`, pairwise design criterion, and cardinality lower bounds |
| `Mathoverflow506322.sanov_free_group_and_catalan_locus` | `Mathoverflow506322.lean#L2620` | Sanov `SL_2(Z)` entry bounds, mod-`p` fidelity, Catalan and Kesten laws for `B_t(K)` |
| `Mathoverflow506322.realOrthogonal_momentOp_gap_eq_one` | `Mathoverflow506322.lean#L3390` | Exact defect `||M_t(U) - P_t||_op = 1` for all `O(d)` ensembles (`d >= 2, t >= 2`) |
| `Mathoverflow506322.orthogonal_brauer_pseudodesign` | `Mathoverflow506322.lean#L4115` | Deterministic `O(p)` Sanov-Steinberg pseudodesigns and level-1 dichotomy |
| `Mathoverflow506322.compactSymplectic_momentOp_gap_eq_one` | `Mathoverflow506322.lean#L4935` | Exact defect `||M_t(V) - P_t||_op = 1` for all `USp(2m)` ensembles (`m >= 1, t >= 2`) |
| `Mathoverflow506322.symplectic_pseudodesign_and_frame_potentials` | `Mathoverflow506322.lean#L6029` | Complex `USp(2p)` Swierczkowski-Steinberg pseudodesigns, Dyson trace, `Phi_2` hierarchy |
| `Mathoverflow506322.mathoverflow_506322` | `Mathoverflow506322.lean#L6760` | Complete two-regime negative resolution of MathOverflow Question 506322 |

## Repository Layout

- `Mathoverflow506322.lean` (7,264 lines): complete formalization with 6 public Mathlib imports (`Mathlib.Algebra.Field.ZMod`, `Mathlib.Analysis.CStarAlgebra.Matrix`, `Mathlib.MeasureTheory.Group.Integral`, `Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap`, `Mathlib.MeasureTheory.Measure.Haar.Basic`, `Mathlib.Topology.Algebra.Star.Unitary`), 43 tactic-free public definitions, 9 exported theorems, and 104 private helper declarations (156 declarations total).
- `Challenge.lean` (392 lines) and `Solution.lean`: comparator interface stating the 43 public definitions and 9 exported theorem signatures without proof and re-exporting `Mathoverflow506322`.
- `comparator.json`: kernel-level verification manifest for `comparator` (including `nanoda_lib`) listing all 9 exported theorems and permitting solely `propext`, `Quot.sound`, and `Classical.choice`.
- `formalization.yaml`: machine-validated `v0.4` formalization metadata and alignment specification.
- `paper/mathoverflow_506322.tex` and `paper/mathoverflow_506322.pdf`: self-contained 15-page AMS LaTeX article and compiled PDF.
- `scripts/`, `test/`, `docbuild/`, `.github/workflows/`: source hygiene checks, `formalization.yaml` validator and test suite, `doc-gen4` configuration, and CI workflows.

## Verification

Build the formalization and run the strict Mathlib linter suite and static checks:

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py Mathoverflow506322.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
./scripts/verify-comparator.sh
```

Every exported theorem compiles under `leanprover/lean4:v4.35.0-rc2` with `-DwarningAsError=true` and the Mathlib standard linter set at default heartbeat and recursion-depth limits, with zero `sorry`, zero `decide` or `native_decide`, zero `set_option`, and only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
