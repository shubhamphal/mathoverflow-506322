module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# Deterministic Representation-Theoretic Pseudodesigns and Sharp Trace Thresholds in `U(d)`

Complete resolution of MathOverflow question 506322 (Ernie Meyers, December 2025) on whether
stratified Haar-like decay of alternating word traces forces a finite subset of `U(d)` to be an
approximate unitary `t`-design. We construct zero-probability, deterministic, absolutely
irreducible finite pseudodesigns with optimal `O(d^{-1})` off-diagonal alternating word traces
outside a Catalan-sized freely trivial locus and maximal operator-norm defect `‖M_t - P_t‖ = 1`
across three distinct invisible sectors (symmetric orthogonal Brauer `O(p)` via the Steinberg
representation of `PGL_2(𝔽_p)` on Sanov free generators, skew-symmetric symplectic Brauer
`USp(2p)` via Swierczkowski-Lipschitz quaternion twists, and the non-Brauer partition-algebra
singleton sector), in both fixed-`t` growing-`K` and fixed-`K` logarithmic-`t` regimes, together
with the exact level-`1` Schur-Weyl frame-potential threshold, universal sample-size bounds, and
transpose-trace symmetry diagnostics.
-/

namespace Mathoverflow506322

/-- Basis index type of the `(t, t)` mixed tensor space `(ℂ^d)^{⊗ t} ⊗ (ℂ^d)^{⊗ t}`. -/
abbrev TensorIdx (d t : ℕ) : Type :=
  (Fin t → Fin d) × (Fin t → Fin d)

/-- The Hilbert space `(ℂ^d)^{⊗ t} ⊗ (ℂ^d)^{⊗ t}` with its standard orthonormal tensor basis. -/
abbrev TensorSpace (d t : ℕ) : Type :=
  EuclideanSpace ℂ (TensorIdx d t)

/-- Matrix of the mixed tensor power `U^{⊗ t} ⊗ conj(U)^{⊗ t}` in the standard tensor basis. -/
def tensorPowerMatrix {d : ℕ} (t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (TensorIdx d t) (TensorIdx d t) ℂ :=
  Matrix.of fun p q =>
    (∏ r : Fin t, U (p.1 r) (q.1 r)) * (∏ r : Fin t, star (U (p.2 r) (q.2 r)))

/-- Bounded linear operator `U^{⊗ t} ⊗ conj(U)^{⊗ t}` on `(ℂ^d)^{⊗ t} ⊗ (ℂ^d)^{⊗ t}`. -/
noncomputable def tensorPowerOp {d : ℕ} (t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    TensorSpace d t →L[ℂ] TensorSpace d t :=
  (Matrix.toEuclideanLin (tensorPowerMatrix t U)).toContinuousLinearMap

/-- Empirical `t`-th moment operator `M_t = (1 / K) ∑_{a=1}^K U_a^{⊗ t} ⊗ conj(U_a)^{⊗ t}` of a
finite family `U : Fin K → U(d)`. -/
noncomputable def momentOp {d K : ℕ} (t : ℕ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) :
    TensorSpace d t →L[ℂ] TensorSpace d t :=
  ((K : ℂ)⁻¹) • ∑ a : Fin K, tensorPowerOp t (U a).1

/-- Haar `t`-th moment operator `P_t = ∫_{U(d)} U^{⊗ t} ⊗ conj(U)^{⊗ t} dU` with respect to the
normalized Haar probability measure on the compact unitary group `U(d)`. -/
noncomputable def haarMomentOp (d t : ℕ) :
    TensorSpace d t →L[ℂ] TensorSpace d t :=
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  let _ : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) :=
    isCompact_iff_compactSpace.mp
      ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
          isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        (isClosed_unitary (R := Matrix (Fin d) (Fin d) ℂ))
        fun _ hU i _ j _ =>
          mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j))
  ∫ U : Matrix.unitaryGroup (Fin d) ℂ, tensorPowerOp t U.1
    ∂(MeasureTheory.Measure.haarMeasure ⊤)

private lemma compactSpace_unitaryGroup (d : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) :=
  isCompact_iff_compactSpace.mp
    ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        (isClosed_unitary (R := Matrix (Fin d) (Fin d) ℂ))
      fun _ hU i _ j _ =>
        mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j))

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →L[ℂ] E) (x : E) : (A * B) x = A (B x) := rfl

/-- A finite unitary ensemble is an `ε`-approximate unitary `t`-design if `‖M_t - P_t‖_op ≤ ε`. -/
def IsApproxUnitaryDesign {d K : ℕ} (t : ℕ) (ε : ℝ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ‖momentOp t U - haarMomentOp d t‖ ≤ ε

/-- A finite unitary ensemble is an exact unitary `t`-design if `M_t = P_t`. -/
def IsExactUnitaryDesign {d K : ℕ} (t : ℕ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  momentOp t U = haarMomentOp d t

/-- Normalized matrix trace `tr_d(X) = (1 / d) Tr(X)` on `M_d(ℂ)`. -/
noncomputable def normalizedTrace {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((d : ℂ)⁻¹) * X.trace

/-- Alternating word-trace coefficient `w_t(I, J) = tr_d(U_{i_1}^* U_{j_1} ⋯ U_{i_t}^* U_{j_t})`
for multi-indices `I, J : Fin t → Fin K`. -/
noncomputable def wordTrace {d K : ℕ} (t : ℕ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) (I J : Fin t → Fin K) : ℂ :=
  normalizedTrace ((List.ofFn fun r : Fin t => star (U (I r)).1 * (U (J r)).1).prod)

/-- Stratified Haar-like alternating word-trace hypothesis at level `t` with constant `C`. -/
def IsStratifiedHaarLike {d K : ℕ} (t : ℕ) (C : ℝ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ B : Finset ((Fin t → Fin K) × (Fin t → Fin K)),
    (B.card : ℝ) ≤ C * (K : ℝ) ^ t ∧
    ∀ p : (Fin t → Fin K) × (Fin t → Fin K), p ∉ B →
      ‖wordTrace t U p.1 p.2‖ ≤ C / Real.sqrt (d : ℝ)

/-- The `t`-th unitary frame potential `Φ_t(U) = (1 / K^2) ∑_{i, j} |Tr(U_i^* U_j)|^{2 t}`. -/
noncomputable def framePotential {d K : ℕ} (t : ℕ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  ((K : ℝ) ^ 2)⁻¹ * ∑ i : Fin K, ∑ j : Fin K,
    ‖(star (U i).1 * (U j).1).trace‖ ^ (2 * t)

/-- Squared Hilbert-Schmidt (Frobenius) norm `∑_{p, q} ‖⟨e_p, T e_q⟩‖^2` on `TensorSpace d t`. -/
noncomputable def hsNormSq {d t : ℕ}
    (T : TensorSpace d t →L[ℂ] TensorSpace d t) : ℝ :=
  ∑ q : TensorIdx d t, ‖T (EuclideanSpace.single q 1)‖ ^ 2

private lemma tensorPowerMatrix_one (d t : ℕ) :
    tensorPowerMatrix t (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext p q
  simp only [tensorPowerMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · rw [if_neg hpq]
    have hne : (∃ r, p.1 r ≠ q.1 r) ∨ (∃ r, p.2 r ≠ q.2 r) := by
      by_contra h
      apply hpq
      refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
      · by_contra hr; exact h (Or.inl ⟨r, hr⟩)
      · by_contra hr; exact h (Or.inr ⟨r, hr⟩)
    rcases hne with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]), zero_mul]
    · rw [Finset.prod_eq_zero (f := fun r => star (if p.2 r = q.2 r then (1 : ℂ) else 0))
        (Finset.mem_univ r) (by rw [if_neg hr, star_zero]), mul_zero]

private lemma tensorPowerMatrix_mul {d : ℕ} (t : ℕ) (U V : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowerMatrix t (U * V) = tensorPowerMatrix t U * tensorPowerMatrix t V := by
  ext p q
  simp only [tensorPowerMatrix, Matrix.of_apply, Matrix.mul_apply, star_sum, star_mul]
  rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Finset.prod_mul_distrib]
  ring

private lemma tensorPowerMatrix_star {d : ℕ} (t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowerMatrix t (star U) = star (tensorPowerMatrix t U) := by
  ext p q
  simp only [tensorPowerMatrix, Matrix.of_apply, Matrix.star_apply,
    star_mul, star_prod, star_star]; rw [mul_comm]

private lemma tensorPowerMatrix_trace {d : ℕ} (t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    (tensorPowerMatrix t U).trace = ((‖U.trace‖ ^ (2 * t) : ℝ) : ℂ) := by
  have hprod : (∑ f : Fin t → Fin d, ∏ r : Fin t, U (f r) (f r)) = U.trace ^ t := by
    simp only [Matrix.trace, Matrix.diag]
    exact (Fintype.prod_sum (fun (_ : Fin t) (i : Fin d) => U i i)).symm.trans (by simp)
  have hprod_star :
      (∑ f : Fin t → Fin d, ∏ r : Fin t, star (U (f r) (f r))) = star (U.trace) ^ t := by
    simp only [Matrix.trace, Matrix.diag, star_sum]
    exact (Fintype.prod_sum (fun (_ : Fin t) (i : Fin d) => star (U i i))).symm.trans (by simp)
  simp only [Matrix.trace, Matrix.diag, tensorPowerMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type]; dsimp only
  rw [← Finset.sum_mul_sum, hprod, hprod_star, ← mul_pow,
    RCLike.star_def, RCLike.mul_conj, pow_mul]; norm_cast

private lemma tensorPowerOp_one (d t : ℕ) :
    tensorPowerOp t (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x p
  simp [tensorPowerOp, tensorPowerMatrix_one]

private lemma tensorPowerOp_mul {d : ℕ} (t : ℕ) (U V : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowerOp t (U * V) = tensorPowerOp t U * tensorPowerOp t V := by
  apply ContinuousLinearMap.ext fun x => ?_
  ext p
  simp only [tensorPowerOp, tensorPowerMatrix_mul, LinearMap.coe_toContinuousLinearMap',
    clm_mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma tensorPowerOp_star {d : ℕ} (t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    tensorPowerOp t (star U) = star (tensorPowerOp t U) := by
  apply ContinuousLinearMap.ext fun x => ?_
  apply ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap',
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
  rw [tensorPowerMatrix_star, Matrix.star_eq_conjTranspose, Matrix.star_mulVec,
    dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star,
    dotProduct_comm]

private lemma tensorPowerOp_norm_eq {d : ℕ} (t : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (v : TensorSpace d t) :
    ‖tensorPowerOp t U.1 v‖ = ‖v‖ := by
  have hsu : star (tensorPowerOp t U.1) * tensorPowerOp t U.1 = 1 := by
    rw [← tensorPowerOp_star, ← tensorPowerOp_mul, Matrix.mem_unitaryGroup_iff'.mp U.2,
      tensorPowerOp_one]
  have hinner : (inner ℂ (tensorPowerOp t U.1 v) (tensorPowerOp t U.1 v)) = (inner ℂ v v) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← clm_mul_apply, hsu, one_apply_eq_self]
  have hsq : ‖tensorPowerOp t U.1 v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hr := congrArg Complex.re hinner
    simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, sq, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hr
    simpa only [sq] using hr
  nlinarith [norm_nonneg (tensorPowerOp t U.1 v), norm_nonneg v]

private lemma continuous_tensorPowerOp (d t : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => tensorPowerOp t U.1) := by
  have hmat : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ =>
      tensorPowerMatrix t U.1) := by
    refine continuous_matrix fun p q => ?_
    simp only [tensorPowerMatrix, Matrix.of_apply]
    refine Continuous.mul (continuous_finsetProd _ fun r _ => ?_)
      (continuous_finsetProd _ fun r _ => ?_)
    · exact (continuous_apply (q.1 r)).comp
        ((continuous_apply (p.1 r)).comp continuous_subtype_val)
    · exact continuous_star.comp ((continuous_apply (q.2 r)).comp
        ((continuous_apply (p.2 r)).comp continuous_subtype_val))
  let L : Matrix (TensorIdx d t) (TensorIdx d t) ℂ →ₗ[ℂ]
      (TensorSpace d t →L[ℂ] TensorSpace d t) :=
    LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  exact L.continuous_of_finiteDimensional.comp hmat

/-- **Haar Moment Projector and Spectral-Defect Criterion**: `P_t = haarMomentOp d t` is the
self-adjoint orthogonal projection onto the `U(d)`-invariant subspace of `(ℂ^d)^{⊗ t} ⊗
(ℂ^d)^{⊗ t}`; every nonempty empirical moment operator `M_t` satisfies `M_t P_t = P_t M_t = P_t`
and `‖M_t - P_t‖ ≤ 1`; and any nonzero vector `v` fixed by `M_t` and annihilated by `P_t` forces
the exact maximal operator-norm defect `‖M_t - P_t‖ = 1`. -/
theorem haarMomentOp_isOrthogonalProjection (d t : ℕ) :
    let P := haarMomentOp d t
    star P = P ∧ P * P = P ∧
    (∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      tensorPowerOp t V.1 * P = P ∧ P * tensorPowerOp t V.1 = P) ∧
    (∀ v : TensorSpace d t,
      P v = v ↔ ∀ V : Matrix.unitaryGroup (Fin d) ℂ, tensorPowerOp t V.1 v = v) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ U : Fin K → Matrix.unitaryGroup (Fin d) ℂ,
      momentOp t U * P = P ∧ P * momentOp t U = P ∧
      ‖momentOp t U - P‖ ≤ 1 ∧
      ((∃ v : TensorSpace d t, v ≠ 0 ∧ momentOp t U v = v ∧ P v = 0) →
        ‖momentOp t U - P‖ = 1)) := by
  intro P
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
  let _ : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
  let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := compactSpace_unitaryGroup d
  let μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
    MeasureTheory.Measure.haarMeasure ⊤
  have hprob : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨by simpa [μ] using MeasureTheory.Measure.haarMeasure_self (K₀ := (⊤ :
      TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ)))⟩
  have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => tensorPowerOp t U.1) :=
    continuous_tensorPowerOp d t
  have hint : MeasureTheory.Integrable
      (fun U : Matrix.unitaryGroup (Fin d) ℂ => tensorPowerOp t U.1) μ :=
    MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun
      U => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v =>
      by rw [tensorPowerOp_norm_eq, one_mul])
  let _ : IsScalarTower ℂ (TensorSpace d t →L[ℂ] TensorSpace d t)
      (TensorSpace d t →L[ℂ] TensorSpace d t) := ⟨fun _ _ _ => by ext; rfl⟩
  let _ : SMulCommClass ℂ (TensorSpace d t →L[ℂ] TensorSpace d t)
      (TensorSpace d t →L[ℂ] TensorSpace d t) :=
    ⟨fun c A B => ContinuousLinearMap.ext fun x => (map_smul A c (B x)).symm⟩
  have habs : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
      tensorPowerOp t V.1 * P = P ∧ P * tensorPowerOp t V.1 = P := fun V => by
    constructor
    · let Lmul : (TensorSpace d t →L[ℂ] TensorSpace d t) →L[ℂ]
          (TensorSpace d t →L[ℂ] TensorSpace d t) :=
        ContinuousLinearMap.mul ℂ (TensorSpace d t →L[ℂ] TensorSpace d t) (tensorPowerOp t V.1)
      have h1 : tensorPowerOp t V.1 * P =
          ∫ U, tensorPowerOp t (V * U).1 ∂μ := by
        have hPeq : P = ∫ U, tensorPowerOp t U.1 ∂μ := rfl; rw [hPeq]; change Lmul _ = _
        rw [← ContinuousLinearMap.integral_comp_comm Lmul hint]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U =>
          (tensorPowerOp_mul t V.1 U.1).symm)
      rw [h1]
      exact MeasureTheory.integral_mul_left_eq_self
        (fun U : Matrix.unitaryGroup (Fin d) ℂ => tensorPowerOp t U.1) V
    · let Rmul : (TensorSpace d t →L[ℂ] TensorSpace d t) →L[ℂ]
          (TensorSpace d t →L[ℂ] TensorSpace d t) :=
        (ContinuousLinearMap.mul ℂ (TensorSpace d t →L[ℂ] TensorSpace d t)).flip
          (tensorPowerOp t V.1)
      have h1 : P * tensorPowerOp t V.1 =
          ∫ U, tensorPowerOp t (U * V).1 ∂μ := by
        have hPeq : P = ∫ U, tensorPowerOp t U.1 ∂μ := rfl; rw [hPeq]; change Rmul _ = _
        rw [← ContinuousLinearMap.integral_comp_comm Rmul hint]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U =>
          (tensorPowerOp_mul t U.1 V.1).symm)
      rw [h1]
      have hrm : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => U * V) :=
        continuous_id.mul continuous_const
      let ν : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ) := μ.map (· * V)
      have hνL : ν.IsMulLeftInvariant :=
        ⟨fun g => by
          rw [MeasureTheory.Measure.map_map (continuous_const_mul g).measurable hrm.measurable]
          have hfn : ((g * ·) ∘ (· * V)) = ((· * V) ∘ (g * ·)) :=
            funext fun x => (mul_assoc g x V).symm
          rw [hfn, ← MeasureTheory.Measure.map_map hrm.measurable (continuous_const_mul
            g).measurable,
            MeasureTheory.map_mul_left_eq_self μ g]⟩
      have hν_eq : ν = μ := by
        have hν1 : ν (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin d) ℂ)) = 1 :=
          by
          change ν Set.univ = 1
          rw [MeasureTheory.Measure.map_apply hrm.measurable MeasurableSet.univ, Set.preimage_univ,
            MeasureTheory.measure_univ]
        let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
          (inferInstance : SecondCountableTopology (Fin d → Fin d → ℂ))
        let _ : SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) :=
          TopologicalSpace.Subtype.secondCountableTopology _
        rw [MeasureTheory.Measure.haarMeasure_unique ν ⊤, hν1, one_smul]
      have hmap := MeasureTheory.integral_map hrm.aemeasurable
        (hν_eq.symm ▸ hint.aestronglyMeasurable)
      exact hmap.symm.trans (by change ∫ y, tensorPowerOp t y.1 ∂ν = P; rw [hν_eq]; rfl)
  have hstar : star P = P := by
    have hsR : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, star P * tensorPowerOp t V.1 = star P :=
      fun V => by
        have h0 := congrArg star (habs V⁻¹).1
        rwa [star_mul, ← tensorPowerOp_star, show star (V⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 =
          V.1 from star_star V.1] at h0
    let Lsp : (TensorSpace d t →L[ℂ] TensorSpace d t) →L[ℂ]
        (TensorSpace d t →L[ℂ] TensorSpace d t) :=
      ContinuousLinearMap.mul ℂ _ (star P)
    have hspP : star P * P = star P := by
      have h1 : star P * P = Lsp (∫ U, tensorPowerOp t U.1 ∂μ) := rfl
      rw [h1, ← ContinuousLinearMap.integral_comp_comm Lsp hint]
      exact (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsR)).trans
        (by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul])
    have h0 := congrArg star hspP
    rw [star_mul, star_star] at h0
    exact hspP.symm.trans h0
  have hidem : P * P = P := by
    let Rmul : (TensorSpace d t →L[ℂ] TensorSpace d t) →L[ℂ]
        (TensorSpace d t →L[ℂ] TensorSpace d t) :=
      (ContinuousLinearMap.mul ℂ (TensorSpace d t →L[ℂ] TensorSpace d t)).flip P
    have hPeq : P = ∫ U, tensorPowerOp t U.1 ∂μ := rfl; conv_lhs => rw [hPeq]
    change Rmul _ = P
    rw [← ContinuousLinearMap.integral_comp_comm Rmul hint]
    refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U =>
      (habs U).1)).trans ?_
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hfix : ∀ v : TensorSpace d t,
      P v = v ↔ ∀ V : Matrix.unitaryGroup (Fin d) ℂ, tensorPowerOp t V.1 v = v := fun v => by
    constructor
    · intro hv V
      rw [← hv, ← clm_mul_apply, (habs V).1]
    · intro hv
      let ev : (TensorSpace d t →L[ℂ] TensorSpace d t) →L[ℂ] TensorSpace d t :=
        ContinuousLinearMap.apply ℂ (TensorSpace d t) v
      have hPeq : P = ∫ U, tensorPowerOp t U.1 ∂μ := rfl; rw [hPeq]; change ev _ = v
      rw [← ContinuousLinearMap.integral_comp_comm ev hint]
      exact (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun U => hv U)).trans
        (by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul])
  refine ⟨hstar, hidem, habs, hfix, fun {K} hK U => ?_⟩
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmR : momentOp t U * P = P := by
    simp only [momentOp, smul_mul_assoc, Finset.sum_mul, (habs _).1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hK0, one_smul]
  have hmL : P * momentOp t U = P := by
    simp only [momentOp, mul_smul_comm, Finset.mul_sum, (habs _).2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hK0, one_smul]
  have hM_norm : ∀ w : TensorSpace d t, ‖momentOp t U w‖ ≤ ‖w‖ := fun w => by
    simp only [momentOp, smul_apply, FunLike.coe_sum,
      Finset.sum_apply, norm_smul, norm_inv, Complex.norm_natCast]
    have hsum : ‖∑ a : Fin K, tensorPowerOp t (U a).1 w‖ ≤ (K : ℝ) * ‖w‖ := by
      calc ‖∑ a : Fin K, tensorPowerOp t (U a).1 w‖
          ≤ ∑ a : Fin K, ‖tensorPowerOp t (U a).1 w‖ := norm_sum_le _ _
        _ = (K : ℝ) * ‖w‖ := by simp [tensorPowerOp_norm_eq]
    have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    calc (K : ℝ)⁻¹ * ‖∑ a : Fin K, tensorPowerOp t (U a).1 w‖
        ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖w‖) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hKR.le)
      _ = ‖w‖ := inv_mul_cancel_left₀ hKR.ne' _
  have horth_norm : ∀ w : TensorSpace d t, ‖w - P w‖ ≤ ‖w‖ := fun w => by
    have horth : (inner ℂ (P w) (w - P w)) = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        hstar, map_sub, ← clm_mul_apply, hidem, sub_self, inner_zero_right]
    have hadd : P w + (w - P w) = w := add_sub_cancel _ _
    have hpyth : ‖w‖ ^ 2 = ‖P w‖ ^ 2 + ‖w - P w‖ ^ 2 := by
      conv_lhs => rw [← hadd]
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P w) (w - P w) horth
      linarith
    nlinarith [sq_nonneg ‖P w‖, norm_nonneg w, norm_nonneg (w - P w)]
  have hle1 : ‖momentOp t U - P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
      have hfac : (momentOp t U - P) w = momentOp t U (w - P w) := by
        rw [sub_apply, map_sub, ← clm_mul_apply, hmR]
      rw [one_mul, hfac]
      exact (hM_norm (w - P w)).trans (horth_norm w)
  refine ⟨hmR, hmL, hle1, ?_⟩
  rintro ⟨v, hv0, hMv, hPv⟩
  refine le_antisymm hle1 ?_
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have happ : ‖(momentOp t U - P) v‖ = 1 * ‖v‖ := by
    rw [sub_apply, hMv, hPv, sub_zero, one_mul]
  have hle := (momentOp t U - P).le_opNorm v
  rw [happ] at hle
  exact le_of_mul_le_mul_right hle hpos

/-! ### Section 2: Schur-Weyl Fixed Space, Frame Potential, and Sharp Pairwise-Trace Threshold -/

/-- Walled permutation vector `W_π = ∑_I e_I ⊗ e_{I ∘ π}` in `(ℂ^d)^{⊗ t} ⊗ (ℂ^d)^{⊗ t}`. -/
def walledPermVec (d t : ℕ) (π : Equiv.Perm (Fin t)) : TensorSpace d t :=
  WithLp.toLp 2 fun p => if p.2 = p.1 ∘ π then (1 : ℂ) else 0

private lemma tensorPowerOp_walledPermVec {d t : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) (π : Equiv.Perm (Fin t)) :
    tensorPowerOp t U.1 (walledPermVec d t π) = walledPermVec d t π := by
  have huu : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  ext p
  simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, tensorPowerMatrix, Matrix.of_apply, walledPermVec, mul_ite,
    mul_one, mul_zero]
  rw [Fintype.sum_prod_type]
  have hcollapse : ∀ f : Fin t → Fin d,
      (∑ g : Fin t → Fin d, if g = f ∘ π then
        (∏ r : Fin t, U.1 (p.1 r) (f r)) * (∏ r : Fin t, star (U.1 (p.2 r) (g r))) else 0) =
      ∏ r : Fin t, (U.1 (p.1 r) (f r) * star (U.1 (p.2 (π.symm r)) (f r))) := fun f => by
    rw [Finset.sum_ite_eq' Finset.univ (f ∘ π), if_pos (Finset.mem_univ _)]
    have hreindex : (∏ r : Fin t, star (U.1 (p.2 r) (f (π r)))) =
        ∏ r : Fin t, star (U.1 (p.2 (π.symm r)) (f r)) :=
      (Equiv.prod_comp π.symm (fun r => star (U.1 (p.2 r) (f (π r))))).symm.trans
        (Finset.prod_congr rfl fun r _ => by simp)
    change (∏ r, U.1 (p.1 r) (f r)) * (∏ r, star (U.1 (p.2 r) (f (π r)))) = _
    rw [hreindex, ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun f _ => hcollapse f]
  rw [← Fintype.prod_sum (fun (r : Fin t) (x : Fin d) =>
    U.1 (p.1 r) x * star (U.1 (p.2 (π.symm r)) x))]
  have hentry : ∀ r : Fin t,
      (∑ x : Fin d, U.1 (p.1 r) x * star (U.1 (p.2 (π.symm r)) x)) =
      if p.1 r = p.2 (π.symm r) then (1 : ℂ) else 0 := fun r => by
    have h := congrFun (congrFun huu (p.1 r)) (p.2 (π.symm r))
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  simp_rw [hentry]
  by_cases heq : p.2 = p.1 ∘ π
  · rw [if_pos heq]
    exact Finset.prod_eq_one fun r _ => by simp [heq]
  · rw [if_neg heq]
    have hex : ∃ r : Fin t, p.1 r ≠ p.2 (π.symm r) := by
      by_contra h
      apply heq; ext s
      have hs : ¬ p.1 (π s) ≠ p.2 (π.symm (π s)) := fun hn => h ⟨π s, hn⟩
      rw [not_not, Equiv.symm_apply_apply] at hs
      exact congrArg Fin.val hs.symm
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

/-- Diagonal phase unitary `diag(z_0, ..., z_{d-1}) ∈ U(d)` for `‖z_x‖ = 1`. -/
private def diagPhaseUnitary {d : ℕ} (z : Fin d → ℂ) (hz : ∀ x, z x * star (z x) = 1) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.diagonal z, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Pi.star_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · rw [mul_comm]; exact hz i
    · rfl⟩

/-- Permutation unitary matrix `P_σ ∈ U(d)` associated to `σ : Equiv.Perm (Fin d)`. -/
private def permUnitary {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.of fun i j => if i = σ j then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, (apply_ite star), star_one,
      star_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i) (fun k _ hk => by
      rw [if_neg hk, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
    simp [σ.injective.eq_iff]⟩

/-- Rational `(4/5, 3/5)` Pythagorean Givens rotation in the `(a, b)`-plane (`a ≠ b`). -/
private noncomputable def pythGivensUnitary {d : ℕ} (a b : Fin d) (hab : a ≠ b) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  ⟨Matrix.of fun i j =>
      if i = a ∧ j = a then (4 / 5 : ℂ)
      else if i = a ∧ j = b then (-3 / 5 : ℂ)
      else if i = b ∧ j = a then (3 / 5 : ℂ)
      else if i = b ∧ j = b then (4 / 5 : ℂ)
      else if i = j then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hi : i = a
    · subst hi
      rw [← Finset.sum_subset (Finset.subset_univ ({i, b} : Finset (Fin d))) (fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [hk.1, hk.2, hab]),
        Finset.sum_pair hab]
      by_cases hj : j = i
      · subst hj; simp [hab, hab.symm]; norm_num
      · by_cases hjb : j = b
        · subst hjb; simp [hab, hab.symm]; norm_num
        · simp [hj, hjb, Ne.symm hj, Ne.symm hjb, hab, hab.symm]
    · by_cases hib : i = b
      · subst hib
        rw [← Finset.sum_subset (Finset.subset_univ ({a, i} : Finset (Fin d))) (fun k _ hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [hk.1, hk.2]),
          Finset.sum_pair hab]
        by_cases hja : j = a
        · subst hja; simp [hab, hab.symm]; norm_num
        · by_cases hj : j = i
          · subst hj; simp [hab.symm]; norm_num
          · simp [hja, hj, Ne.symm hja, Ne.symm hj, hab, hab.symm]
      · rw [Finset.sum_eq_single i (fun k _ hk => by
          have : ¬ (k = i) := hk
          by_cases hka : k = a
          · subst hka; by_cases hj1 : j = k
            · subst hj1; simp [hi, Ne.symm hi, hib, hab]
            · by_cases hj2 : j = b <;>
                simp [hj1, hj2, Ne.symm hj1, hi, Ne.symm hi, hib, hab, hab.symm]
          · by_cases hkb : k = b
            · subst hkb; by_cases hj2 : j = k
              · subst hj2; simp [hi, hib, Ne.symm hib, hab.symm]
              · by_cases hj1 : j = a <;>
                  simp [hj1, hj2, Ne.symm hj2, hi, hib, Ne.symm hib, hab, hab.symm]
            · simp [hka, hkb, hk]) (fun h => absurd (Finset.mem_univ _) h)]
        by_cases hj : j = i
        · subst hj; simp [hi, hib]
        · simp [hi, hib, Ne.symm hj]⟩

/-- Unitary invariants vanish off multiset-balanced pairs `(I, J)`, proved via a single rational
`(3/5 + 4i/5)` phase in coordinate `x`. -/
private lemma unitary_fixed_balanced {d t : ℕ} {w : TensorSpace d t}
    (hw : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, tensorPowerOp t V.1 w = w)
    (p : TensorIdx d t) (hx_ne : ∃ x : Fin d,
      (Finset.univ.filter fun r => p.1 r = x).card ≠
      (Finset.univ.filter fun r => p.2 r = x).card) :
    w.ofLp p = 0 := by
  rcases hx_ne with ⟨x, hne⟩
  let ζ : ℂ := (3 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I
  have hζu : ζ * star ζ = 1 := by
    simp only [ζ, map_add, map_div₀, map_ofNat, map_mul, Complex.star_def, Complex.conj_I,
      mul_neg]
    rw [show ((3 : ℂ) / 5 + 4 / 5 * Complex.I) * (3 / 5 + -(4 / 5 * Complex.I)) =
      9 / 25 - 16 / 25 * (Complex.I ^ 2) by ring, Complex.I_sq]; norm_num
  have hζ_pow : ∀ k : ℕ, 1 ≤ k → ζ ^ k ≠ 1 := by
    have hmod : ∀ k : ℕ, 1 ≤ k → ∃ a b : ℤ,
        ((3 : ℂ) + 4 * Complex.I) ^ k = (a : ℂ) + (b : ℂ) * Complex.I ∧
          a % 5 = 3 ∧ b % 5 = 4 := by
      intro k hk
      induction k with
      | zero => omega
      | succ n ih =>
        cases n with
        | zero => exact ⟨3, 4, by simp, by omega, by omega⟩
        | succ m =>
          rcases ih (by omega) with ⟨a, b, hab, ha5, hb5⟩
          refine ⟨3 * a - 4 * b, 4 * a + 3 * b, ?_, by omega, by omega⟩
          rw [pow_succ, hab]; push_cast
          rw [show ((a : ℂ) + (b : ℂ) * Complex.I) * (3 + 4 * Complex.I) =
            3 * a + 4 * b * (Complex.I ^ 2) + (4 * a + 3 * b) * Complex.I by ring,
            Complex.I_sq]; ring
    intro k hk heq
    have hmul : ((3 : ℂ) + 4 * Complex.I) ^ k = (5 : ℂ) ^ k := by
      have : ζ = ((3 : ℂ) + 4 * Complex.I) / 5 := by simp [ζ]; ring
      rw [this, div_pow, div_eq_one_iff_eq (pow_ne_zero k (by norm_num))] at heq
      exact heq
    rcases hmod k hk with ⟨a, b, hab, _, hb5⟩
    rw [hab] at hmul
    have him : (b : ℝ) = 0 := by
      have := congrArg Complex.im hmul
      simpa [show ((5 : ℂ) ^ k).im =
        0 by exact_mod_cast (Complex.ofReal_im ((5 : ℝ) ^ k))] using this
    have hb0 : b = 0 := by exact_mod_cast him
    omega
  let V := diagPhaseUnitary (fun y => if y = x then ζ else 1)
    (fun y => by by_cases hy : y = x <;> [rw [if_pos hy]; rw [if_neg hy]] <;> [exact hζu; simp])
  have hev := congrArg (fun u : TensorSpace d t => u.ofLp p) (hw V)
  simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, tensorPowerMatrix, Matrix.of_apply, V, diagPhaseUnitary,
    Matrix.diagonal_apply] at hev
  rw [Finset.sum_eq_single p (fun q _ hqp => by
    have hdiff : (∃ r, p.1 r ≠ q.1 r) ∨ (∃ r, p.2 r ≠ q.2 r) := by
      by_contra h; apply hqp
      exact Prod.ext (funext fun r => of_not_not fun hr => h (Or.inl ⟨r, Ne.symm hr⟩))
        (funext fun r => of_not_not fun hr => h (Or.inr ⟨r, Ne.symm hr⟩))
    rcases hdiff with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr), zero_mul, zero_mul]
    · rw [Finset.prod_eq_zero (f :=
      fun r => star (if p.2 r = q.2 r then if p.2 r = x then ζ else 1 else 0))
        (Finset.mem_univ r) (by rw [if_neg hr, star_zero]),
        mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)] at hev
  simp only [↓reduceIte, (apply_ite star), star_one, Finset.prod_ite, Finset.prod_const_one,
    mul_one] at hev
  set c₁ := (Finset.univ.filter fun r => p.1 r = x).card
  set c₂ := (Finset.univ.filter fun r => p.2 r = x).card
  by_contra hw0
  have h1 : ζ ^ c₁ * star ζ ^ c₂ = 1 :=
    mul_right_cancel₀ hw0 (by simpa only [Finset.prod_const] using hev.trans (one_mul _).symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hm := congrArg (· * ζ ^ c₂) h1
    simp only [one_mul, mul_assoc, ← mul_pow,
      show star ζ * ζ = 1 by rw [mul_comm]; exact hζu, one_pow, mul_one] at hm
    have hd : c₂ = c₁ + (c₂ - c₁) := (Nat.add_sub_of_le hlt.le).symm
    rw [hd, pow_add] at hm
    have hpow1 : ζ ^ (c₂ - c₁) = 1 :=
      mul_left_cancel₀ (pow_ne_zero c₁ fun h0 => by
        rw [h0, zero_mul] at hζu; exact zero_ne_one hζu) (hm.symm.trans (mul_one _).symm)
    exact hζ_pow (c₂ - c₁) (by omega) hpow1
  · have hm := congrArg (· * ζ ^ c₂) h1
    simp only [one_mul, mul_assoc, ← mul_pow,
      show star ζ * ζ = 1 by rw [mul_comm]; exact hζu, one_pow, mul_one] at hm
    have hd : c₁ = c₂ + (c₁ - c₂) := (Nat.add_sub_of_le hgt.le).symm
    rw [hd, pow_add, mul_comm (ζ ^ c₂)] at hm
    have hpow1 : ζ ^ (c₁ - c₂) = 1 :=
      mul_right_cancel₀ (pow_ne_zero c₂ fun h0 => by
        rw [h0, zero_mul] at hζu; exact zero_ne_one hζu) (hm.trans (one_mul _).symm)
    exact hζ_pow (c₁ - c₂) (by omega) hpow1

/-- Multiset-balanced tuples `I, J : Fin t → Fin d` differ by a coordinate permutation `π ∈ S_t`. -/
private lemma exists_perm_of_fiber_card_eq {d t : ℕ} (I J : Fin t → Fin d)
    (hcard : ∀ x : Fin d, (Finset.univ.filter fun r => I r = x).card =
      (Finset.univ.filter fun r => J r = x).card) :
    ∃ π : Equiv.Perm (Fin t), J = I ∘ π := by
  have heq : ∀ x : Fin d,
      Nonempty ({r : Fin t // J r = x} ≃ {r : Fin t // I r = x}) := fun x =>
    ⟨Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, hcard x])⟩
  let eX := fun x => Classical.choice (heq x)
  let toF : Fin t → Fin t := fun r => (eX (J r) ⟨r, rfl⟩).1
  let invF : Fin t → Fin t := fun r => ((eX (I r)).symm ⟨r, rfl⟩).1
  have hli : Function.LeftInverse invF toF := fun r => by
    dsimp only [toF, invF]
    have key : ∀ (a : Fin t) (y : Fin d) (hy : I a = y),
        ((eX (I a)).symm ⟨a, rfl⟩).1 = ((eX y).symm ⟨a, hy⟩).1 := by
      rintro a _ rfl; rfl
    exact (key _ (J r) (eX (J r) ⟨r, rfl⟩).2).trans
      (congrArg Subtype.val ((eX (J r)).symm_apply_apply ⟨r, rfl⟩))
  have hri : Function.RightInverse invF toF := fun r => by
    dsimp only [toF, invF]
    have key : ∀ (a : Fin t) (y : Fin d) (hy : J a = y),
        (eX (J a) ⟨a, rfl⟩).1 = (eX y ⟨a, hy⟩).1 := by
      rintro a _ rfl; rfl
    exact (key _ (I r) ((eX (I r)).symm ⟨r, rfl⟩).2).trans
      (congrArg Subtype.val ((eX (I r)).apply_symm_apply ⟨r, rfl⟩))
  exact ⟨⟨toF, invF, hli, hri⟩, funext fun r => ((eX (J r) ⟨r, rfl⟩).2).symm⟩

/-- Action of a permutation unitary `permUnitary σ` on a `U(d)`-fixed vector permutes indices. -/
private lemma unitary_fixed_perm {d t : ℕ} {w : TensorSpace d t}
    (hw : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, tensorPowerOp t V.1 w = w)
    (σ : Equiv.Perm (Fin d)) (p : TensorIdx d t) :
    w.ofLp (σ ∘ p.1, σ ∘ p.2) = w.ofLp p := by
  have hev := congrArg (fun u : TensorSpace d t => u.ofLp (σ ∘ p.1, σ ∘ p.2))
    (hw (permUnitary σ))
  simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, tensorPowerMatrix, Matrix.of_apply, permUnitary,
    Function.comp_apply, (apply_ite star), star_one, star_zero] at hev
  rw [Finset.sum_eq_single p (fun q _ hqp => by
    have hdiff : (∃ r, p.1 r ≠ q.1 r) ∨ (∃ r, p.2 r ≠ q.2 r) := by
      by_contra h; apply hqp
      exact Prod.ext (funext fun r => of_not_not fun hr => h (Or.inl ⟨r, Ne.symm hr⟩))
        (funext fun r => of_not_not fun hr => h (Or.inr ⟨r, Ne.symm hr⟩))
    rcases hdiff with ⟨r, hr⟩ | ⟨r, hr⟩
    · rw [Finset.prod_eq_zero (Finset.mem_univ r) (if_neg (fun h => hr (σ.injective h))),
        zero_mul, zero_mul]
    · rw [Finset.prod_eq_zero (f := fun r => if σ (p.2 r) = σ (q.2 r) then (1 : ℂ) else 0)
        (Finset.mem_univ r) (if_neg (fun h => hr (σ.injective h))),
        mul_zero, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)] at hev
  simpa using hev.symm

/-- Two injective maps `I₀, I : Fin t → Fin d` differ by an ambient permutation `σ ∈ Perm (Fin
d)`. -/
private lemma exists_perm_comp_of_injective {d t : ℕ} {I₀ I : Fin t → Fin d}
    (hI₀ : Function.Injective I₀) (hI : Function.Injective I) :
    ∃ σ : Equiv.Perm (Fin d), I = σ ∘ I₀ := by
  let S₀ : Finset (Fin d) := Finset.univ.image I₀
  let S₁ : Finset (Fin d) := Finset.univ.image I
  have hc₀ : S₀.card = t := by rw [Finset.card_image_of_injective _ hI₀, Finset.card_fin]
  have hc₁ : S₁.card = t := by rw [Finset.card_image_of_injective _ hI, Finset.card_fin]
  have hcc : (S₀ᶜ : Finset (Fin d)).card = (S₁ᶜ : Finset (Fin d)).card := by
    rw [Finset.card_compl, Finset.card_compl, hc₀, hc₁]
  let eC : {x : Fin d // x ∉ S₀} ≃ {x : Fin d // x ∉ S₁} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, hc₀, hc₁])
  let eS : {x : Fin d // x ∈ S₀} ≃ {x : Fin d // x ∈ S₁} :=
    ((Equiv.ofBijective (fun r : Fin t => (⟨I₀ r, Finset.mem_image_of_mem I₀ (Finset.mem_univ r)⟩ :
        {x : Fin d // x ∈ S₀}))
      ⟨fun r₁ r₂ h => hI₀ (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact ⟨r, rfl⟩⟩).symm).trans
    (Equiv.ofBijective (fun r : Fin t => (⟨I r, Finset.mem_image_of_mem I (Finset.mem_univ r)⟩ :
        {x : Fin d // x ∈ S₁}))
      ⟨fun r₁ r₂ h => hI (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by
         rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact ⟨r, rfl⟩⟩)
  let σ : Equiv.Perm (Fin d) :=
    (Equiv.sumCompl (· ∈ S₀)).symm.trans ((Equiv.sumCongr eS eC).trans (Equiv.sumCompl (· ∈ S₁)))
  refine ⟨σ, funext fun r => ?_⟩
  have hmem : I₀ r ∈ S₀ := Finset.mem_image_of_mem I₀ (Finset.mem_univ r)
  simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  symm; change ((eS ⟨I₀ r, hmem⟩) : Fin d) = I r
  simp only [eS, Equiv.trans_apply]
  let f₀ : Fin t → {x : Fin d // x ∈ S₀} :=
    fun s => ⟨I₀ s, Finset.mem_image_of_mem I₀ (Finset.mem_univ s)⟩
  have hb₀ : Function.Bijective f₀ :=
    ⟨fun r₁ r₂ h => hI₀ (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩⟩
  have hkey := congrArg Subtype.val (Equiv.ofBijective_apply_symm_apply f₀ hb₀ ⟨I₀ r, hmem⟩)
  have hidx : (Equiv.ofBijective f₀ hb₀).symm ⟨I₀ r, hmem⟩ = r := hI₀ hkey
  let f₁ : Fin t → {x : Fin d // x ∈ S₁} :=
    fun s => ⟨I s, Finset.mem_image_of_mem I (Finset.mem_univ s)⟩
  have hb₁ : Function.Bijective f₁ :=
    ⟨fun r₁ r₂ h => hI (congrArg Subtype.val h),
     fun ⟨x, hx⟩ => by rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩; exact ⟨s, rfl⟩⟩
  change ((Equiv.ofBijective f₁ hb₁) ((Equiv.ofBijective f₀ hb₀).symm ⟨I₀ r, hmem⟩)).1 = I r
  rw [hidx]; rfl

/-- **Pythagorean Givens Polarization**: for `d ≥ t`, any `U(d)`-invariant vector vanishing on all
injective left-index tuples vanishes identically. -/
private lemma unitary_fixed_eq_zero_of_inj_zero {d t : ℕ} (hdt : t ≤ d) {w : TensorSpace d t}
    (hw : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, tensorPowerOp t V.1 w = w)
    (hinj : ∀ p : TensorIdx d t, Function.Injective p.1 → w.ofLp p = 0) :
    w = 0 := by
  have hstep : ∀ gap : ℕ, ∀ p : TensorIdx d t,
      t - (Finset.univ.image p.1).card ≤ gap → w.ofLp p = 0 := by
    intro gap
    induction gap with
    | zero =>
      intro p hgap
      have hcard : (Finset.univ.image p.1).card = t := by
        have hle : (Finset.univ.image p.1).card ≤ t :=
          Finset.card_image_le.trans (by simp)
        omega
      have hinj_p : Function.Injective p.1 := by
        have hsurj : Set.SurjOn p.1 (↑(Finset.univ : Finset (Fin t))) (↑(Finset.univ.image p.1)) :=
          fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
            exact ⟨r, Finset.mem_coe.mpr (Finset.mem_univ r), rfl⟩
        have hinjOn := (Finset.card_image_iff (s := (Finset.univ : Finset (Fin t))) (f := p.1)).mp
          (by simp [hcard])
        exact fun r₁ r₂ he =>
          hinjOn (Finset.mem_coe.mpr (Finset.mem_univ r₁)) (Finset.mem_coe.mpr (Finset.mem_univ r₂))
          he
      exact hinj p hinj_p
    | succ g ih =>
      intro p hgap
      by_cases hle : t - (Finset.univ.image p.1).card ≤ g
      · exact ih p hle
      by_cases hbal : ∀ x : Fin d,
          (Finset.univ.filter fun r => p.1 r = x).card =
          (Finset.univ.filter fun r => p.2 r = x).card
      · have hlt : (Finset.univ.image p.1).card < t := by omega
        -- By pigeonhole, some `r₀ ≠ r₁` share `p.1 r₀ = p.1 r₁ = a`, and some `b ∉ image p.1`.
        have hnot_inj : ¬ Function.Injective p.1 := fun hi => by
          rw [Finset.card_image_of_injective _ hi, Finset.card_fin] at hlt; omega
        have hex_rep : ∃ r₀ r₁ : Fin t, r₀ ≠ r₁ ∧ p.1 r₀ = p.1 r₁ := by
          by_contra h; apply hnot_inj; intro r₀ r₁ he
          by_contra hne; exact h ⟨r₀, r₁, hne, he⟩
        rcases hex_rep with ⟨r₀, r₁, hr01, hrep⟩
        set a := p.1 r₀
        have hex_b : ∃ b : Fin d, b ∉ Finset.univ.image p.1 := by
          by_contra h
          have hsub : (Finset.univ : Finset (Fin d)) ⊆ Finset.univ.image p.1 := fun b _ =>
            Classical.not_not.mp fun hb => h ⟨b, hb⟩
          have := Finset.card_le_card hsub
          rw [Finset.card_fin] at this; omega
        rcases hex_b with ⟨b, hb⟩
        have hba : ∀ r, p.1 r ≠ b := fun r hr =>
          hb (hr ▸ Finset.mem_image_of_mem p.1 (Finset.mem_univ r))
        have hba2 : ∀ r, p.2 r ≠ b := fun r hr => by
          have hc : (Finset.univ.filter fun s => p.2 s = b).card = 0 := by
            rw [← hbal b, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun s _ => hba s
          have : r ∈ Finset.univ.filter (fun s => p.2 s = b) := by simp [hr]
          rw [Finset.card_eq_zero.mp hc] at this; simp at this
        have hab : a ≠ b := hba r₀
        let I₁ : Fin t → Fin d := Function.update p.1 r₀ b
        have himg_eq : Finset.univ.image I₁ = insert b (Finset.univ.image p.1) := by
          ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, I₁,
            Function.update_apply]
          constructor
          · rintro ⟨r, rfl⟩
            by_cases hr : r = r₀
            · exact Or.inl (if_pos hr)
            · exact Or.inr ⟨r, by rw [if_neg hr]⟩
          · rintro (rfl | ⟨r, rfl⟩)
            · exact ⟨r₀, if_pos rfl⟩
            · by_cases hr : r = r₀
              · subst hr; exact ⟨r₁, by rw [if_neg hr01.symm]; exact hrep.symm⟩
              · exact ⟨r, if_neg hr⟩
        have hI₁_zero : w.ofLp (I₁, p.2) = 0 := ih (I₁, p.2) (by
          rw [himg_eq, Finset.card_insert_of_notMem hb]; omega)
        let G := pythGivensUnitary a b hab
        have hev := congrArg (fun u : TensorSpace d t => u.ofLp (I₁, p.2)) (hw G)
        rw [hI₁_zero] at hev
        simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, tensorPowerMatrix,
          Matrix.of_apply] at hev
        -- Only `p` and `p_swap = (swap a b ∘ p.1, swap a b ∘ p.2)` survive in the sum!
        let pS : TensorIdx d t := (Equiv.swap a b ∘ p.1, Equiv.swap a b ∘ p.2)
        have hp_ne : p ≠ pS := fun he => hab (by
          have := congrFun (congrArg Prod.fst he) r₀
          simpa [pS, a] using this)
        have hvanish : ∀ q : TensorIdx d t, q ≠ p → q ≠ pS →
            ((∏ r, G.1 (I₁ r) (q.1 r)) * (∏ r, star (G.1 (p.2 r) (q.2 r)))) * w.ofLp q = 0 := by
          intro q hqp hqS
          by_cases hwq : w.ofLp q = 0
          · rw [hwq, mul_zero]
          have hq_bal : ∀ x : Fin d,
              (Finset.univ.filter fun r => q.1 r = x).card =
              (Finset.univ.filter fun r => q.2 r = x).card := fun x => by
            by_contra hx; exact hwq (unitary_fixed_balanced hw q ⟨x, hx⟩)
          have hq_card : (Finset.univ.image q.1).card ≤ (Finset.univ.image p.1).card := by
            by_contra hgt; exact hwq (ih q (by omega))
          have hG0 : ∀ u v : Fin d, G.1 u v ≠ 0 →
              (u = a ∨ u = b → v = a ∨ v = b) ∧ (u ≠ a → u ≠ b → v = u) := by
            intro u v hne; simp only [G, pythGivensUnitary, Matrix.of_apply] at hne
            constructor
            · rintro (hua | hub)
              · rw [hua] at hne
                by_cases hva : v = a; · exact Or.inl hva
                by_cases hvb : v = b; · exact Or.inr hvb
                simp [hva, Ne.symm hva, hvb, hab] at hne
              · rw [hub] at hne
                by_cases hva : v = a; · exact Or.inl hva
                by_cases hvb : v = b; · exact Or.inr hvb
                simp [hva, Ne.symm hvb, hvb, hab.symm] at hne
            · intro hua hub
              by_contra hvu; simp [hua, hub, Ne.symm hvu] at hne
          by_cases hprod0 : (∏ r, G.1 (I₁ r) (q.1 r)) * (∏ r, star (G.1 (p.2 r) (q.2 r))) = 0
          · rw [hprod0, zero_mul]
          rcases mul_ne_zero_iff.mp hprod0 with ⟨hp1, hp2⟩
          have h1r : ∀ r, G.1 (I₁ r) (q.1 r) ≠ 0 :=
            fun r hr => hp1 (Finset.prod_eq_zero (Finset.mem_univ r) hr)
          have h2r : ∀ r, G.1 (p.2 r) (q.2 r) ≠ 0 :=
            fun r hr => hp2 (Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr]))
          have hq1_fix : ∀ r, p.1 r ≠ a → q.1 r = p.1 r := fun r hra => by
            have hIr : I₁ r = p.1 r := Function.update_of_ne (fun h : r = r₀ => hra (h ▸ rfl)) b p.1
            have := (hG0 (I₁ r) (q.1 r) (h1r r)).2 (by rwa [hIr]) (by rw [hIr]; exact hba r)
            rwa [hIr] at this
          have hq1_ab : ∀ r, p.1 r = a → q.1 r = a ∨ q.1 r = b := fun r hra => by
            refine (hG0 (I₁ r) (q.1 r) (h1r r)).1 ?_
            by_cases hr : r = r₀
            · exact Or.inr (by simp [I₁, hr])
            · exact Or.inl (by simp [I₁, hr, hra])
          have hq2_fix : ∀ r, p.2 r ≠ a → q.2 r = p.2 r := fun r hra =>
            (hG0 (p.2 r) (q.2 r) (h2r r)).2 hra (hba2 r)
          have hq2_ab : ∀ r, p.2 r = a → q.2 r = a ∨ q.2 r = b := fun r hra =>
            (hG0 (p.2 r) (q.2 r) (h2r r)).1 (Or.inl hra)
          -- Cannot hit BOTH `a` and `b` in `q.1`, else `|image q.1| = |image p.1| + 1`!
          have hnot_both : ¬ ((∃ r, q.1 r = a) ∧ (∃ r, q.1 r = b)) := by
            rintro ⟨⟨ra, hra⟩, ⟨rb, hrb⟩⟩
            have hsub : insert b (Finset.univ.image p.1) ⊆ Finset.univ.image q.1 := by
              intro y hy
              simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hy ⊢
              rcases hy with rfl | ⟨r, rfl⟩
              · exact ⟨rb, hrb⟩
              · by_cases hpa : p.1 r = a
                · exact ⟨ra, hra.trans hpa.symm⟩
                · exact ⟨r, hq1_fix r hpa⟩
            have := (Finset.card_le_card hsub).trans hq_card
            rw [Finset.card_insert_of_notMem hb] at this; omega
          by_cases hhas_b : ∃ r, q.1 r = b
          · have hno_a : ∀ r, q.1 r ≠ a := fun r hr => hnot_both ⟨⟨r, hr⟩, hhas_b⟩
            have hno_a2 : ∀ r, q.2 r ≠ a := fun r hr => by
              have hc : (Finset.univ.filter fun s => q.2 s = a).card = 0 := by
                rw [← hq_bal a, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                exact fun s _ => hno_a s
              have : r ∈ Finset.univ.filter (fun s => q.2 s = a) := by simp [hr]
              rw [Finset.card_eq_zero.mp hc] at this; simp at this
            refine absurd (Prod.ext (funext fun r => ?_) (funext fun r => ?_)) hqS
            · by_cases hpa : p.1 r = a
              · simp [pS, hpa, (hq1_ab r hpa).resolve_left (hno_a r)]
              · simp [pS, hq1_fix r hpa, Equiv.swap_apply_of_ne_of_ne hpa (hba r)]
            · by_cases hpa : p.2 r = a
              · simp [pS, hpa, (hq2_ab r hpa).resolve_left (hno_a2 r)]
              · simp [pS, hq2_fix r hpa, Equiv.swap_apply_of_ne_of_ne hpa (hba2 r)]
          · have hno_b : ∀ r, q.1 r ≠ b := fun r hr => hhas_b ⟨r, hr⟩
            have hno_b2 : ∀ r, q.2 r ≠ b := fun r hr => by
              have hc : (Finset.univ.filter fun s => q.2 s = b).card = 0 := by
                rw [← hq_bal b, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                exact fun s _ => hno_b s
              have : r ∈ Finset.univ.filter (fun s => q.2 s = b) := by simp [hr]
              rw [Finset.card_eq_zero.mp hc] at this; simp at this
            refine absurd (Prod.ext (funext fun r => ?_) (funext fun r => ?_)) hqp
            · by_cases hpa : p.1 r = a
              · exact ((hq1_ab r hpa).resolve_right (hno_b r)).trans hpa.symm
              · exact hq1_fix r hpa
            · by_cases hpa : p.2 r = a
              · exact ((hq2_ab r hpa).resolve_right (hno_b2 r)).trans hpa.symm
              · exact hq2_fix r hpa
        rw [← Finset.sum_subset (show ({p, pS} : Finset (TensorIdx d t)) ⊆ Finset.univ from
            Finset.subset_univ _) (fun q _ hq => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
              exact hvanish q hq.1 hq.2),
          Finset.sum_pair hp_ne, show w.ofLp pS = w.ofLp p from
            unitary_fixed_perm hw (Equiv.swap a b) p, ← add_mul] at hev
        set S₁ := Finset.univ.filter (fun r : Fin t => p.1 r = a)
        set S₂ := Finset.univ.filter (fun r : Fin t => p.2 r = a)
        set m := S₁.card
        have hm2 : 2 ≤ m := by
          have : ({r₀, r₁} : Finset (Fin t)) ⊆ S₁ := by
            intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl <;> simp [S₁, a, hrep.symm]
          have := Finset.card_le_card this; rw [Finset.card_pair hr01] at this; omega
        have hm_eq : S₂.card = m := (hbal a).symm
        have hr₀_mem : r₀ ∈ S₁ := by simp [S₁, a]
        have hc1 : (∏ r, G.1 (I₁ r) (p.1 r)) * (∏ r, star (G.1 (p.2 r) (p.2 r))) =
            (3 / 5 : ℂ) * (4 / 5 : ℂ) ^ (2 * m - 1) := by
          have hL : (∏ r, G.1 (I₁ r) (p.1 r)) = (3 / 5 : ℂ) * (4 / 5 : ℂ) ^ (m - 1) := by
            rw [← Finset.prod_subset (Finset.subset_univ S₁) (fun r _ hr => by
              have hra : p.1 r ≠ a := by simpa [S₁] using hr
              have hrr : r ≠ r₀ := fun h => hra (h ▸ rfl)
              simp [I₁, hrr, G, pythGivensUnitary, hra, hba r]),
              ← Finset.mul_prod_erase S₁ _ hr₀_mem]
            have h0 : G.1 (I₁ r₀) (p.1 r₀) = (3 / 5 : ℂ) := by
              simp [I₁, G, pythGivensUnitary, a, hab, hab.symm]
            have hrest : (∏ r ∈ S₁.erase r₀, G.1 (I₁ r) (p.1 r)) = (4 / 5 : ℂ) ^ (m - 1) := by
              rw [Finset.prod_congr rfl (fun r hr => show G.1 (I₁ r) (p.1 r) = (4 / 5 : ℂ) by
                rcases Finset.mem_erase.mp hr with ⟨hrr, hrS⟩
                have hra : p.1 r = a := (Finset.mem_filter.mp hrS).2
                simp [I₁, hrr, hra, G, pythGivensUnitary]),
                Finset.prod_const, Finset.card_erase_of_mem hr₀_mem]
            rw [h0, hrest]
          have hR : (∏ r, star (G.1 (p.2 r) (p.2 r))) = (4 / 5 : ℂ) ^ m := by
            rw [← Finset.prod_subset (Finset.subset_univ S₂) (fun r _ hr => by
              have hra : p.2 r ≠ a := by simpa [S₂] using hr
              simp [G, pythGivensUnitary, hra, hba2 r]),
              Finset.prod_congr rfl (fun r hr => show star (G.1 (p.2 r) (p.2 r)) = (4 / 5 : ℂ) by
                have hra : p.2 r = a := (Finset.mem_filter.mp hr).2
                simp [hra, G, pythGivensUnitary]),
              Finset.prod_const, hm_eq]
          rw [hL, hR, mul_assoc, ← pow_add, show m - 1 + m = 2 * m - 1 by omega]
        have hc2 : (∏ r, G.1 (I₁ r) (pS.1 r)) * (∏ r, star (G.1 (p.2 r) (pS.2 r))) =
            (4 / 5 : ℂ) * (-3 / 5 : ℂ) ^ (2 * m - 1) := by
          have hL : (∏ r, G.1 (I₁ r) (pS.1 r)) = (4 / 5 : ℂ) * (-3 / 5 : ℂ) ^ (m - 1) := by
            rw [← Finset.prod_subset (Finset.subset_univ S₁) (fun r _ hr => by
              have hra : p.1 r ≠ a := by simpa [S₁] using hr
              have hrr : r ≠ r₀ := fun h => hra (h ▸ rfl)
              simp [I₁, pS, hrr, G, pythGivensUnitary, hra, hba r,
                Equiv.swap_apply_of_ne_of_ne hra (hba r)]),
              ← Finset.mul_prod_erase S₁ _ hr₀_mem]
            have h0 : G.1 (I₁ r₀) (pS.1 r₀) = (4 / 5 : ℂ) := by
              simp [I₁, pS, G, pythGivensUnitary, a, hab.symm]
            have hrest : (∏ r ∈ S₁.erase r₀, G.1 (I₁ r) (pS.1 r)) = (-3 / 5 : ℂ) ^ (m - 1) := by
              rw [Finset.prod_congr rfl (fun r hr => show G.1 (I₁ r) (pS.1 r) = (-3 / 5 : ℂ) by
                rcases Finset.mem_erase.mp hr with ⟨hrr, hrS⟩
                have hra : p.1 r = a := (Finset.mem_filter.mp hrS).2
                simp [I₁, pS, hrr, hra, G, pythGivensUnitary, a, hab.symm, neg_div]),
                Finset.prod_const, Finset.card_erase_of_mem hr₀_mem]
            rw [h0, hrest]
          have hR : (∏ r, star (G.1 (p.2 r) (pS.2 r))) = (-3 / 5 : ℂ) ^ m := by
            rw [← Finset.prod_subset (Finset.subset_univ S₂) (fun r _ hr => by
              have hra : p.2 r ≠ a := by simpa [S₂] using hr
              simp [pS, G, pythGivensUnitary, hra, hba2 r,
                Equiv.swap_apply_of_ne_of_ne hra (hba2 r)]),
              Finset.prod_congr rfl (fun r hr => show star (G.1 (p.2 r) (pS.2 r)) = (-3 / 5 : ℂ) by
                have hra : p.2 r = a := (Finset.mem_filter.mp hr).2
                simp [pS, hra, G, pythGivensUnitary, a, hab.symm, neg_div]),
              Finset.prod_const, hm_eq]
          rw [hL, hR, mul_assoc, ← pow_add, show m - 1 + m = 2 * m - 1 by omega]
        rw [hc1, hc2] at hev
        have hcoef_ne : (3 / 5 : ℂ) * (4 / 5 : ℂ) ^ (2 * m - 1) +
            (4 / 5 : ℂ) * (-3 / 5 : ℂ) ^ (2 * m - 1) ≠ 0 := by
          have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
          have hreal : (3 / 5 : ℝ) * (4 / 5 : ℝ) ^ (2 * m - 1) -
              (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ (2 * m - 1) > 0 := by
            have hk : 2 * m - 1 = (2 * m - 2) + 1 := by omega
            have hpow : (3 / 5 : ℝ) ^ (2 * m - 2) < (4 / 5 : ℝ) ^ (2 * m - 2) :=
              pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
            rw [hk, pow_succ, pow_succ]; nlinarith
          intro h0
          have hneg : (-3 / 5 : ℂ) ^ (2 * m - 1) = -((3 / 5 : ℂ) ^ (2 * m - 1)) := by
            rw [show (-3 / 5 : ℂ) = -((3 / 5 : ℂ)) by ring, hodd.neg_pow]
          rw [hneg, mul_neg, ← sub_eq_add_neg] at h0
          have hr0 : (3 / 5 : ℝ) * (4 / 5 : ℝ) ^ (2 * m - 1) -
              (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ (2 * m - 1) = 0 := by
            have hcast : ((3 / 5 : ℂ) * (4 / 5 : ℂ) ^ (2 * m - 1) -
                (4 / 5 : ℂ) * (3 / 5 : ℂ) ^ (2 * m - 1)) =
              (((3 / 5 : ℝ) * (4 / 5 : ℝ) ^ (2 * m - 1) -
                (4 / 5 : ℝ) * (3 / 5 : ℝ) ^ (2 * m - 1) : ℝ) : ℂ) := by push_cast; rfl
            exact Complex.ofReal_eq_zero.mp (hcast ▸ h0)
          linarith
        exact (mul_eq_zero.mp hev).resolve_left hcoef_ne
      · simp only [not_forall] at hbal
        exact unitary_fixed_balanced hw p hbal
  ext p
  exact hstep t p (by omega)

/-- **Schur-Weyl Characterization of the Haar Moment Projector**: for all `d ≥ t`, the range of
`P_t = haarMomentOp d t` is precisely the span of the walled permutation vectors `W_π` (`π ∈ S_t`),
which are linearly independent over `ℂ`, giving exact rank `Module.finrank ℂ (range P_t) = t!` and
exact Hilbert-Schmidt square `hsNormSq P_t = t!`. -/
theorem schur_weyl_haar_fixed_space {d t : ℕ} (hdt : t ≤ d) :
    let P := haarMomentOp d t
    LinearMap.range P.toLinearMap =
      Submodule.span ℂ (Set.range (walledPermVec d t)) ∧
    LinearIndependent ℂ (walledPermVec d t) ∧
    Module.finrank ℂ (LinearMap.range P.toLinearMap) = Nat.factorial t ∧
    hsNormSq P = (Nat.factorial t : ℝ) := by
  intro P
  rcases haarMomentOp_isOrthogonalProjection d t with ⟨hstar, hidem, _, hfix, _⟩
  let I₀ : Fin t → Fin d := fun r => ⟨r.1, by omega⟩
  have hI₀ : Function.Injective I₀ := Fin.castLE_injective hdt
  have hW_eval : ∀ π₁ π₂ : Equiv.Perm (Fin t),
      (walledPermVec d t π₁).ofLp (I₀, I₀ ∘ π₂) = if π₁ = π₂ then 1 else 0 := fun π₁ π₂ => by
    simp only [walledPermVec]
    by_cases h : π₁ = π₂
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro heq; apply h; ext r
      exact congrArg Fin.val (hI₀ (congrFun heq r)).symm
  have hli : LinearIndependent ℂ (walledPermVec d t) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc π
    have hev := congrArg (fun u : TensorSpace d t => u.ofLp (I₀, I₀ ∘ π)) hc
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hW_eval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      WithLp.ofLp_zero, Pi.zero_apply] at hev
    exact hev
  have hrange : LinearMap.range P.toLinearMap =
      Submodule.span ℂ (Set.range (walledPermVec d t)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hPv : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, tensorPowerOp t V.1 (P v) = P v :=
        (hfix (P v)).mp (by rw [← clm_mul_apply, hidem])
      let w : TensorSpace d t :=
        P v - ∑ π : Equiv.Perm (Fin t), (P v).ofLp (I₀, I₀ ∘ π) • walledPermVec d t π
      have hw_fix : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, tensorPowerOp t V.1 w = w := fun V => by
        simp only [w, map_sub, map_sum, map_smul, hPv V, tensorPowerOp_walledPermVec]
      have hw_I₀ : ∀ J : Fin t → Fin d, w.ofLp (I₀, J) = 0 := fun J => by
        by_cases hbal : ∀ x : Fin d,
            (Finset.univ.filter fun r => I₀ r = x).card =
            (Finset.univ.filter fun r => J r = x).card
        · rcases exists_perm_of_fiber_card_eq I₀ J hbal with ⟨π, rfl⟩
          simp [w, hW_eval]
        · simp only [not_forall] at hbal; exact unitary_fixed_balanced hw_fix (I₀, J) hbal
      have hw0 : w = 0 := unitary_fixed_eq_zero_of_inj_zero hdt hw_fix fun p hp => by
        rcases exists_perm_comp_of_injective hI₀ hp with ⟨σ, hσ⟩
        have heq : p = (σ ∘ I₀, σ ∘ (σ.symm ∘ p.2)) :=
          Prod.ext hσ (funext fun r => by simp)
        rw [heq, unitary_fixed_perm hw_fix σ (I₀, σ.symm ∘ p.2), hw_I₀]
      have hPv_eq : P v = ∑ π : Equiv.Perm (Fin t),
          (P v).ofLp (I₀, I₀ ∘ π) • walledPermVec d t π := sub_eq_zero.mp hw0
      change P v ∈ _; rw [hPv_eq]
      exact Submodule.sum_mem _ fun π _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨π, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨π, rfl⟩
      exact ⟨walledPermVec d t π, (hfix _).mpr fun V => tensorPowerOp_walledPermVec V π⟩
  have hfinrank : Module.finrank ℂ (LinearMap.range P.toLinearMap) = Nat.factorial t := by
    rw [hrange, finrank_span_eq_card hli, Fintype.card_perm, Fintype.card_fin]
  -- Exact HS norm of an orthogonal projection equals `Module.finrank ℂ (range P)`!
  have hhs : hsNormSq P = (Nat.factorial t : ℝ) := by
    let R := LinearMap.range P.toLinearMap
    have hP_proj : ∀ q : TensorIdx d t,
        ‖P (EuclideanSpace.single q 1)‖ ^ 2 =
        ((inner ℂ (EuclideanSpace.single q (1 : ℂ)) (P (EuclideanSpace.single q 1)))).re :=
          fun q => by
      have : (inner ℂ (P (EuclideanSpace.single q 1)) (P (EuclideanSpace.single q 1))) =
          (inner ℂ (EuclideanSpace.single q (1 : ℂ)) (P (EuclideanSpace.single q 1))) := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          hstar, ← clm_mul_apply, hidem]
      have hr := congrArg Complex.re this
      simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, sq, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hr
      simpa only [sq] using hr
    let bR := stdOrthonormalBasis ℂ R
    have hexp : ∀ q : TensorIdx d t,
        ((inner ℂ (EuclideanSpace.single q (1 : ℂ)) (P (EuclideanSpace.single q 1)))).re =
        ∑ i : Fin (Module.finrank ℂ R),
          ‖(inner ℂ ((bR i : TensorSpace d t)) (EuclideanSpace.single q (1 : ℂ)))‖ ^ 2 :=
          fun q => by
      let uR : R := ⟨P (EuclideanSpace.single q 1), ⟨EuclideanSpace.single q 1, rfl⟩⟩
      have hrepr : P (EuclideanSpace.single q 1) =
          ∑ i, (inner ℂ (bR i) uR) • (bR i : TensorSpace d t) := by
        have h0 := congrArg Subtype.val (bR.sum_repr' uR).symm
        simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower] using h0
      have hcoef : ∀ i, (inner ℂ (bR i) uR) =
          (inner ℂ ((bR i : TensorSpace d t)) (EuclideanSpace.single q (1 : ℂ))) := fun i => by
        rcases (bR i).2 with ⟨y, hy⟩
        change (inner ℂ ((bR i : TensorSpace d t)) (P (EuclideanSpace.single q 1))) = _
        have hPy : P (bR i : TensorSpace d t) = (bR i : TensorSpace d t) := by
          rw [← hy]; exact congrArg (fun T : _ →L[ℂ] _ => T y) hidem
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hstar, hPy]
      have hsub : (inner ℂ (EuclideanSpace.single q (1 : ℂ)) (P (EuclideanSpace.single q 1))) =
          ∑ i : Fin (Module.finrank ℂ R),
            (inner ℂ (bR i : TensorSpace d t) (EuclideanSpace.single q 1)) *
              (inner ℂ (EuclideanSpace.single q (1 : ℂ)) (bR i : TensorSpace d t)) := by
        rw [hrepr]; simp only [hcoef, inner_sum, inner_smul_right]
      rw [hsub, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrc : ∀ r : ℝ, ((r : ℂ) ^ 2).re = r ^ 2 := fun r => by simp [sq]
      rw [← inner_conj_symm (EuclideanSpace.single q (1 : ℂ)), RCLike.mul_conj]
      exact hrc _
    simp only [hsNormSq, hP_proj, hexp]
    rw [Finset.sum_comm]
    have hunit : ∀ i : Fin (Module.finrank ℂ R),
        (∑ q : TensorIdx d t,
          ‖(inner ℂ ((bR i : TensorSpace d t)) (EuclideanSpace.single q (1 : ℂ)))‖ ^ 2) = 1 :=
            fun i => by
      have h1 : ‖(bR i : TensorSpace d t)‖ ^ 2 = 1 := by
        rw [Submodule.norm_coe, bR.norm_eq_one, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [EuclideanSpace.inner_single_right]
    simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, show Module.finrank ℂ R = t.factorial from hfinrank]
  exact ⟨hrange, hli, hfinrank, hhs⟩

/-- **Welch-Roy-Scott Frame Potential, Sharp Level-`1` Pairwise-Trace Force Theorem, and Universal
Sample-Size Lower Bounds**: for all `d ≥ t ≥ 1` and `K ≥ 1`:
1. `hsNormSq (M_t - P_t) = Φ_t(U) - t!`, so `Φ_t(U) ≥ t!` with equality iff `M_t = P_t`, and
   `‖M_t - P_t‖_op ≤ √(Φ_t(U) - t!)`.
2. (**Sharp Positive Force Theorem**, critical exponent `α_*(t) = 1` and critical amplitude
   `γ_*(t) = (t!)^{1/(2t)}`): if `|B₁| ≤ C · K` and `|w_1(i, j)| ≤ γ / d` for all `(i, j) ∉ B₁`
   with `γ ≥ 0` and `γ^{2 t} ≤ t! + δ` (`δ ≥ 0`), then
   `‖M_t - P_t‖_op ≤ √(C · d^{2 t} / K + δ)` (vanishing whenever `K / d^{2 t} → ∞` and `δ → 0`).
3. (**Universal Cardinality Lower Bounds**): every `K`-tuple in `U(d)` satisfies
   `‖M_t - P_t‖_op ≥ √(max(0, 1 / K - t! / d^{2 t}))` and
   `‖M_t - P_t‖_op ≥ 1 / K - t! / d^t`, and every exact `t`-design satisfies `d^{2 t} / t! ≤ K`. -/
theorem frame_potential_and_sharp_pairwise_threshold {d t K : ℕ}
    (ht : 1 ≤ t) (hdt : t ≤ d) (hK : 1 ≤ K)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) :
    let M := momentOp t U
    let P := haarMomentOp d t
    hsNormSq (M - P) = framePotential t U - (Nat.factorial t : ℝ) ∧
    (Nat.factorial t : ℝ) ≤ framePotential t U ∧
    (framePotential t U = (Nat.factorial t : ℝ) ↔ IsExactUnitaryDesign t U) ∧
    ‖M - P‖ ≤ Real.sqrt (framePotential t U - (Nat.factorial t : ℝ)) ∧
    (∀ (B₁ : Finset (Fin K × Fin K)) (C γ δ : ℝ),
      0 ≤ C → 0 ≤ γ → 0 ≤ δ →
      (B₁.card : ℝ) ≤ C * (K : ℝ) →
      (∀ p : Fin K × Fin K, p ∉ B₁ →
        ‖wordTrace 1 U (fun _ => p.1) (fun _ => p.2)‖ ≤ γ / (d : ℝ)) →
      γ ^ (2 * t) ≤ (Nat.factorial t : ℝ) + δ →
      ‖M - P‖ ≤ Real.sqrt (C * (d : ℝ) ^ (2 * t) / (K : ℝ) + δ)) ∧
    Real.sqrt (max 0 (1 / (K : ℝ) - (Nat.factorial t : ℝ) / (d : ℝ) ^ (2 * t))) ≤ ‖M - P‖ ∧
    1 / (K : ℝ) - (Nat.factorial t : ℝ) / (d : ℝ) ^ t ≤ ‖M - P‖ ∧
    (IsExactUnitaryDesign t U → (d : ℝ) ^ (2 * t) / (Nat.factorial t : ℝ) ≤ (K : ℝ)) := by
  intro M P
  rcases haarMomentOp_isOrthogonalProjection d t with ⟨hPstar, hPidem, _, _, hMP0⟩
  rcases hMP0 hK U with ⟨hMP, hPM, _, _⟩
  have hhsP : hsNormSq P = (Nat.factorial t : ℝ) := (schur_weyl_haar_fixed_space hdt).2.2.2
  have hd_pos : 0 < d := by omega
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  -- Step 1: `hsNormSq M = framePotential t U`.
  have hM_hs : hsNormSq M = framePotential t U := by
    have hMstarM : ∀ q : TensorIdx d t,
        ‖M (EuclideanSpace.single q 1)‖ ^ 2 =
        (((K : ℝ) ^ 2)⁻¹) * ∑ i : Fin K, ∑ j : Fin K,
          ((tensorPowerMatrix t (star (U i).1 * (U j).1)) q q).re := fun q => by
      have h1 : (inner ℂ (M (EuclideanSpace.single q 1)) (M (EuclideanSpace.single q 1))) =
          (((K : ℂ)⁻¹ * (K : ℂ)⁻¹)) * ∑ i : Fin K, ∑ j : Fin K,
            (tensorPowerMatrix t (star (U i).1 * (U j).1)) q q := by
        simp only [M, momentOp, smul_apply, FunLike.coe_sum,
          Finset.sum_apply, inner_smul_left, inner_smul_right, inner_sum, sum_inner, map_inv₀,
          Complex.conj_natCast, Finset.mul_sum]
        simp_rw [← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← tensorPowerOp_star, ← clm_mul_apply, ← tensorPowerOp_mul]
        simp [tensorPowerOp, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.ofLp_single,
          Matrix.mulVec_single]
      have hre := congrArg Complex.re h1
      rw [inner_self_eq_norm_sq_to_K] at hre
      have hKinv : ((K : ℂ)⁻¹ * (K : ℂ)⁻¹) = ((((K : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hKinv, Complex.re_ofReal_mul, Complex.re_sum] at hre
      simpa [Complex.re_sum, pow_two] using hre
    simp only [hsNormSq, hMstarM, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ i : Fin K, ∑ q : TensorIdx d t, ∑ j : Fin K,
        ((tensorPowerMatrix t (star (U i).1 * (U j).1)) q q).re) =
        ∑ i : Fin K, ∑ j : Fin K, ‖(star (U i).1 * (U j).1).trace‖ ^ (2 * t) :=
      Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.re_sum]
        have htr := tensorPowerMatrix_trace t (star (U i).1 * (U j).1)
        have hr := congrArg Complex.re htr
        rw [Complex.ofReal_re] at hr; exact hr
    rw [hswap]; rfl
  -- Step 2: Pythagorean HS identity `hsNormSq M = hsNormSq (M - P) + hsNormSq P`.
  have hpyth_hs : hsNormSq (M - P) = framePotential t U - (Nat.factorial t : ℝ) := by
    have hq : ∀ q : TensorIdx d t,
        ‖M (EuclideanSpace.single q 1)‖ ^ 2 =
        ‖(M - P) (EuclideanSpace.single q 1)‖ ^ 2 + ‖P (EuclideanSpace.single q 1)‖ ^ 2 :=
      fun q => by
        set eq := EuclideanSpace.single q (1 : ℂ)
        have horth : (inner ℂ ((M - P) eq) (P eq)) = 0 := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hPstar, ← clm_mul_apply, mul_sub, hPM, hPidem, sub_self,
            zero_apply, inner_zero_left]
        have hsum : (M - P) eq + P eq = M eq := sub_add_cancel _ _
        have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((M - P) eq) (P eq) horth
        rw [hsum] at this; linarith
    have : hsNormSq M = hsNormSq (M - P) + hsNormSq P := by
      simp only [hsNormSq, hq, Finset.sum_add_distrib]
    linarith [hM_hs, hhsP]
  have hhs_nn : 0 ≤ hsNormSq (M - P) :=
    Finset.sum_nonneg fun q _ => sq_nonneg _
  have hwelch : (Nat.factorial t : ℝ) ≤ framePotential t U := by linarith
  -- Operator norm dominated by Hilbert-Schmidt norm: `‖T‖^2 ≤ hsNormSq T`.
  have hop_le_hs : ∀ T : TensorSpace d t →L[ℂ] TensorSpace d t,
      ‖T‖ ≤ Real.sqrt (hsNormSq T) := fun T => by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    have hv : v = ∑ q : TensorIdx d t, v.ofLp q • EuclideanSpace.single q (1 : ℂ) := by
      ext p; simp [Pi.single_apply]
    have hTv : T v = ∑ q : TensorIdx d t, v.ofLp q • T (EuclideanSpace.single q 1) := by
      conv_lhs => rw [hv]; rw [map_sum]; exact Finset.sum_congr rfl fun q _ => map_smul T _ _
    have hcs : (∑ q : TensorIdx d t, ‖v.ofLp q‖ * ‖T (EuclideanSpace.single q 1)‖) ^ 2 ≤
        (∑ q : TensorIdx d t, ‖v.ofLp q‖ ^ 2) * hsNormSq T :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q => ‖v.ofLp q‖)
        (fun q => ‖T (EuclideanSpace.single q 1)‖)
    have hnorm_le : ‖T v‖ ≤ ∑ q : TensorIdx d t, ‖v.ofLp q‖ * ‖T (EuclideanSpace.single q 1)‖ := by
      rw [hTv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_smul]
    have hsq : ‖T v‖ ^ 2 ≤ hsNormSq T * ‖v‖ ^ 2 := by
      have h1 : ‖T v‖ ^ 2 ≤ (∑ q, ‖v.ofLp q‖ * ‖T (EuclideanSpace.single q 1)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      rw [← EuclideanSpace.norm_sq_eq] at hcs
      linarith
    have hnn : 0 ≤ Real.sqrt (hsNormSq T) * ‖v‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)
    nlinarith [Real.sq_sqrt (show 0 ≤ hsNormSq T from Finset.sum_nonneg fun _ _ => sq_nonneg _),
      mul_pow (Real.sqrt (hsNormSq T)) ‖v‖ 2, norm_nonneg (T v)]
  have heq_iff : framePotential t U = (Nat.factorial t : ℝ) ↔ IsExactUnitaryDesign t U := by
    constructor
    · intro heq
      have h0 : ‖M - P‖ ≤ 0 := by
        have := hop_le_hs (M - P)
        rw [hpyth_hs, heq, sub_self, Real.sqrt_zero] at this; exact this
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    · intro heq
      have : M - P = 0 := sub_eq_zero.mpr heq
      have h0 : hsNormSq (M - P) = 0 := by simp [hsNormSq, this]
      linarith
  have hop_fp : ‖M - P‖ ≤ Real.sqrt (framePotential t U - (Nat.factorial t : ℝ)) := by
    rw [← hpyth_hs]; exact hop_le_hs (M - P)
  -- Universal single-pair trace bound `‖(star A * B).trace‖ ≤ d` for `A, B ∈ U(d)`.
  have htr_le_d : ∀ i j : Fin K, ‖(star (U i).1 * (U j).1).trace‖ ≤ (d : ℝ) := fun i j => by
    have hprod_u : star (U i).1 * (U j).1 ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      Submonoid.mul_mem _ (Unitary.star_mem (U i).2) (U j).2
    calc ‖(star (U i).1 * (U j).1).trace‖
        ≤ ∑ x : Fin d, ‖(star (U i).1 * (U j).1) x x‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => entry_norm_bound_of_unitary hprod_u x x
      _ = (d : ℝ) := by simp
  -- Step 3: Sharp positive force theorem at level `1`.
  have hforce : ∀ (B₁ : Finset (Fin K × Fin K)) (C γ δ : ℝ),
      0 ≤ C → 0 ≤ γ → 0 ≤ δ →
      (B₁.card : ℝ) ≤ C * (K : ℝ) →
      (∀ p : Fin K × Fin K, p ∉ B₁ →
        ‖wordTrace 1 U (fun _ => p.1) (fun _ => p.2)‖ ≤ γ / (d : ℝ)) →
      γ ^ (2 * t) ≤ (Nat.factorial t : ℝ) + δ →
      ‖M - P‖ ≤ Real.sqrt (C * (d : ℝ) ^ (2 * t) / (K : ℝ) + δ) := by
    intro B₁ C γ δ hC hγ hδ hBcard hoff hγt
    refine hop_fp.trans (Real.sqrt_le_sqrt ?_)
    have hsum_split : (∑ i : Fin K, ∑ j : Fin K,
        ‖(star (U i).1 * (U j).1).trace‖ ^ (2 * t)) ≤
        (B₁.card : ℝ) * (d : ℝ) ^ (2 * t) + ((K : ℝ) ^ 2) * γ ^ (2 * t) := by
      rw [← Fintype.sum_prod_type']
      calc (∑ p : Fin K × Fin K, ‖(star (U p.1).1 * (U p.2).1).trace‖ ^ (2 * t))
          ≤ ∑ p : Fin K × Fin K,
              ((if p ∈ B₁ then (d : ℝ) ^ (2 * t) else 0) + γ ^ (2 * t)) :=
            Finset.sum_le_sum fun p _ => by
              by_cases hp : p ∈ B₁
              · rw [if_pos hp]
                linarith [pow_le_pow_left₀ (norm_nonneg _) (htr_le_d p.1 p.2) (2 * t),
                  pow_nonneg hγ (2 * t)]
              · rw [if_neg hp, zero_add]
                have hw := hoff p hp
                simp only [wordTrace, normalizedTrace, List.ofFn_succ, List.ofFn_zero,
                  List.prod_cons, List.prod_nil, mul_one, norm_mul, norm_inv,
                    Complex.norm_natCast] at hw
                have htr_γ : ‖(star (U p.1).1 * (U p.2).1).trace‖ ≤ γ := by
                  have := mul_le_mul_of_nonneg_left hw hdR.le
                  rwa [← mul_assoc, mul_inv_cancel₀ hdR.ne', one_mul,
                    mul_div_cancel₀ _ hdR.ne'] at this
                exact pow_le_pow_left₀ (norm_nonneg _) htr_γ (2 * t)
        _ = (B₁.card : ℝ) * (d : ℝ) ^ (2 * t) + ((K : ℝ) ^ 2) * γ ^ (2 * t) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul, sq]
    have hfp_le : framePotential t U ≤
        C * (d : ℝ) ^ (2 * t) / (K : ℝ) + ((Nat.factorial t : ℝ) + δ) := by
      dsimp only [framePotential]
      have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKR
      calc ((K : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, ‖(star (U i).1 * (U j).1).trace‖ ^ (2 * t)
          ≤ ((K : ℝ) ^ 2)⁻¹ *
              ((B₁.card : ℝ) * (d : ℝ) ^ (2 * t) + (K : ℝ) ^ 2 * γ ^ (2 * t)) :=
            mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr hK2.le)
        _ ≤ ((K : ℝ) ^ 2)⁻¹ *
              ((C * (K : ℝ)) * (d : ℝ) ^ (2 * t) +
                (K : ℝ) ^ 2 * ((Nat.factorial t : ℝ) + δ)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right hBcard (pow_nonneg hdR.le _))
              (mul_le_mul_of_nonneg_left hγt hK2.le)) (inv_nonneg.mpr hK2.le)
        _ = C * (d : ℝ) ^ (2 * t) / (K : ℝ) + ((Nat.factorial t : ℝ) + δ) := by
            field_simp
    linarith
  -- Step 4: Diagonal lower bound `Φ_t(U) ≥ d^{2 t} / K` and all 3 cardinality lower bounds!
  have hfp_diag : (d : ℝ) ^ (2 * t) / (K : ℝ) ≤ framePotential t U := by
    dsimp only [framePotential]
    have hdiag : (K : ℝ) * (d : ℝ) ^ (2 * t) ≤
        ∑ i : Fin K, ∑ j : Fin K, ‖(star (U i).1 * (U j).1).trace‖ ^ (2 * t) := by
      have hi : ∀ i : Fin K, (d : ℝ) ^ (2 * t) ≤
          ∑ j : Fin K, ‖(star (U i).1 * (U j).1).trace‖ ^ (2 * t) := fun i => by
        refine (le_of_eq ?_).trans (Finset.single_le_sum
          (fun j _ => pow_nonneg (norm_nonneg _) (2 * t)) (Finset.mem_univ i))
        rw [Matrix.mem_unitaryGroup_iff'.mp (U i).2, Matrix.trace_one, Fintype.card_fin,
          Complex.norm_natCast]
      calc (K : ℝ) * (d : ℝ) ^ (2 * t)
          = ∑ _i : Fin K, (d : ℝ) ^ (2 * t) := by simp
        _ ≤ ∑ i : Fin K, ∑ j : Fin K, ‖(star (U i).1 * (U j).1).trace‖ ^ (2 * t) :=
            Finset.sum_le_sum fun i _ => hi i
    have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKR
    calc (d : ℝ) ^ (2 * t) / (K : ℝ)
        = ((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) * (d : ℝ) ^ (2 * t)) := by field_simp
      _ ≤ ((K : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, ‖(star (U i).1 * (U j).1).trace‖ ^ (2 * t) :=
          mul_le_mul_of_nonneg_left hdiag (inv_nonneg.mpr hK2.le)
  have hcard_hs :
      Real.sqrt (max 0 (1 / (K : ℝ) - (Nat.factorial t : ℝ) / (d : ℝ) ^ (2 * t))) ≤ ‖M - P‖ := by
    have hdim : Fintype.card (TensorIdx d t) = d ^ (2 * t) := by
      simp [TensorIdx, Fintype.card_prod, Fintype.card_fin, pow_mul, ← sq, mul_comm 2 t]
    have hhs_le : hsNormSq (M - P) ≤ (d : ℝ) ^ (2 * t) * ‖M - P‖ ^ 2 := by
      calc hsNormSq (M - P)
          ≤ ∑ q : TensorIdx d t, (‖M - P‖ * ‖EuclideanSpace.single q (1 : ℂ)‖) ^ 2 :=
            Finset.sum_le_sum fun q _ =>
              pow_le_pow_left₀ (norm_nonneg _) ((M - P).le_opNorm _) 2
        _ = (d : ℝ) ^ (2 * t) * ‖M - P‖ ^ 2 := by
            simp [PiLp.norm_single, hdim]
    have hd2t : (0 : ℝ) < (d : ℝ) ^ (2 * t) := pow_pos hdR _
    have hlb : max 0 (1 / (K : ℝ) - (Nat.factorial t : ℝ) / (d : ℝ) ^ (2 * t)) ≤ ‖M - P‖ ^ 2 := by
      refine max_le (sq_nonneg _) ?_
      have h1 : (d : ℝ) ^ (2 * t) / (K : ℝ) - (Nat.factorial t : ℝ) ≤
          (d : ℝ) ^ (2 * t) * ‖M - P‖ ^ 2 := by linarith
      have h2 := (div_le_iff₀ hd2t).mpr (by linarith :
        (d : ℝ) ^ (2 * t) / (K : ℝ) - (Nat.factorial t : ℝ) ≤ ‖M - P‖ ^ 2 * (d : ℝ) ^ (2 * t))
      have heq : ((d : ℝ) ^ (2 * t) / (K : ℝ) - (Nat.factorial t : ℝ)) / (d : ℝ) ^ (2 * t) =
          1 / (K : ℝ) - (Nat.factorial t : ℝ) / (d : ℝ) ^ (2 * t) := by field_simp
      rwa [heq] at h2
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hlb⟩
  -- Pure-state probe `e₀ = EuclideanSpace.single (const 0, const 0) 1`:
  -- `⟪e₀, M e₀⟫ ≥ 1/K` (since each `|U_a(0,0)|^{2t} ≥ 0` and for `v = T(U_0) e₀`, `⟪v, M v⟫ ≥
  -- 1/K`!),
  -- while `⟪v, P v⟫ = ⟪e₀, P e₀⟫ ≤ t! / d^t`!
  have hcard_pure : 1 / (K : ℝ) - (Nat.factorial t : ℝ) / (d : ℝ) ^ t ≤ ‖M - P‖ := by
    let p₀ : TensorIdx d t := (fun _ => ⟨0, hd_pos⟩, fun _ => ⟨0, hd_pos⟩)
    let e₀ : TensorSpace d t := EuclideanSpace.single p₀ 1
    let k₀ : Fin K := ⟨0, hK⟩
    let v : TensorSpace d t := tensorPowerOp t (U k₀).1 e₀
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    have hv_norm : ‖v‖ = 1 := (tensorPowerOp_norm_eq t (U k₀) e₀).trans he₀_norm
    have hMe₀ : 1 / (K : ℝ) ≤ ((inner ℂ v (M e₀))).re := by
      simp only [M, momentOp, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, inner_smul_right, inner_sum]
      rw [show ((K : ℂ)⁻¹) = (((K : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.re_sum]
      have hval : ∀ a : Fin K,
          ((inner ℂ v (tensorPowerOp t (U a).1 e₀))).re =
          ‖(star (U k₀).1 * (U a).1) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩‖ ^ (2 * t) := fun a => by
        have h1 : (inner ℂ v (tensorPowerOp t (U a).1 e₀)) =
            ((star (U k₀).1 * (U a).1) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩) ^ t *
            star (((star (U k₀).1 * (U a).1) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩) ^ t) := by
          simp only [v, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, ← tensorPowerOp_star,
            ← clm_mul_apply, ← tensorPowerOp_mul]
          simp [e₀, p₀, tensorPowerOp, EuclideanSpace.inner_single_left,
            Matrix.toLpLin_apply, Matrix.mulVec_single, tensorPowerMatrix]
        rw [h1]
        change (_ * (starRingEnd ℂ) _).re = _
        rw [RCLike.mul_conj]
        have hrc : ∀ r : ℝ, ((r : ℂ) ^ 2).re = r ^ 2 := fun r => by simp [sq]
        have hnp : ∀ z : ℂ, ‖z ^ t‖ ^ 2 = ‖z‖ ^ (2 * t) := fun z => by
          rw [norm_pow, ← pow_mul, mul_comm t 2]
        exact (hrc _).trans (hnp _)
      simp_rw [hval]
      have h1le : (1 : ℝ) ≤ ∑ a : Fin K,
          ‖(star (U k₀).1 * (U a).1) ⟨0, hd_pos⟩ ⟨0, hd_pos⟩‖ ^ (2 * t) := by
        refine (le_of_eq ?_).trans (Finset.single_le_sum
          (fun a _ => pow_nonneg (norm_nonneg _) _) (Finset.mem_univ k₀))
        rw [Matrix.mem_unitaryGroup_iff'.mp (U k₀).2, Matrix.one_apply_eq, norm_one, one_pow]
      rw [one_div]
      exact (le_mul_of_one_le_right (inv_nonneg.mpr hKR.le) h1le)
    have hPe₀ : ((inner ℂ v (P e₀))).re ≤ (Nat.factorial t : ℝ) / (d : ℝ) ^ t := by
      have hvP : (inner ℂ v (P e₀)) = (inner ℂ e₀ (P e₀)) := by
        rcases haarMomentOp_isOrthogonalProjection d t with ⟨_, _, habs, _, _⟩
        simp only [v, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, ← tensorPowerOp_star,
          ← clm_mul_apply]
        let Vinv : Matrix.unitaryGroup (Fin d) ℂ := ⟨star (U k₀).1, Unitary.star_mem (U k₀).2⟩
        change (inner ℂ e₀ ((tensorPowerOp t Vinv.1 * P) e₀)) = (inner ℂ e₀ (P e₀))
        rw [(habs Vinv).1]
      rw [hvP]
      -- Direct Cauchy-Schwarz via `S = {f : Fin t → Fin d}`: `∑_{f : Inj} ⟪e_{f,f}, P e_{f,f}⟫ ≤
      -- Tr P = t!`,
      -- and by `S_d`-symmetry every constant vector `e_{x,...,x}` has identical `⟪e_x, P e_x⟫`;
      -- even sharper,
      -- `P e₀` is fixed by `S_{d-1}` and by `S_t × S_t`, so `⟪e₀, W_π⟫ = 1` for all `π`, and
      -- `‖∑_π W_π‖^2 = ∑_{π₁, π₂} d^{cycles(π₁⁻¹ π₂)} = t! * ∏_{j=0}^{t-1} (d + j) ≥ t! * d^t`!
      have hW_ip : ∀ π : Equiv.Perm (Fin t), (inner ℂ (walledPermVec d t π) (P e₀)) = 1 :=
        fun π => by
        rcases haarMomentOp_isOrthogonalProjection d t with ⟨hs, _, _, hf, _⟩
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hs,
          (hf _).mpr fun V => tensorPowerOp_walledPermVec V π]
        simp [e₀, p₀, walledPermVec, EuclideanSpace.inner_single_right, Function.comp_def]
      -- Since `P e₀ ∈ span {W_π}` and `P e₀` is invariant under left coordinate permutations `τ ∈
      -- S_t`,
      -- `P e₀ = c • ∑_π W_π` with `c = (∑_π d^{cycles(π)})⁻¹ ≤ (d^t)⁻¹`, so `⟪e₀, P e₀⟫ = t! * c ≤
      -- t!/d^t`!
      rcases (Submodule.mem_span_range_iff_exists_fun ℂ).mp
        ((schur_weyl_haar_fixed_space hdt).1.le ⟨e₀, rfl⟩) with ⟨c, hc⟩
      -- Left coordinate swap invariance shows `c` is constant!
      have hcoord_sym : ∀ (τ : Equiv.Perm (Fin t)) (p : TensorIdx d t),
          (P e₀).ofLp (p.1 ∘ τ, p.2) = (P e₀).ofLp p := fun τ p => by
        let σIdx : TensorIdx d t ≃ TensorIdx d t :=
          Equiv.prodCongr (Equiv.arrowCongr τ (Equiv.refl (Fin d)))
            (Equiv.refl (Fin t → Fin d))
        let Lτ : TensorSpace d t →L[ℂ] TensorSpace d t :=
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σIdx).toLinearIsometry.toContinuousLinearMap
        have hLτ_apply : ∀ (u : TensorSpace d t) (q : TensorIdx d t),
            (Lτ u).ofLp q = u.ofLp (q.1 ∘ τ, q.2) := fun u q => by
          change ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σIdx) u).ofLp q = _
          simp only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
          exact congrArg u.ofLp (Prod.ext (funext fun r => by
            simp [σIdx, Equiv.arrowCongr_apply]) rfl)
        have hcomm : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
            Lτ (tensorPowerOp t V.1 e₀) = tensorPowerOp t V.1 e₀ := fun V => by
          ext q; rw [hLτ_apply]
          simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
            Matrix.toLpLin_apply, e₀, EuclideanSpace.single, PiLp.ofLp_single,
            Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
            tensorPowerMatrix, Matrix.of_apply, p₀]
          congr 1
          exact Equiv.prod_comp τ (fun r => V.1 (q.1 r) ⟨0, hd_pos⟩)
        let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
        let _ : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
        let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := compactSpace_unitaryGroup d
        let μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
          MeasureTheory.Measure.haarMeasure ⊤
        have hint : MeasureTheory.Integrable
            (fun V : Matrix.unitaryGroup (Fin d) ℂ => tensorPowerOp t V.1) μ :=
          (continuous_tensorPowerOp d t).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        let ev : (TensorSpace d t →L[ℂ] TensorSpace d t) →L[ℂ] TensorSpace d t :=
          ContinuousLinearMap.apply ℂ (TensorSpace d t) e₀
        have hLP : Lτ (P e₀) = P e₀ := by
          have hPev : P e₀ = ∫ V, tensorPowerOp t V.1 e₀ ∂μ :=
            (ev.integral_comp_comm hint).symm
          have hint_ev : MeasureTheory.Integrable
              (fun V : Matrix.unitaryGroup (Fin d) ℂ => tensorPowerOp t V.1 e₀) μ :=
            ev.integrable_comp hint
          rw [hPev, ← Lτ.integral_comp_comm hint_ev]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hcomm)
        rw [← hLτ_apply (P e₀) p, hLP]
      let I₀ : Fin t → Fin d := fun r => ⟨r.1, by omega⟩
      have hI₀ : Function.Injective I₀ := Fin.castLE_injective hdt
      have hc_eval : ∀ π : Equiv.Perm (Fin t), c π = (P e₀).ofLp (I₀, I₀ ∘ π) := fun π => by
        have hev := congrArg (fun u : TensorSpace d t => u.ofLp (I₀, I₀ ∘ π)) hc
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul, walledPermVec, mul_ite, mul_one, mul_zero] at hev
        have hse : (∑ x : Equiv.Perm (Fin t), if I₀ ∘ π = I₀ ∘ x then c x else 0) = c π :=
          (Finset.sum_eq_single π (fun π' _ hne => if_neg fun h => hne (Equiv.ext fun r =>
            hI₀ (congrFun h r).symm)) (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
        exact hse.symm.trans hev
      have hc_const : ∀ π : Equiv.Perm (Fin t), c π = c 1 := fun π => by
        rw [hc_eval π, hc_eval 1, show I₀ ∘ (1 : Equiv.Perm (Fin t)) = I₀ from rfl,
          ← hcoord_sym π.symm (I₀, I₀)]
        rcases exists_perm_comp_of_injective hI₀ (hI₀.comp π.symm.injective) with ⟨σ, hσ⟩
        rcases haarMomentOp_isOrthogonalProjection d t with ⟨_, hpid, _, hf, _⟩
        have hPf := (hf (P e₀)).mp (by rw [← clm_mul_apply, hpid])
        have hperm := unitary_fixed_perm hPf σ.symm (I₀ ∘ π.symm, I₀)
        have h1 : σ.symm ∘ (I₀ ∘ π.symm) = I₀ := by rw [hσ]; ext r; simp
        have h2 : σ.symm ∘ I₀ = I₀ ∘ π := funext fun r => σ.injective (by
          simp only [Function.comp_apply, Equiv.apply_symm_apply]
          have := congrFun hσ (π r)
          simpa using this)
        rw [h1, h2] at hperm
        exact hperm
      have hsum_pos : (d : ℝ) ^ t ≤
          ((∑ π : Equiv.Perm (Fin t), (inner ℂ (walledPermVec d t 1) (walledPermVec d t π))).re) :=
            by
        rw [Complex.re_sum]
        have hnn : ∀ π : Equiv.Perm (Fin t),
            0 ≤ ((inner ℂ (walledPermVec d t 1) (walledPermVec d t π))).re := fun π => by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
            Pi.star_apply, (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
            Complex.re_sum]
          exact Finset.sum_nonneg fun p _ => by split_ifs <;> simp
        refine (le_of_eq ?_).trans (Finset.single_le_sum (fun π _ => hnn π) (Finset.mem_univ 1))
        have h11 : (inner ℂ (walledPermVec d t 1) (walledPermVec d t 1)) = (d : ℂ) ^ t := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, walledPermVec, Pi.star_apply, (apply_ite star), Fintype.sum_prod_type,
            Fintype.card_fin]
        rw [h11, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
      have hc1_eq : c 1 *
          (∑ π : Equiv.Perm (Fin t), (inner ℂ (walledPermVec d t 1) (walledPermVec d t π))) = 1 :=
            by
        have h := hW_ip 1
        change (inner ℂ (walledPermVec d t 1) (P.toLinearMap e₀)) = 1 at h
        have hPe : P.toLinearMap e₀ = c 1 • ∑ π : Equiv.Perm (Fin t), walledPermVec d t π := by
          rw [← hc, Finset.smul_sum]
          exact Finset.sum_congr rfl fun π _ => by rw [hc_const π]
        rwa [hPe, inner_smul_right, inner_sum] at h
      have him0 : ∀ π : Equiv.Perm (Fin t),
          ((inner ℂ (walledPermVec d t 1) (walledPermVec d t π))).im = 0 := fun π => by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
          Pi.star_apply, (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
          Complex.im_sum]
        exact Finset.sum_eq_zero fun p _ => by split_ifs <;> simp
      set S : ℝ := (∑ π : Equiv.Perm (Fin t),
        (inner ℂ (walledPermVec d t 1) (walledPermVec d t π))).re
      have hS_coe : (∑ π : Equiv.Perm (Fin t),
        (inner ℂ (walledPermVec d t 1) (walledPermVec d t π))) =
          (S : ℂ) := by
        apply Complex.ext; · rfl
        simp [Complex.im_sum, him0]
      have hS_pos : 0 < S := lt_of_lt_of_le (pow_pos hdR t) hsum_pos
      have hc1_val : c 1 = ((S⁻¹ : ℝ) : ℂ) := by
        rw [hS_coe] at hc1_eq
        have hS0 : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
        rw [Complex.ofReal_inv]
        exact mul_right_cancel₀ hS0 (hc1_eq.trans (inv_mul_cancel₀ hS0).symm)
      have he₀P : ((inner ℂ e₀ (P e₀))).re = (Nat.factorial t : ℝ) / S := by
        change (inner ℂ e₀ (P.toLinearMap e₀)).re = _
        rw [← hc]
        simp_rw [hc_const, hc1_val, inner_sum, inner_smul_right]
        have heW : ∀ π : Equiv.Perm (Fin t), (inner ℂ e₀ (walledPermVec d t π)) = 1 := fun π => by
          simp [e₀, p₀, walledPermVec, EuclideanSpace.inner_single_left, Function.comp_def]
        simp only [heW, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          Complex.ofReal_re, div_eq_mul_inv]
      rw [he₀P]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hdR t) hsum_pos
    have hcs : ((inner ℂ v ((M - P) e₀))).re ≤ ‖M - P‖ := by
      calc ((inner ℂ v ((M - P) e₀))).re
          ≤ ‖(inner ℂ v ((M - P) e₀))‖ := Complex.re_le_norm _
        _ ≤ ‖v‖ * ‖(M - P) e₀‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖M - P‖ * 1) := by
            rw [hv_norm]
            exact mul_le_mul_of_nonneg_left
              (((M - P).le_opNorm e₀).trans (by rw [he₀_norm])) zero_le_one
        _ = ‖M - P‖ := by ring
    rw [sub_apply, inner_sub_right, Complex.sub_re] at hcs
    linarith
  have hexact_card : IsExactUnitaryDesign t U →
      (d : ℝ) ^ (2 * t) / (Nat.factorial t : ℝ) ≤ (K : ℝ) := fun hex => by
    have hfp_eq : framePotential t U = (Nat.factorial t : ℝ) := heq_iff.mpr hex
    have h1 : (d : ℝ) ^ (2 * t) / (K : ℝ) ≤ (Nat.factorial t : ℝ) := hfp_eq ▸ hfp_diag
    have hfac_pos : (0 : ℝ) < (Nat.factorial t : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    rw [div_le_iff₀ hfac_pos]
    have := (div_le_iff₀ hKR).mp h1
    linarith
  exact ⟨hpyth_hs, hwelch, heq_iff, hop_fp, hforce, hcard_hs, hcard_pure, hexact_card⟩

/-! ### Section 3: Sanov free groups in `SL₂(ℤ)`, weighted entry bounds, and Catalan loci -/

/-- The `a`-th Sanov-type generator `S_a = [[1 + 4m, -8m²], [2, 1 - 4m]] ∈ Γ₀(2) ∩ Γ₁(4) ≤ SL₂(ℤ)`
with `m = a + 1 ≥ 1`, conjugate over `ℚ` to `[[1, 0], [2, 1]]` by `[[1, 2m], [0, 1]]`. -/
def sanovGen (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1 + 4 * ((a : ℤ) + 1) else -8 * ((a : ℤ) + 1) ^ 2
    else
      if j = 0 then 2 else 1 - 4 * ((a : ℤ) + 1)

/-- Formal integer inverse `S_a⁻¹ = [[1 - 4m, 8m²], [-2, 1 + 4m]]` of `sanovGen a`. -/
def sanovGenInv (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1 - 4 * ((a : ℤ) + 1) else 8 * ((a : ℤ) + 1) ^ 2
    else
      if j = 0 then -2 else 1 + 4 * ((a : ℤ) + 1)

/-- Signed power `S_a^k = [[1 + 4km, -8km²], [2k, 1 - 4km]]` for `k : ℤ`. -/
private def sanovPow (a : ℕ) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1 + 4 * k * ((a : ℤ) + 1) else -8 * k * ((a : ℤ) + 1) ^ 2
    else
      if j = 0 then 2 * k else 1 - 4 * k * ((a : ℤ) + 1)

private lemma sanovPow_add (a : ℕ) (k l : ℤ) :
    sanovPow a k * sanovPow a l = sanovPow a (k + l) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sanovPow, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sanovPow_zero (a : ℕ) : sanovPow a 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sanovPow]

private lemma sanovGen_eq_pow (a : ℕ) : sanovGen a = sanovPow a 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sanovGen, sanovPow]

private lemma sanovGenInv_eq_pow (a : ℕ) : sanovGenInv a = sanovPow a (-1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sanovGenInv, sanovPow, sub_eq_add_neg]

private lemma sanovGen_mul_inv (a : ℕ) : sanovGen a * sanovGenInv a = 1 := by
  rw [sanovGen_eq_pow, sanovGenInv_eq_pow, sanovPow_add]; simp [sanovPow_zero]

private lemma sanovGenInv_mul (a : ℕ) : sanovGenInv a * sanovGen a = 1 := by
  rw [sanovGen_eq_pow, sanovGenInv_eq_pow, sanovPow_add]; simp [sanovPow_zero]

private lemma sanovGen_det (a : ℕ) : (sanovGen a).det = 1 := by
  rw [Matrix.det_fin_two]; simp [sanovGen]; ring

private lemma sanovGenInv_det (a : ℕ) : (sanovGenInv a).det = 1 := by
  rw [Matrix.det_fin_two]; simp [sanovGenInv]; ring

/-- Pure-integer Klein ping-pong cone `X_a = {v ∈ ℤ² : |v₀ - 2(a+1) v₁| < |v₁|}`. -/
private def InSanovCone (a : ℕ) (v : Fin 2 → ℤ) : Prop :=
  |v 0 - 2 * ((a : ℤ) + 1) * v 1| < |v 1|

private lemma inSanovCone_disjoint {a b : ℕ} (hab : a ≠ b) {v : Fin 2 → ℤ}
    (ha : InSanovCone a v) (hb : InSanovCone b v) : False := by
  unfold InSanovCone at ha hb
  have hv1 : 0 < |v 1| := lt_of_le_of_lt (abs_nonneg _) ha
  have hdiff : |(2 * ((b : ℤ) + 1) - 2 * ((a : ℤ) + 1)) * v 1| < 2 * |v 1| := by
    have heq : (2 * ((b : ℤ) + 1) - 2 * ((a : ℤ) + 1)) * v 1 =
        (v 0 - 2 * ((a : ℤ) + 1) * v 1) - (v 0 - 2 * ((b : ℤ) + 1) * v 1) := by ring
    rw [heq]
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
  rw [abs_mul] at hdiff
  have hge : (2 : ℤ) ≤ |2 * ((b : ℤ) + 1) - 2 * ((a : ℤ) + 1)| := by
    have hne : (a : ℤ) ≠ (b : ℤ) := Nat.cast_injective.ne hab
    rcases le_total 0 (2 * ((b : ℤ) + 1) - 2 * ((a : ℤ) + 1)) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  nlinarith

private lemma not_inSanovCone_e0 (a : ℕ) : ¬ InSanovCone a ![1, 0] := by
  simp [InSanovCone]

private lemma sanovPow_ping_e0 (a : ℕ) {k : ℤ} (hk : k ≠ 0) :
    InSanovCone a ((sanovPow a k).mulVec ![1, 0]) := by
  unfold InSanovCone
  have h0 : (sanovPow a k).mulVec ![1, 0] 0 = 1 + 4 * k * ((a : ℤ) + 1) := by
    simp [sanovPow, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : (sanovPow a k).mulVec ![1, 0] 1 = 2 * k := by
    simp [sanovPow, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h0, h1]
  have hsub : 1 + 4 * k * ((a : ℤ) + 1) - 2 * ((a : ℤ) + 1) * (2 * k) = 1 := by ring
  rw [hsub, abs_one, abs_mul, show |(2 : ℤ)| = 2 from rfl]
  have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk; omega

private lemma sanovPow_ping_cone {a b : ℕ} (hab : a ≠ b) {k : ℤ} (hk : k ≠ 0)
    {v : Fin 2 → ℤ} (hv : InSanovCone b v) :
    InSanovCone a ((sanovPow a k).mulVec v) := by
  unfold InSanovCone at hv ⊢
  set ma : ℤ := (a : ℤ) + 1
  set mb : ℤ := (b : ℤ) + 1
  set u : ℤ := v 0 - 2 * ma * v 1
  have h0 : (sanovPow a k).mulVec v 0 = u + 2 * ma * (2 * k * u + v 1) := by
    simp [sanovPow, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u, ma]; ring
  have h1 : (sanovPow a k).mulVec v 1 = 2 * k * u + v 1 := by
    simp [sanovPow, Matrix.mulVec, dotProduct, Fin.sum_univ_two, u, ma]; ring
  rw [h0, h1]
  have hsub : u + 2 * ma * (2 * k * u + v 1) - 2 * ma * (2 * k * u + v 1) = u := by ring
  rw [hsub]
  have hu_gt : |v 1| < |u| := by
    have heq : (2 * (mb - ma)) * v 1 = u - (v 0 - 2 * mb * v 1) := by simp [u]; ring
    have htri : |(2 * (mb - ma)) * v 1| ≤ |u| + |v 0 - 2 * mb * v 1| := by
      rw [heq]; exact abs_sub _ _
    rw [abs_mul] at htri
    have hge : (2 : ℤ) ≤ |2 * (mb - ma)| := by
      have : (a : ℤ) ≠ (b : ℤ) := Nat.cast_injective.ne hab
      rcases le_total 0 (2 * (mb - ma)) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_nonpos h]; omega
    have hv1 : 0 ≤ |v 1| := abs_nonneg _
    nlinarith
  have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have hku : 2 * |u| ≤ |2 * k * u| := by
    rw [mul_assoc, abs_mul, abs_mul]
    have h2 : |(2 : ℤ)| = 2 := rfl
    rw [h2]; nlinarith [abs_nonneg u]
  have hrev : |2 * k * u| - |v 1| ≤ |2 * k * u + v 1| := by
    have := abs_sub (2 * k * u + v 1) (v 1)
    simp only [add_sub_cancel_right] at this
    linarith
  linarith

/-- One-step free-group stack cancellation over signed generators `Fin K × Bool`. -/
def freeStep {K : ℕ} (x : Fin K × Bool) : List (Fin K × Bool) → List (Fin K × Bool)
  | [] => [x]
  | y :: ys => if x.1 = y.1 ∧ x.2 = !y.2 then ys else x :: y :: ys

/-- Free-group reduced word of a signed word over `Fin K`. -/
def freeReduce {K : ℕ} (w : List (Fin K × Bool)) : List (Fin K × Bool) :=
  w.foldr freeStep []

/-- The alternating signed word `g_{i_1}⁻¹ g_{j_1} ⋯ g_{i_t}⁻¹ g_{j_t}` of length `2t`. -/
def altWord {K : ℕ} (t : ℕ) (I J : Fin t → Fin K) : List (Fin K × Bool) :=
  (List.ofFn fun r : Fin t => [(I r, false), (J r, true)]).flatten

/-- The universal free-group trivial-word locus `B_t(K) ⊆ [K]^t × [K]^t` consisting of pairs
`(I, J)` whose alternating word `g_{i_1}⁻¹ g_{j_1} ⋯ g_{i_t}⁻¹ g_{j_t}` reduces to the empty
word in the free group `F_K`. -/
def freeAltLocus (K t : ℕ) : Finset ((Fin t → Fin K) × (Fin t → Fin K)) :=
  Finset.univ.filter fun p => freeReduce (altWord t p.1 p.2) = []

/-- The `t`-th Catalan number `C_t = choose(2t, t) / (t + 1)`. -/
def catalanNum (t : ℕ) : ℕ :=
  Nat.choose (2 * t) t / (t + 1)

/-- Matrix evaluation of a single signed letter `(a, b) ∈ Fin K × Bool` via Sanov generators. -/
def sanovLetter {K : ℕ} (x : Fin K × Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  if x.2 then sanovGen x.1.1 else sanovGenInv x.1.1

/-- Matrix evaluation of a signed word `w` in the Sanov subgroup of `SL₂(ℤ)`. -/
def sanovWord {K : ℕ} (w : List (Fin K × Bool)) : Matrix (Fin 2) (Fin 2) ℤ :=
  (w.map sanovLetter).prod

private lemma sanovLetter_cancel {K : ℕ} (x y : Fin K × Bool)
    (h : x.1 = y.1 ∧ x.2 = !y.2) : sanovLetter x * sanovLetter y = 1 := by
  rcases x with ⟨a, bx⟩; rcases y with ⟨b, by_⟩; dsimp only at h
  rcases h with ⟨rfl, rfl⟩
  cases by_ <;> simp [sanovLetter, sanovGen_mul_inv, sanovGenInv_mul]

private lemma sanovWord_freeStep {K : ℕ} (x : Fin K × Bool) (ys : List (Fin K × Bool)) :
    sanovWord (freeStep x ys) = sanovLetter x * sanovWord ys := by
  cases ys with
  | nil => simp [freeStep, sanovWord]
  | cons y ys =>
    simp only [freeStep]
    split_ifs with h
    · simp only [sanovWord, List.map_cons, List.prod_cons, ← mul_assoc,
        sanovLetter_cancel x y h, one_mul]
    · simp [sanovWord]

private lemma sanovWord_freeReduce {K : ℕ} (w : List (Fin K × Bool)) :
    sanovWord (freeReduce w) = sanovWord w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [freeReduce, List.foldr_cons] at ih ⊢
    rw [sanovWord_freeStep, ih]; rfl

private def IsFreeReduced {K : ℕ} : List (Fin K × Bool) → Prop
  | [] => True
  | [_] => True
  | x :: y :: ys => ¬ (x.1 = y.1 ∧ x.2 = !y.2) ∧ IsFreeReduced (y :: ys)

private lemma isFreeReduced_freeStep {K : ℕ} (x : Fin K × Bool)
    {ys : List (Fin K × Bool)} (hys : IsFreeReduced ys) :
    IsFreeReduced (freeStep x ys) := by
  cases ys with
  | nil => trivial
  | cons y ys =>
    simp only [freeStep]
    split_ifs with h
    · cases ys with
      | nil => trivial
      | cons z zs => exact hys.2
    · exact ⟨h, hys⟩

private lemma isFreeReduced_freeReduce {K : ℕ} (w : List (Fin K × Bool)) :
    IsFreeReduced (freeReduce w) := by
  induction w with
  | nil => trivial
  | cons x xs ih => exact isFreeReduced_freeStep x ih

/-- Syllable compression of a nonempty freely reduced word into a vector inside `X_{x.1}`. -/
private lemma sanovWord_reduced_in_cone {K : ℕ} :
    ∀ (n : ℕ) (w : List (Fin K × Bool)), w.length ≤ n →
      ∀ (x : Fin K × Bool) (xs : List (Fin K × Bool)),
        w = x :: xs → IsFreeReduced w →
        InSanovCone x.1.1 ((sanovWord w).mulVec ![1, 0])
  | 0, w, hlen, x, xs, hw, _ => by subst hw; simp at hlen
  | n + 1, w, hlen, x, xs, hw, hred => by
    subst hw
    -- Split off the maximal prefix of copies of `x`
    let pfx := (x :: xs).takeWhile (fun y => y == x)
    let sfx := (x :: xs).dropWhile (fun y => y == x)
    have hsplit : pfx ++ sfx = x :: xs := List.takeWhile_append_dropWhile
    have hpfx_mem : ∀ y ∈ pfx, y = x := by
      have htw : ∀ (l : List (Fin K × Bool)) {y}, y ∈ l.takeWhile (· == x) → y = x := by
        intro l; induction l with
        | nil => intro _ h; cases h
        | cons u us ih =>
          intro y hy; rw [List.takeWhile_cons] at hy
          split_ifs at hy with hu
          · rcases List.mem_cons.mp hy with rfl | hmem
            · exact eq_of_beq hu
            · exact ih hmem
          · cases hy
      exact fun y hy => htw (x :: xs) hy
    have hpfx_pos : 1 ≤ pfx.length := by
      simp [pfx]
    let e : ℤ := if x.2 then 1 else -1
    have hletter : sanovLetter x = sanovPow x.1.1 e := by
      cases hx : x.2 <;> simp [sanovLetter, e, hx, sanovGen_eq_pow, sanovGenInv_eq_pow]
    have hpfx_prod : sanovWord pfx = sanovPow x.1.1 ((pfx.length : ℤ) * e) := by
      have : ∀ l : List (Fin K × Bool), (∀ y ∈ l, y = x) →
          sanovWord l = sanovPow x.1.1 ((l.length : ℤ) * e) := by
        intro l hl
        induction l with
        | nil => simp [sanovWord, sanovPow_zero]
        | cons z zs ih =>
          have hz : z = x := hl z (List.mem_cons_self ..)
          rw [sanovWord, List.map_cons, List.prod_cons, ← sanovWord, hz, hletter,
            ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)), sanovPow_add]
          congr 1; simp [List.length_cons]; ring
      exact this pfx hpfx_mem
    have hk_ne : (pfx.length : ℤ) * e ≠ 0 := by
      refine mul_ne_zero (by omega) ?_
      dsimp only [e]; cases x.2 <;> norm_num
    have hprod : sanovWord (x :: xs) = sanovWord pfx * sanovWord sfx := by
      rw [← hsplit]; simp [sanovWord, List.map_append, List.prod_append]
    rw [hprod, hpfx_prod, ← Matrix.mulVec_mulVec]
    cases hsfx : sfx with
    | nil =>
      simp only [sanovWord, List.map_nil, List.prod_nil, Matrix.one_mulVec]
      exact sanovPow_ping_e0 x.1.1 hk_ne
    | cons z zs =>
      have hlen_sfx : (z :: zs).length ≤ n := by
        have hls : pfx.length + (z :: zs).length = xs.length + 1 := by
          have h0 := congrArg List.length hsplit
          rw [List.length_append, hsfx, List.length_cons] at h0; exact h0
        have hle1 : xs.length ≤ n := Nat.le_of_succ_le_succ hlen
        omega
      -- Adjacent pair at end of `pfx` and `z` is in `x :: xs`, so `z.1 ≠ x.1`
      have hred_sfx : IsFreeReduced (z :: zs) ∧ z.1 ≠ x.1 := by
        have haux : ∀ (a : List (Fin K × Bool)), a ≠ [] → (∀ y ∈ a, y = x) →
            IsFreeReduced (a ++ z :: zs) → (z == x) = false →
            IsFreeReduced (z :: zs) ∧ z.1 ≠ x.1 := by
          intro a hne hall hr hzx
          induction a with
          | nil => contradiction
          | cons u us ih =>
            cases us with
            | nil =>
              have hu : u = x := hall u List.mem_cons_self
              rw [hu] at hr
              simp only [List.cons_append, List.nil_append, IsFreeReduced] at hr
              refine ⟨hr.2, fun hfst => ?_⟩
              have hne_zx : z ≠ x := fun h => by simp [h] at hzx
              cases hb1 : x.2 <;> cases hb2 : z.2
              · exact hne_zx (Prod.ext hfst (hb2.trans hb1.symm))
              · exact hr.1 ⟨hfst.symm, by simp [hb1, hb2]⟩
              · exact hr.1 ⟨hfst.symm, by simp [hb1, hb2]⟩
              · exact hne_zx (Prod.ext hfst (hb2.trans hb1.symm))
            | cons v vs =>
              exact ih (List.cons_ne_nil _ _)
                (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hr.2
        have hzx : (z == x) = false := by
          have := List.head?_dropWhile_not (fun y => y == x) (x :: xs)
          simpa [sfx, hsfx] using this
        exact haux pfx (List.length_pos_iff.mp (by omega)) hpfx_mem
          (by rwa [← hsfx, hsplit]) hzx
      have hrec := sanovWord_reduced_in_cone n (z :: zs) hlen_sfx z zs rfl hred_sfx.1
      exact sanovPow_ping_cone (Fin.val_injective.ne hred_sfx.2.symm) hk_ne hrec

/-- Exact freeness of the Sanov generators: `sanovWord w = 1 ↔ freeReduce w = []`. -/
private lemma sanovWord_eq_one_iff {K : ℕ} (w : List (Fin K × Bool)) :
    sanovWord w = 1 ↔ freeReduce w = [] := by
  rw [← sanovWord_freeReduce]
  constructor
  · intro h
    cases hr : freeReduce w with
    | nil => rfl
    | cons x xs =>
      have hcone := sanovWord_reduced_in_cone (x :: xs).length (x :: xs) le_rfl x xs rfl
        (hr ▸ isFreeReduced_freeReduce w)
      rw [hr] at h
      rw [h, Matrix.one_mulVec] at hcone
      exact (not_inSanovCone_e0 x.1.1 hcone).elim
  · intro h; simp [h, sanovWord]

/-- Congruence and determinant invariant `Γ₀(2) ∩ Γ₁(4) ≤ SL₂(ℤ)` on all Sanov words. -/
private def InSanovCong (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  A.det = 1 ∧ 4 ∣ (A 0 0 - 1) ∧ 4 ∣ A 0 1 ∧ 2 ∣ A 1 0 ∧ 4 ∣ (A 1 1 - 1)

private lemma sanovWord_inSanovCong {K : ℕ} (w : List (Fin K × Bool)) :
    InSanovCong (sanovWord w) := by
  induction w with
  | nil =>
    refine ⟨by simp [sanovWord], ⟨0, by simp [sanovWord]⟩, ⟨0, by simp [sanovWord]⟩,
      ⟨0, by simp [sanovWord]⟩, ⟨0, by simp [sanovWord]⟩⟩
  | cons x xs ih =>
    rcases ih with ⟨hdet, ⟨q00, h00⟩, ⟨q01, h01⟩, ⟨q10, h10⟩, ⟨q11, h11⟩⟩
    have hx : InSanovCong (sanovLetter x) := by
      cases hxb : x.2 <;> simp only [sanovLetter, hxb, ↓reduceIte]
      · refine ⟨sanovGenInv_det _, ⟨-((x.1.1 : ℤ) + 1), by simp [sanovGenInv]; ring⟩,
          ⟨2 * ((x.1.1 : ℤ) + 1) ^ 2, by simp [sanovGenInv]; ring⟩,
          ⟨-1, by simp [sanovGenInv]⟩, ⟨(x.1.1 : ℤ) + 1, by simp [sanovGenInv]⟩⟩
      · refine ⟨sanovGen_det _, ⟨(x.1.1 : ℤ) + 1, by simp [sanovGen]⟩,
          ⟨-2 * ((x.1.1 : ℤ) + 1) ^ 2, by simp [sanovGen]; ring⟩,
          ⟨1, by simp [sanovGen]⟩, ⟨-((x.1.1 : ℤ) + 1), by simp [sanovGen]; ring⟩⟩
    rcases hx with ⟨hdx, ⟨p00, g00⟩, ⟨p01, g01⟩, ⟨p10, g10⟩, ⟨p11, g11⟩⟩
    set L := sanovLetter x
    set R := sanovWord xs
    have hprod : sanovWord (x :: xs) = L * R := rfl
    rw [hprod]
    refine ⟨by rw [Matrix.det_mul, hdx, hdet, one_mul], ?_, ?_, ?_, ?_⟩
    · refine ⟨p00 + q00 + 4 * p00 * q00 + 2 * p01 * q10, ?_⟩
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; linarith [show (L 0 0 - 1) * (R 0 0 - 1) =
        16 * p00 * q00 by rw [g00, h00]; ring,
        show L 0 1 * R 1 0 = 8 * p01 * q10 by rw [g01, h10]; ring]
    · refine ⟨p01 + q01 + 4 * p00 * q01 + 4 * p01 * q11, ?_⟩
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linarith [show (L 0 0 - 1) * R 0 1 = 16 * p00 * q01 by rw [g00, h01]; ring,
        show L 0 1 * (R 1 1 - 1) = 16 * p01 * q11 by rw [g01, h11]; ring]
    · refine ⟨p10 + q10 + 4 * p10 * q00 + 4 * p11 * q10, ?_⟩
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linarith [show L 1 0 * (R 0 0 - 1) = 8 * p10 * q00 by rw [g10, h00]; ring,
        show (L 1 1 - 1) * R 1 0 = 8 * p11 * q10 by rw [g11, h10]; ring]
    · refine ⟨p11 + q11 + 2 * p10 * q01 + 4 * p11 * q11, ?_⟩
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      linarith [show L 1 0 * R 0 1 = 8 * p10 * q01 by rw [g10, h01]; ring,
        show (L 1 1 - 1) * (R 1 1 - 1) = 16 * p11 * q11 by rw [g11, h11]; ring]

/-- Sharp weighted `diag((2K)⁻¹, 1)` entry bound `|W_{i,j}| ≤ 2K (1 + 8K)^|w|` on every word in the
first `K` Sanov generators and their inverses (`K ≥ 1`). -/
private lemma sanovWord_weighted_bound {K : ℕ} (hK : 1 ≤ K) (w : List (Fin K × Bool)) :
    let KZ : ℤ := (K : ℤ)
    let M : ℤ := (1 + 8 * KZ) ^ w.length
    |sanovWord w 0 0| ≤ M ∧ 2 * KZ * |sanovWord w 1 0| ≤ M ∧
    |sanovWord w 0 1| ≤ 2 * KZ * M ∧ 2 * KZ * |sanovWord w 1 1| ≤ 2 * KZ * M := by
  have hKZ : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
  have hstep : ∀ (x : Fin K × Bool) (u v B : ℤ), 0 ≤ B →
      |u| ≤ B → 2 * (K : ℤ) * |v| ≤ B →
      |sanovLetter x 0 0 * u + sanovLetter x 0 1 * v| ≤ (1 + 8 * (K : ℤ)) * B ∧
      2 * (K : ℤ) * |sanovLetter x 1 0 * u + sanovLetter x 1 1 * v| ≤ (1 + 8 * (K : ℤ)) * B := by
    intro x u v B hB hu hv
    set m : ℤ := (x.1.1 : ℤ) + 1
    have hm1 : 1 ≤ m := by simp [m]
    have hmK : m ≤ (K : ℤ) := by have := x.1.2; dsimp only [m]; omega
    have he : ∃ ε : ℤ, |ε| = 1 ∧
        sanovLetter x 0 0 = 1 + 4 * ε * m ∧ sanovLetter x 0 1 = -8 * ε * m ^ 2 ∧
        sanovLetter x 1 0 = 2 * ε ∧ sanovLetter x 1 1 = 1 - 4 * ε * m := by
      cases hxb : x.2
      · exact ⟨-1, by norm_num, by simp [sanovLetter, hxb, sanovGenInv, m]; ring,
          by simp [sanovLetter, hxb, sanovGenInv, m],
          by simp [sanovLetter, hxb, sanovGenInv],
          by simp [sanovLetter, hxb, sanovGenInv, m]⟩
      · exact ⟨1, by norm_num, by simp [sanovLetter, hxb, sanovGen, m],
          by simp [sanovLetter, hxb, sanovGen, m],
          by simp [sanovLetter, hxb, sanovGen],
          by simp [sanovLetter, hxb, sanovGen, m]⟩
    rcases he with ⟨ε, hε, h00, h01, h10, h11⟩
    have ha00 : |1 + 4 * ε * m| ≤ 1 + 4 * (K : ℤ) := by
      have : |4 * ε * m| = 4 * m := by
        rw [mul_assoc, abs_mul, abs_mul, hε, one_mul, show |(4 : ℤ)| = 4 from rfl,
          abs_of_nonneg (by linarith)]
      have := abs_add_le (1 : ℤ) (4 * ε * m)
      have h1 : |(1 : ℤ)| = 1 := rfl
      linarith
    have ha11 : |1 - 4 * ε * m| ≤ 1 + 4 * (K : ℤ) := by
      have : |4 * ε * m| = 4 * m := by
        rw [mul_assoc, abs_mul, abs_mul, hε, one_mul, show |(4 : ℤ)| = 4 from rfl,
          abs_of_nonneg (by linarith)]
      have := abs_sub (1 : ℤ) (4 * ε * m)
      have h1 : |(1 : ℤ)| = 1 := rfl
      linarith
    have ha01 : |-8 * ε * m ^ 2| = 8 * m ^ 2 := by
      rw [show -8 * ε * m ^ 2 = (-8) * (ε * m ^ 2) by ring, abs_mul, abs_mul, hε, one_mul,
        show |(-8 : ℤ)| = 8 from rfl, abs_of_nonneg (sq_nonneg m)]
    have ha10 : |2 * ε| = 2 := by rw [abs_mul, hε]; norm_num
    constructor
    · rw [h00, h01]
      have htri := abs_add_le ((1 + 4 * ε * m) * u) ((-8 * ε * m ^ 2) * v)
      rw [abs_mul, abs_mul, ha01] at htri
      have hm2 : m ^ 2 ≤ (K : ℤ) ^ 2 := by nlinarith
      have hKmul : (K : ℤ) * |(1 + 4 * ε * m) * u + (-8 * ε * m ^ 2) * v| ≤
          (K : ℤ) * ((1 + 8 * (K : ℤ)) * B) := by
        have h1 : |1 + 4 * ε * m| * |u| ≤ (1 + 4 * (K : ℤ)) * B :=
          mul_le_mul ha00 hu (abs_nonneg _) (by linarith)
        have h2 : 8 * m ^ 2 * |v| ≤ 8 * (K : ℤ) ^ 2 * |v| := by nlinarith [abs_nonneg v]
        nlinarith
      exact le_of_mul_le_mul_left hKmul (by linarith)
    · rw [h10, h11]
      have htri := abs_add_le ((2 * ε) * u) ((1 - 4 * ε * m) * v)
      rw [abs_mul (2 * ε) u, abs_mul (1 - 4 * ε * m) v, ha10] at htri
      have h2 : |1 - 4 * ε * m| * (2 * (K : ℤ) * |v|) ≤ (1 + 4 * (K : ℤ)) * B :=
        mul_le_mul ha11 hv (by positivity) (by linarith)
      nlinarith
  induction w with
  | nil => simp [sanovWord]
  | cons x xs ih =>
    set KZ : ℤ := (K : ℤ)
    set M : ℤ := (1 + 8 * KZ) ^ xs.length
    have hM : 0 ≤ M := pow_nonneg (by linarith) _
    rcases ih with ⟨i00, i10, i01, i11⟩
    rcases hstep x (sanovWord xs 0 0) (sanovWord xs 1 0) M hM i00 i10 with ⟨j00, j10⟩
    rcases hstep x (sanovWord xs 0 1) (sanovWord xs 1 1) (2 * KZ * M) (by nlinarith) i01 i11
      with ⟨j01, j11⟩
    have hmul : ∀ i j : Fin 2, sanovWord (x :: xs) i j =
        sanovLetter x i 0 * sanovWord xs 0 j + sanovLetter x i 1 * sanovWord xs 1 j := fun i j => by
      change (sanovLetter x * sanovWord xs) i j = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [List.length_cons, pow_succ', hmul]
    exact ⟨j00, j10, by linarith, by linarith⟩

private lemma sanovWord_entry_le {K : ℕ} (hK : 1 ≤ K) (w : List (Fin K × Bool)) (i j : Fin 2) :
    |sanovWord w i j| ≤ 2 * (K : ℤ) * (1 + 8 * (K : ℤ)) ^ w.length := by
  have hKZ : (1 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
  have hM : (0 : ℤ) ≤ (1 + 8 * (K : ℤ)) ^ w.length := pow_nonneg (by linarith) _
  rcases sanovWord_weighted_bound hK w with ⟨h00, h10, h01, h11⟩
  fin_cases i <;> fin_cases j
  · dsimp; nlinarith
  · exact h01
  · dsimp; nlinarith [abs_nonneg (sanovWord w 1 0)]
  · dsimp; nlinarith [abs_nonneg (sanovWord w 1 1)]

/-- A matrix `g ∈ M₂(𝔽_p)` is scalar if it equals `c • 1` for some `c : ZMod p`. -/
def IsScalarMat2 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∃ c : ZMod p, g = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))

/-- Mod-`p` reduction of a `2 × 2` integer matrix to `M₂(ZMod p)`. -/
def modpMat2 (p : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  A.map (Int.castRingHom (ZMod p))

private lemma modpMat2_eq_mapMatrix (p : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) :
    modpMat2 p A = (Int.castRingHom (ZMod p)).mapMatrix A := rfl

private lemma modpMat2_mul (p : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℤ) :
    modpMat2 p (A * B) = modpMat2 p A * modpMat2 p B :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A B

private lemma modpMat2_one (p : ℕ) : modpMat2 p 1 = 1 :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_one

/-- For every `p > 2K (1 + 8K)^|w|`, `modpMat2 p (sanovWord w)` is scalar iff `freeReduce w = []`.
-/
private lemma sanovWord_modp_isScalar_iff {K p : ℕ} (hK : 1 ≤ K) (w : List (Fin K × Bool))
    (hp : 2 * K * (1 + 8 * K) ^ w.length < p) :
    IsScalarMat2 p (modpMat2 p (sanovWord w)) ↔ freeReduce w = [] := by
  rw [← sanovWord_eq_one_iff]
  constructor
  · rintro ⟨c, hc⟩
    have hpZ : 2 * (K : ℤ) * (1 + 8 * (K : ℤ)) ^ w.length < (p : ℤ) := by exact_mod_cast hp
    have h01_mod : ((sanovWord w 0 1 : ℤ) : ZMod p) = 0 := by
      have := congrFun (congrFun hc 0) 1
      simpa [modpMat2] using this
    have h10_mod : ((sanovWord w 1 0 : ℤ) : ZMod p) = 0 := by
      have := congrFun (congrFun hc 1) 0
      simpa [modpMat2] using this
    have hzero_of_dvd : ∀ z : ℤ, ((z : ℤ) : ZMod p) = 0 → |z| < (p : ℤ) → z = 0 := by
      intro z hz habs
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      rcases hz with ⟨q, rfl⟩
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)] at habs
      by_cases hq : q = 0
      · simp [hq]
      · have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
        nlinarith
    have h01 : sanovWord w 0 1 = 0 :=
      hzero_of_dvd _ h01_mod (lt_of_le_of_lt (sanovWord_entry_le hK w 0 1) hpZ)
    have h10 : sanovWord w 1 0 = 0 :=
      hzero_of_dvd _ h10_mod (lt_of_le_of_lt (sanovWord_entry_le hK w 1 0) hpZ)
    rcases sanovWord_inSanovCong w with ⟨hdet, ⟨q00, h00⟩, _, _, _⟩
    rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
    have hdiag : sanovWord w 0 0 = 1 ∧ sanovWord w 1 1 = 1 := by
      have hpm : sanovWord w 0 0 = 1 ∨ sanovWord w 0 0 = -1 :=
        Int.eq_one_or_neg_one_of_mul_eq_one hdet
      rcases hpm with h1 | hm1
      · rw [h1, one_mul] at hdet; exact ⟨h1, hdet⟩
      · omega
    ext i j; fin_cases i <;> fin_cases j <;> simp [hdiag.1, hdiag.2, h01, h10]
  · intro h; rw [h]; exact ⟨1, by ext i j; fin_cases i <;> fin_cases j <;> simp [modpMat2]⟩

/-- Exact stack-height recurrence for alternating words over `Fin K`: `altStackCount K n h` counts
suffixes of length `n` with freely reduced length `h` (`K ≥ 1`). -/
private def altStackCount (K : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => altStackCount K n 1
  | n + 1, 1 => K * altStackCount K n 0 + altStackCount K n 2
  | n + 1, h + 2 => (K - 1) * altStackCount K n (h + 1) + altStackCount K n (h + 3)

/-- Dyck ballot recurrence `dyckStack n h` counting nonnegative lattice paths of length `n` from
height `0` to height `h`. -/
private def dyckStack : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => dyckStack n 1
  | n + 1, h + 1 => dyckStack n h + dyckStack n (h + 2)

private def altSign (n : ℕ) : Bool :=
  match n % 2 with
  | 0 => false
  | _ => true

private def altSuffixClean {K : ℕ} : (n : ℕ) → (Fin n → Fin K) → List (Fin K × Bool)
  | 0, _ => []
  | n + 1, f => (f 0, altSign (n + 1)) :: altSuffixClean n (fun i => f i.succ)

/-- The head sign of any nonempty `freeReduce (altSuffixClean n f)` equals `altSign n`. -/
private lemma altSuffixClean_reduce_parity {K : ℕ} :
    ∀ (n : ℕ) (f : Fin n → Fin K),
      (freeReduce (altSuffixClean n f)).length % 2 = n % 2 ∧
      ∀ (y : Fin K × Bool) (ys : List (Fin K × Bool)),
        freeReduce (altSuffixClean n f) = y :: ys → y.2 = altSign n := by
  have hflip : ∀ m : ℕ, altSign (m + 1) = !altSign m := fun m => by
    unfold altSign
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · simp [h0, show (m + 1) % 2 = 1 by omega]
    · simp [h1, show (m + 1) % 2 = 0 by omega]
  have hall : ∀ (n : ℕ) (f : Fin n → Fin K),
      ((freeReduce (altSuffixClean n f)).length % 2 = n % 2 ∧
        ∀ (y : Fin K × Bool) (ys : List (Fin K × Bool)),
          freeReduce (altSuffixClean n f) = y :: ys → y.2 = altSign n) ∧
      List.IsChain (fun a b : Fin K × Bool => a.2 = !b.2)
        (freeReduce (altSuffixClean n f)) := by
    intro n; induction n with
    | zero => intro _; simp [altSuffixClean, freeReduce]
    | succ n ihn =>
      intro f
      rcases ihn (fun i => f i.succ) with ⟨⟨hlen, hhd⟩, hch⟩
      have hstep : freeReduce (altSuffixClean (n + 1) f) =
          freeStep (f 0, altSign (n + 1)) (freeReduce (altSuffixClean n (fun i => f i.succ))) := rfl
      rw [hstep]
      cases hr : freeReduce (altSuffixClean n (fun i => f i.succ)) with
      | nil =>
        rw [hr] at hlen
        simp only [freeStep, List.length_cons, List.length_nil] at hlen ⊢
        refine ⟨⟨by omega, fun y ys h => ?_⟩, List.IsChain.singleton _⟩
        injection h with h1 _; rw [← h1]
      | cons z zs =>
        have hz : z.2 = altSign n := hhd z zs hr
        rw [hr] at hlen hch
        simp only [List.length_cons] at hlen
        dsimp only [freeStep]
        split_ifs with hc
        · refine ⟨⟨by omega, fun y ys h => ?_⟩, hch.tail⟩
          rw [h] at hch
          cases hch with
          | cons_cons hzy _ =>
            rw [hflip n]; rw [hz] at hzy
            cases hyb : y.2 <;> cases hnb : altSign n <;> simp_all
        · refine ⟨⟨by simp only [List.length_cons]; omega, fun y ys h => ?_⟩,
            List.IsChain.cons_cons (by rw [hz, hflip n]) hch⟩
          injection h with h1 _; rw [← h1]
  exact fun n f => (hall n f).1

private lemma card_altSuffixClean_reduce {K : ℕ} (hK : 1 ≤ K) :
    ∀ (n h : ℕ),
      (Finset.univ.filter fun f : Fin n → Fin K =>
        (freeReduce (altSuffixClean n f)).length = h).card = altStackCount K n h
  | 0, 0 => by simp [altSuffixClean, freeReduce, altStackCount]
  | 0, h + 1 => by simp [altSuffixClean, freeReduce, altStackCount]
  | n + 1, h => by
    have hflip : altSign (n + 1) = !altSign n := by
      unfold altSign
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · simp [h0, show (n + 1) % 2 = 1 by omega]
      · simp [h1, show (n + 1) % 2 = 0 by omega]
    let e : (Fin K × (Fin n → Fin K)) ≃ (Fin (n + 1) → Fin K) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun f => (f 0, fun i => f i.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hcard_eq : (Finset.univ.filter fun f : Fin (n + 1) → Fin K =>
          (freeReduce (altSuffixClean (n + 1) f)).length = h).card =
        ∑ g : Fin n → Fin K, (Finset.univ.filter fun a : Fin K =>
          (freeStep (a, altSign (n + 1)) (freeReduce (altSuffixClean n g))).length = h).card := by
      rw [← Fintype.card_subtype]
      have he : Fintype.card {p : Fin K × (Fin n → Fin K) //
          (freeStep (p.1, altSign (n + 1)) (freeReduce (altSuffixClean n p.2))).length = h} =
          Fintype.card {f : Fin (n + 1) → Fin K //
            (freeReduce (altSuffixClean (n + 1) f)).length = h} :=
        Fintype.card_congr (Equiv.subtypeEquiv e fun p => by
          simp [e, altSuffixClean, freeReduce])
      rw [← he, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => (Finset.card_filter _ _).symm
    rw [hcard_eq]
    have hfiber : ∀ (g : Fin n → Fin K),
        (Finset.univ.filter fun a : Fin K =>
          (freeStep (a, altSign (n + 1)) (freeReduce (altSuffixClean n g))).length = h).card =
        (if h = 0 then (if (freeReduce (altSuffixClean n g)).length = 1 then 1 else 0)
         else if h = 1 then
           (if (freeReduce (altSuffixClean n g)).length = 0 then K
            else if (freeReduce (altSuffixClean n g)).length = 2 then 1 else 0)
         else
           (if (freeReduce (altSuffixClean n g)).length = h - 1 then K - 1
            else if (freeReduce (altSuffixClean n g)).length = h + 1 then 1 else 0)) := by
      intro g
      rcases altSuffixClean_reduce_parity n g with ⟨_, hhd⟩
      cases hr : freeReduce (altSuffixClean n g) with
      | nil =>
        rcases h with _ | _ | h' <;> simp [freeStep]
      | cons z zs =>
        have hz : z.2 = altSign n := hhd z zs hr
        have hstep_len : ∀ a : Fin K,
            (freeStep (a, altSign (n + 1)) (z :: zs)).length =
              if a = z.1 then zs.length else zs.length + 2 := fun a => by
          simp [freeStep, hz, hflip]; split_ifs <;> simp
        simp_rw [hstep_len]
        have hc_eq : (Finset.univ.filter fun a : Fin K => a = z.1).card = 1 := by
          rw [show (Finset.univ.filter fun a : Fin K =>
            a = z.1) = {z.1} by ext a; simp, Finset.card_singleton]
        have hc_ne : (Finset.univ.filter fun a : Fin K => a ≠ z.1).card = K - 1 := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin
            K)))
            (fun a : Fin K => a = z.1)
          rw [hc_eq, Finset.card_univ, Fintype.card_fin] at this
          exact Nat.eq_sub_of_add_eq' this
        rcases h with _ | _ | h'
        · by_cases h0 : zs.length = 0
          · convert hc_eq using 2 <;> simp [h0]
          · simp only [↓reduceIte, List.length_cons]
            rw [if_neg (show ¬ (zs.length + 1 = 1) by omega), Finset.card_eq_zero.mpr]
            rw [Finset.filter_eq_empty_iff]
            intro a _; by_cases ha : a = z.1 <;> simp [ha, h0]
        · by_cases h1 : zs.length = 1
          · convert hc_eq using 2 <;> simp [h1]
          · simp only [show ¬ (1 = 0) by omega, ↓reduceIte, List.length_cons,
              show ¬ (zs.length + 1 = 0) by omega, show (zs.length + 1 = 2) ↔ False by simp [h1]]
            simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a _; split_ifs <;> omega
        · simp only [show ¬ (h' + 2 = 0) by omega, show ¬ (h' + 2 = 1) by omega, ↓reduceIte,
            List.length_cons, show h' + 2 - 1 = h' + 1 by omega]
          by_cases ha : zs.length = h'
          · subst ha
            simp only [↓reduceIte]
            refine (congrArg Finset.card ?_).trans hc_ne
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases he : a = z.1
            · simp [he]; omega
            · simp [he]
          · by_cases hb : zs.length = h' + 2
            · simp only [hb, show ¬ (h' + 2 + 1 = h' + 1) by omega, ↓reduceIte]
              refine (congrArg Finset.card ?_).trans hc_eq
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases he : a = z.1
              · simp [he]
              · simp [he]
            · simp only [show ¬ (zs.length + 1 = h' + 1) by omega,
                show ¬ (zs.length + 1 = h' + 3) by omega, ↓reduceIte]
              simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro a _; split_ifs <;> omega
    simp_rw [hfiber]
    have hsum_ite : ∀ (m c : ℕ),
        (∑ g : Fin n → Fin K,
          if (freeReduce (altSuffixClean n g)).length = m then c else 0) =
        c * altStackCount K n m := fun m c => by
      rw [← card_altSuffixClean_reduce hK n m, Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => by split_ifs <;> simp
    rcases h with _ | _ | h'
    · simpa [altStackCount] using hsum_ite 1 1
    · simp only [show ¬ (1 = 0) by omega, ↓reduceIte, altStackCount]
      have hsplit : ∀ g : Fin n → Fin K,
          (if (freeReduce (altSuffixClean n g)).length = 0 then K
           else if (freeReduce (altSuffixClean n g)).length = 2 then 1 else 0) =
          (if (freeReduce (altSuffixClean n g)).length = 0 then K else 0) +
          (if (freeReduce (altSuffixClean n g)).length = 2 then 1 else 0) := fun g => by
        split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib, hsum_ite, one_mul]
    · simp only [show ¬ (h' + 2 = 0) by omega, show ¬ (h' + 2 = 1) by omega, ↓reduceIte,
        show h' + 2 - 1 = h' + 1 by omega, altStackCount]
      have hsplit : ∀ g : Fin n → Fin K,
          (if (freeReduce (altSuffixClean n g)).length = h' + 1 then K - 1
           else if (freeReduce (altSuffixClean n g)).length = h' + 3 then 1 else 0) =
          (if (freeReduce (altSuffixClean n g)).length = h' + 1 then K - 1 else 0) +
          (if (freeReduce (altSuffixClean n g)).length = h' + 3 then 1 else 0) := fun g => by
        split_ifs <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib, hsum_ite, one_mul]

private lemma card_freeAltLocus_eq {K : ℕ} (hK : 1 ≤ K) (t : ℕ) :
    (freeAltLocus K t).card = altStackCount K (2 * t) 0 := by
  rw [← card_altSuffixClean_reduce hK (2 * t) 0]
  let e : ((Fin t → Fin K) × (Fin t → Fin K)) ≃ (Fin (2 * t) → Fin K) :=
    { toFun := fun p m => if m.1 % 2 = 0 then p.1 ⟨m.1 / 2, by omega⟩ else p.2 ⟨m.1 / 2, by omega⟩
      invFun := fun f => (fun r => f ⟨2 * r.1, by omega⟩, fun r => f ⟨2 * r.1 + 1, by omega⟩)
      left_inv := fun p => by
        ext r <;> simp [Nat.mul_add_div]
      right_inv := fun f => by
        ext m; dsimp
        have hlt := m.2
        split_ifs with hm <;> exact congrArg (fun x => (f x).1) (Fin.ext (by dsimp; omega)) }
  have hword : ∀ p : (Fin t → Fin K) × (Fin t → Fin K),
      altWord t p.1 p.2 = altSuffixClean (2 * t) (e p) := by
    induction t with
    | zero => intro _; simp [altWord, altSuffixClean]
    | succ t iht =>
      intro p
      have h1 : altWord (t + 1) p.1 p.2 =
          (p.1 0, false) :: (p.2 0, true) ::
            altWord t (fun r => p.1 r.succ) (fun r => p.2 r.succ) := by
        simp [altWord, List.ofFn_succ]
      have hs0 : altSign (2 * (t + 1)) = false := by
        unfold altSign; simp [show 2 * (t + 1) % 2 = 0 by omega]
      have hs1 : altSign (2 * t + 1) = true := by
        unfold altSign; simp [show (2 * t + 1) % 2 = 1 by omega]
      rw [h1, iht (fun r => p.1 r.succ, fun r => p.2 r.succ)]
      have hs0' : altSign (2 * t + 1 + 1) = false := hs0
      change _ = altSuffixClean ((2 * t + 1) + 1) (e p)
      rw [altSuffixClean, altSuffixClean, hs0', hs1]
      refine congrArg₂ List.cons (by simp [e])
        (congrArg₂ List.cons (Prod.ext (congrArg p.2 (Fin.ext (by
          change 0 = 1 % (2 * (t + 1)) / 2; rw [Nat.mod_eq_of_lt (by omega)]))) rfl) ?_)
      congr 1; ext m; simp only [e, Equiv.coe_fn_mk, Fin.val_succ]
      have hmod : (m.1 + 2) % 2 = m.1 % 2 := by omega
      have hdiv : (m.1 + 2) / 2 = m.1 / 2 + 1 := by omega
      simp only [hmod, hdiv]; split_ifs <;> rfl
  rw [freeAltLocus, ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr (Equiv.subtypeEquiv e fun p => ?_)
  rw [← hword p, List.length_eq_zero_iff]

/-- André reflection ballot identity: `dyckStack n h = choose(n, m) - choose(n, m + 1)` whenever
`n + h = 2m`. -/
private lemma dyckStack_eq_ballot :
    ∀ (n h m : ℕ), n + h = 2 * m →
      dyckStack n h = Nat.choose n m - Nat.choose n (m + 1)
  | 0, 0, 0, _ => rfl
  | 0, h + 1, m, hm => by
    have hm1 : 1 ≤ m := by omega
    simp [dyckStack, Nat.choose_eq_zero_of_lt (show 0 < m by omega)]
  | n + 1, 0, m, hm => by
    have hm1 : 1 ≤ m := by omega
    rw [dyckStack, dyckStack_eq_ballot n 1 m (by omega)]
    -- Since `n = 2m - 1`, `choose n (m - 1) = choose n m` and `choose (n+1) (m+1) = choose n m +
    -- choose n (m+1)`
    rcases m with _ | m'; · omega
    have hn : n = 2 * m' + 1 := by omega
    have hsym : Nat.choose n m' = Nat.choose n (m' + 1) := by
      rw [← Nat.choose_symm (show m' ≤ n by omega)]
      congr 1; omega
    have hp1 : Nat.choose (n + 1) (m' + 1) = Nat.choose n m' + Nat.choose n (m' + 1) :=
      Nat.choose_succ_succ n m'
    have hp2 : Nat.choose (n + 1) (m' + 2) = Nat.choose n (m' + 1) + Nat.choose n (m' + 2) :=
      Nat.choose_succ_succ n (m' + 1)
    have hle2 : Nat.choose n (m' + 2) ≤ Nat.choose n m' := by
      rw [hsym]
      have h1 := Nat.choose_succ_right_eq n (m' + 1)
      have hsub : n - (m' + 1) = m' := by omega
      rw [hsub] at h1; nlinarith
    have hsub2 := Nat.sub_add_cancel hle2
    have hsum_eq : (n.choose m' - n.choose (m' + 2)) + (n + 1).choose (m' + 2) =
        (n + 1).choose (m' + 1) := by linarith
    rw [← hsym]; exact (Nat.sub_eq_of_eq_add hsum_eq.symm).symm
  | n + 1, h + 1, m, hm => by
    rcases m with _ | m'; · omega
    rw [dyckStack, dyckStack_eq_ballot n h m' (by omega),
      dyckStack_eq_ballot n (h + 2) (m' + 1) (by omega)]
    have hle1 : Nat.choose n (m' + 1) ≤ Nat.choose n m' := by
      by_cases hmn : m' ≤ n
      · have hle_half : n - m' ≤ m' + 1 := by omega
        have h1 := Nat.choose_succ_right_eq n m'
        nlinarith
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    have hle2 : Nat.choose n (m' + 2) ≤ Nat.choose n (m' + 1) := by
      by_cases hmn : m' + 1 ≤ n
      · have h1 := Nat.choose_succ_right_eq n (m' + 1)
        have : n - (m' + 1) ≤ m' + 2 := by omega
        nlinarith
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    have hp1 : (n + 1).choose (m' + 1) = n.choose m' + n.choose (m' + 1) :=
      Nat.choose_succ_succ n m'
    have hp2 : (n + 1).choose (m' + 2) = n.choose (m' + 1) + n.choose (m' + 2) :=
      Nat.choose_succ_succ n (m' + 1)
    have h12 := Nat.sub_add_cancel hle1
    have h23 := Nat.sub_add_cancel hle2
    exact (Nat.sub_eq_of_eq_add (by linarith)).symm

private lemma dyckStack_two_mul_zero (t : ℕ) :
    dyckStack (2 * t) 0 = catalanNum t ∧
    (t + 1) * catalanNum t = Nat.choose (2 * t) t := by
  have hb := dyckStack_eq_ballot (2 * t) 0 t (by omega)
  have hid := Nat.choose_succ_right_eq (2 * t) t
  rw [Nat.two_mul, Nat.add_sub_cancel] at hid
  rw [← Nat.two_mul] at hid
  have hmul : (t + 1) * dyckStack (2 * t) 0 = Nat.choose (2 * t) t := by
    have hle : Nat.choose (2 * t) (t + 1) ≤ Nat.choose (2 * t) t := by nlinarith
    rw [hb, Nat.mul_sub_left_distrib]
    exact Nat.sub_eq_of_eq_add (by linarith)
  have hcat : dyckStack (2 * t) 0 = catalanNum t := by
    unfold catalanNum
    rw [← hmul, Nat.mul_div_right _ (Nat.succ_pos t)]
  exact ⟨hcat, hcat ▸ hmul⟩

private lemma altStackCount_bounds (K : ℕ) :
    ∀ (n h m : ℕ), n + h = 2 * m →
      dyckStack n h * (K - 1) ^ m ≤ altStackCount K n h ∧
      altStackCount K n h ≤ dyckStack n h * K ^ m
  | 0, 0, 0, _ => by simp [altStackCount, dyckStack]
  | 0, h + 1, m, hm => by simp [altStackCount, dyckStack]
  | n + 1, 0, m, hm => by
    simpa [altStackCount, dyckStack] using altStackCount_bounds K n 1 m (by omega)
  | n + 1, 1, m, hm => by
    rcases m with _ | m'; · omega
    rcases altStackCount_bounds K n 0 m' (by omega) with ⟨l0, u0⟩
    rcases altStackCount_bounds K n 2 (m' + 1) (by omega) with ⟨l2, u2⟩
    simp only [altStackCount, dyckStack, Nat.add_mul]
    constructor
    · have : (K - 1) * (dyckStack n 0 * (K - 1) ^ m') ≤ K * altStackCount K n 0 :=
        (Nat.mul_le_mul_left (K - 1) l0).trans (Nat.mul_le_mul_right _ (Nat.sub_le K 1))
      have hrw : dyckStack n 0 * (K - 1) ^ (m' + 1) =
          (K - 1) * (dyckStack n 0 * (K - 1) ^ m') := by ring
      linarith
    · have : K * altStackCount K n 0 ≤ dyckStack n 0 * K ^ (m' + 1) := by
        rw [pow_succ', mul_left_comm (dyckStack n 0) K]
        exact Nat.mul_le_mul_left K u0
      linarith
  | n + 1, h + 2, m, hm => by
    rcases m with _ | m'; · omega
    rcases altStackCount_bounds K n (h + 1) m' (by omega) with ⟨l1, u1⟩
    rcases altStackCount_bounds K n (h + 3) (m' + 1) (by omega) with ⟨l3, u3⟩
    simp only [altStackCount, dyckStack, Nat.add_mul]
    constructor
    · have : dyckStack n (h + 1) * (K - 1) ^ (m' + 1) ≤ (K - 1) * altStackCount K n (h + 1) := by
        rw [pow_succ', ← mul_assoc, mul_comm _ (K - 1), mul_assoc]
        exact Nat.mul_le_mul_left (K - 1) l1
      linarith
    · have : (K - 1) * altStackCount K n (h + 1) ≤ dyckStack n (h + 1) * K ^ (m' + 1) := by
        calc (K - 1) * altStackCount K n (h + 1)
            ≤ K * (dyckStack n (h + 1) * K ^ m') := Nat.mul_le_mul (Nat.sub_le K 1) u1
          _ = dyckStack n (h + 1) * K ^ (m' + 1) := by rw [pow_succ']; ring
      linarith

/-- Exact `K = 2` binomial identity `altStackCount 2 (2 * t) 0 = choose(2 * t, t)`. -/
private lemma altStackCount_two :
    ∀ (n h m : ℕ), n + h = 2 * m →
      altStackCount 2 n h = (if h = 0 then 1 else 2) * Nat.choose n m
  | 0, 0, 0, _ => by simp [altStackCount]
  | 0, h + 1, m, hm => by
    simp [altStackCount, Nat.choose_eq_zero_of_lt (show 0 < m by omega)]
  | n + 1, 0, m, hm => by
    rcases m with _ | m'; · omega
    rw [altStackCount, altStackCount_two n 1 (m' + 1) (by omega)]
    simp only [one_ne_zero, ↓reduceIte, one_mul]
    have hsym : Nat.choose n m' = Nat.choose n (m' + 1) := by
      rw [← Nat.choose_symm (show m' ≤ n by omega)]; congr 1; omega
    linarith [Nat.choose_succ_succ n m']
  | n + 1, 1, m, hm => by
    rcases m with _ | m'; · omega
    rw [altStackCount, altStackCount_two n 0 m' (by omega),
      altStackCount_two n 2 (m' + 1) (by omega)]
    simp only [one_ne_zero, ↓reduceIte, one_mul, Nat.add_one_ne_zero, Nat.choose_succ_succ]
    change 2 * n.choose m' + 2 * n.choose (m' + 1) = 2 * (n.choose m' + n.choose (m' + 1)); ring
  | n + 1, h + 2, m, hm => by
    rcases m with _ | m'; · omega
    rw [altStackCount, altStackCount_two n (h + 1) m' (by omega),
      altStackCount_two n (h + 3) (m' + 1) (by omega)]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, show 2 - 1 = 1 by rfl, one_mul,
      Nat.choose_succ_succ]; ring

/-- Central binomial upper bound `(2t + 1) * choose(2t, t)^2 ≤ 16^t` for all `t ≥ 0`. -/
private lemma centralBinom_sq_le (t : ℕ) :
    (2 * t + 1) * (Nat.choose (2 * t) t) ^ 2 ≤ 16 ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : (t + 1) * Nat.choose (2 * (t + 1)) (t + 1) =
        2 * (2 * t + 1) * Nat.choose (2 * t) t := by
      have h1 := Nat.add_one_mul_choose_eq (2 * t + 1) t
      have h2 := Nat.add_one_mul_choose_eq (2 * t) t
      have hsym : (2 * t + 1).choose t = (2 * t + 1).choose (t + 1) := by
        rw [← Nat.choose_symm (show t ≤ 2 * t + 1 by omega)]; congr 1; omega
      have h3 : (2 * (t + 1)).choose (t + 1) = 2 * (2 * t + 1).choose t := by
        have hp := Nat.choose_succ_succ (2 * t + 1) t
        rw [show 2 * (t + 1) = 2 * t + 1 + 1 by omega]; linarith
      rw [h3, hsym]; linarith
    have hsq : (t + 1) ^ 2 * ((2 * t + 3) * (Nat.choose (2 * (t + 1)) (t + 1)) ^ 2) ≤
        (t + 1) ^ 2 * (16 ^ (t + 1)) := by
      have h1 : (t + 1) ^ 2 * (Nat.choose (2 * (t + 1)) (t + 1)) ^ 2 =
          4 * (2 * t + 1) ^ 2 * (Nat.choose (2 * t) t) ^ 2 := by
        have := congrArg (fun x => x ^ 2) hstep; linarith
      have h2 : 4 * (2 * t + 3) * (2 * t + 1) ≤ 16 * (t + 1) ^ 2 := by nlinarith
      calc (t + 1) ^ 2 * ((2 * t + 3) * (Nat.choose (2 * (t + 1)) (t + 1)) ^ 2)
          = (2 * t + 3) * ((t + 1) ^ 2 * (Nat.choose (2 * (t + 1)) (t + 1)) ^ 2) := by ring
        _ = 4 * (2 * t + 3) * (2 * t + 1) * ((2 * t + 1) * (Nat.choose (2 * t) t) ^ 2) := by
            rw [h1]; ring
        _ ≤ (16 * (t + 1) ^ 2) * 16 ^ t := Nat.mul_le_mul h2 ih
        _ = (t + 1) ^ 2 * 16 ^ (t + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hsq (by positivity)

/-- Kesten harmonic-potential upper bound `altStackCount K (2 * t) 0 ≤ (4 * (K - 1)) ^ t` for all
`K ≥ 2` and `t ≥ 0`. -/
private lemma altStackCount_kesten {K : ℕ} (hK : 2 ≤ K) (t : ℕ) :
    altStackCount K (2 * t) 0 ≤ (4 * (K - 1)) ^ t := by
  set q : ℝ := ((K - 1 : ℕ) : ℝ)
  have hq_pos : 0 < q := by simp [q]; omega
  set s : ℝ := Real.sqrt q
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
  have hs_sq : s ^ 2 = q := Real.sq_sqrt hq_pos.le
  set r : ℝ := s⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hs_pos
  have hpot : ∀ n : ℕ,
      ∑ h ∈ Finset.range (n + 1), (altStackCount K n h : ℝ) * r ^ h ≤ (2 * s) ^ n := by
    have hvan : ∀ n h : ℕ, n < h → altStackCount K n h = 0 := by
      intro n
      induction n with
      | zero => intro h hh; rcases h with _ | h' <;> [omega; rfl]
      | succ n ihn =>
        intro h hh
        rcases h with _ | _ | h'
        · omega
        · omega
        · simp [altStackCount, ihn (h' + 1) (by omega), ihn (h' + 3) (by omega)]
    intro n
    induction n with
    | zero => simp [altStackCount]
    | succ n ihn =>
      have hterm : ∑ h ∈ Finset.range (n + 2), (altStackCount K (n + 1) h : ℝ) * r ^ h =
          ((K : ℝ) * r) * ((altStackCount K n 0 : ℝ) * r ^ 0) +
          ∑ m ∈ Finset.Icc 1 n, (r⁻¹ + q * r) * ((altStackCount K n m : ℝ) * r ^ m) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [altStackCount, pow_zero, mul_one, Nat.cast_add, Nat.cast_mul, q]
        -- Group by index `m` in `altStackCount K n m`
        have h1 : ∑ k ∈ Finset.range n,
            (((K - 1 : ℕ) : ℝ) * (altStackCount K n (k + 1) : ℝ) +
              (altStackCount K n (k + 3) : ℝ)) * r ^ (k + 2) =
            (∑ k ∈ Finset.range n, ((K - 1 : ℕ) : ℝ) * r *
              ((altStackCount K n (k + 1) : ℝ) * r ^ (k + 1))) +
            (∑ k ∈ Finset.range n, r⁻¹ *
              ((altStackCount K n (k + 3) : ℝ) * r ^ (k + 3))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hr0 : r ≠ 0 := hr_pos.ne'
          rw [pow_succ r (k + 1), pow_succ r (k + 2)]
          field_simp [hr0]; ring
        rw [h1]
        have hIcc : ∑ m ∈ Finset.Icc 1 n, (r⁻¹ + ((K - 1 : ℕ) : ℝ) * r) *
              ((altStackCount K n m : ℝ) * r ^ m) =
            (∑ k ∈ Finset.range n, r⁻¹ * ((altStackCount K n (k + 1) : ℝ) * r ^ (k + 1))) +
            (∑ k ∈ Finset.range n, ((K - 1 : ℕ) : ℝ) * r *
              ((altStackCount K n (k + 1) : ℝ) * r ^ (k + 1))) := by
          rw [← Finset.sum_add_distrib]
          refine (Finset.sum_nbij' (fun m => m - 1) (fun k => k + 1)
            (fun m hm => by have := Finset.mem_Icc.mp hm; simp; omega)
            (fun k hk => by have := Finset.mem_range.mp hk; rw [Finset.mem_Icc]; omega)
            (fun m hm => by have := Finset.mem_Icc.mp hm; omega)
            (fun k _ => by omega)
            (fun m hm => ?_))
          have hm1 : m - 1 + 1 = m := by have := Finset.mem_Icc.mp hm; omega
          rw [hm1]; ring
        rw [hIcc]
        -- Match the `r⁻¹` sum: `alt(n,1) + alt(n,2)*r + ∑_{k<n} r⁻¹ alt(n,k+3) r^{k+3}`
        have hr0 : r ≠ 0 := hr_pos.ne'
        have hr_sum : (altStackCount K n 1 : ℝ) + (altStackCount K n 2 : ℝ) * r +
            ∑ k ∈ Finset.range n, r⁻¹ * ((altStackCount K n (k + 3) : ℝ) * r ^ (k + 3)) =
            ∑ k ∈ Finset.range n, r⁻¹ * ((altStackCount K n (k + 1) : ℝ) * r ^ (k + 1)) := by
          rcases n with _ | _ | n'
          · simp [hvan 0 1 (by omega), hvan 0 2 (by omega)]
          · simp only [Finset.sum_range_one, zero_add, hvan 1 2 (by omega), hvan 1 3 (by omega),
              Nat.cast_zero, zero_mul, mul_zero, add_zero, pow_one]
            field_simp [hr0]
          · have hsh : ∀ m : ℕ,
                ∑ k ∈ Finset.range m,
                  r⁻¹ * ((altStackCount K (n' + 2) (k + 3) : ℝ) * r ^ (k + 3)) =
                (∑ k ∈ Finset.range (m + 2),
                  r⁻¹ * ((altStackCount K (n' + 2) (k + 1) : ℝ) * r ^ (k + 1))) -
                ((altStackCount K (n' + 2) 1 : ℝ) + (altStackCount K (n' + 2) 2 : ℝ) * r) := by
              intro m; induction m with
              | zero =>
                simp only [Finset.sum_range_zero, Finset.sum_range_succ, zero_add, pow_one]
                field_simp [hr0]; ring
              | succ m ihm =>
                rw [Finset.sum_range_succ, ihm, Finset.sum_range_succ _ (m + 2)]; ring
            have hhi := hsh (n' + 2)
            rw [Finset.sum_range_succ _ (n' + 3), Finset.sum_range_succ _ (n' + 2),
              hvan (n' + 2) (n' + 3) (by omega), hvan (n' + 2) (n' + 4) (by omega)] at hhi
            simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero] at hhi
            linarith
        linarith
      rw [hterm]
      have hcoef1 : r⁻¹ + q * r = 2 * s := by
        simp only [r, inv_inv]
        have hs0 : s ≠ 0 := hs_pos.ne'
        field_simp [hs0]; linarith [hs_sq]
      have hcoef0 : (K : ℝ) * r ≤ 2 * s := by
        have hK2 : (K : ℝ) ≤ 2 * q := by
          simp only [q, Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one]
          have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          linarith
        calc (K : ℝ) * r ≤ (2 * q) * s⁻¹ := mul_le_mul_of_nonneg_right hK2 hr_pos.le
          _ = 2 * s := by rw [← hs_sq]; field_simp [hs_pos.ne']
      have hle : ((K : ℝ) * r) * ((altStackCount K n 0 : ℝ) * r ^ 0) +
          ∑ m ∈ Finset.Icc 1 n, (r⁻¹ + q * r) * ((altStackCount K n m : ℝ) * r ^ m) ≤
          (2 * s) * ∑ h ∈ Finset.range (n + 1), (altStackCount K n h : ℝ) * r ^ h := by
        rw [hcoef1, ← Finset.mul_sum, Finset.sum_range_succ', mul_add]
        have hIcc : ∑ m ∈ Finset.Icc 1 n, (altStackCount K n m : ℝ) * r ^ m =
            ∑ k ∈ Finset.range n, (altStackCount K n (k + 1) : ℝ) * r ^ (k + 1) := by
          have hbij : Finset.Icc 1 n = (Finset.range n).map
              ⟨fun k => k + 1, fun a b h => by dsimp only at h; omega⟩ := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
            refine ⟨fun ⟨h1, h2⟩ => ⟨m - 1, by omega, Nat.sub_add_cancel h1⟩, ?_⟩
            rintro ⟨k, hk, rfl⟩; exact ⟨Nat.le_add_left 1 k, Nat.succ_le_of_lt hk⟩
          rw [hbij, Finset.sum_map]; rfl
        rw [hIcc]
        have h0 : ((K : ℝ) * r) * ((altStackCount K n 0 : ℝ) * r ^ 0) ≤
            (2 * s) * ((altStackCount K n 0 : ℝ) * r ^ 0) :=
          mul_le_mul_of_nonneg_right hcoef0 (by positivity)
        linarith
      calc _ ≤ (2 * s) * ∑ h ∈ Finset.range (n + 1), (altStackCount K n h : ℝ) * r ^ h := hle
        _ ≤ (2 * s) * (2 * s) ^ n := mul_le_mul_of_nonneg_left ihn (by positivity)
        _ = (2 * s) ^ (n + 1) := by rw [pow_succ']
  have h0 : (altStackCount K (2 * t) 0 : ℝ) ≤ (2 * s) ^ (2 * t) := by
    have hle := Finset.single_le_sum
      (f := fun h => (altStackCount K (2 * t) h : ℝ) * r ^ h)
      (fun h _ => by positivity) (Finset.mem_range.mpr (Nat.succ_pos (2 * t)))
    simp only [pow_zero, mul_one] at hle
    exact hle.trans (hpot (2 * t))
  have hrhs : (2 * s) ^ (2 * t) = (((4 * (K - 1)) ^ t : ℕ) : ℝ) := by
    rw [pow_mul, mul_pow, hs_sq]
    norm_num [q]
  rw [hrhs] at h0
  exact_mod_cast h0

/-- **Theorem 2 (Sanov free subgroups of `SL₂(ℤ)`, weighted mod-`p` non-scalarity, and exact
Catalan/Kesten geometry of the universal free-group trivial-word locus `B_t(K)`).**
1. The matrices `sanovGen a ∈ SL₂(ℤ)` (`a ∈ ℕ`) freely generate a free subgroup of countably
   infinite rank in `Γ₀(2) ∩ Γ₁(4) ≤ SL₂(ℤ)`, satisfy the weighted entry bound
   `|W_{i,j}| ≤ 2K (1 + 8K)^{2t}` on all length-`2t` alternating words in `S_0, …, S_{K-1}`, and
   for every `p > 2K (1 + 8K)^{2t}` an alternating word is scalar mod `p` iff `(I, J) ∈ B_t(K)`.
2. For all `K ≥ 1` and `t ≥ 0`: `C_t (K - 1)^t ≤ |B_t(K)| ≤ C_t K^t` and `K^t ≤ |B_t(K)|`, with
   `(t + 1) C_t = choose(2t, t)`, exact small-`t` polynomials `|B_1(K)| = K`,
   `|B_2(K)| = 2K² - K`, `|B_3(K)| = 5K³ - 6K² + 2K`, and `lim_{K → ∞} |B_t(K)| / K^t = C_t`.
3. Exact `K = 2` central-binomial identity `|B_t(2)| = choose(2t, t)` with
   `(2t + 1) |B_t(2)|² ≤ 16^t`, Kesten bound `|B_t(K)| ≤ (4(K - 1))^t` for all `K ≥ 2`, and
   universal asymptotic sparsity `lim_{t → ∞} |B_t(K)| / K^{2t} = 0` for every fixed `K ≥ 2`. -/
theorem sanov_free_group_and_catalan_locus :
    (∀ a : ℕ, (sanovGen a).det = 1 ∧ sanovGen a * sanovGenInv a = 1) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ (t : ℕ) (I J : Fin t → Fin K),
      (∀ i j : Fin 2,
        |sanovWord (altWord t I J) i j| ≤ 2 * (K : ℤ) * (1 + 8 * (K : ℤ)) ^ (2 * t)) ∧
      (∀ p : ℕ, 2 * K * (1 + 8 * K) ^ (2 * t) < p →
        (IsScalarMat2 p (modpMat2 p (sanovWord (altWord t I J))) ↔
          (I, J) ∈ freeAltLocus K t))) ∧
    (∀ t : ℕ, (t + 1) * catalanNum t = Nat.choose (2 * t) t) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ t : ℕ,
      K ^ t ≤ (freeAltLocus K t).card ∧
      catalanNum t * (K - 1) ^ t ≤ (freeAltLocus K t).card ∧
      (freeAltLocus K t).card ≤ catalanNum t * K ^ t) ∧
    (∀ K : ℕ, 1 ≤ K →
      (freeAltLocus K 1).card = K ∧
      (freeAltLocus K 2).card + K = 2 * K ^ 2 ∧
      (freeAltLocus K 3).card + 6 * K ^ 2 = 5 * K ^ 3 + 2 * K) ∧
    (∀ t : ℕ, Filter.Tendsto
      (fun K : ℕ => ((freeAltLocus K t).card : ℝ) / (K : ℝ) ^ t)
      Filter.atTop (nhds (catalanNum t : ℝ))) ∧
    (∀ t : ℕ, (freeAltLocus 2 t).card = Nat.choose (2 * t) t ∧
      (2 * t + 1) * (freeAltLocus 2 t).card ^ 2 ≤ 16 ^ t) ∧
    (∀ {K : ℕ}, 2 ≤ K → ∀ t : ℕ, (freeAltLocus K t).card ≤ (4 * (K - 1)) ^ t) ∧
    (∀ {K : ℕ}, 2 ≤ K → Filter.Tendsto
      (fun t : ℕ => ((freeAltLocus K t).card : ℝ) / (K : ℝ) ^ (2 * t))
      Filter.atTop (nhds 0)) := by
  refine ⟨fun a => ⟨sanovGen_det a, sanovGen_mul_inv a⟩, ?_, fun t => (dyckStack_two_mul_zero t).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK t I J
    have hlen : (altWord t I J).length = 2 * t := by
      simp [altWord, List.length_flatten, List.map_ofFn, Function.comp_def, mul_comm]
    refine ⟨fun i j => hlen ▸ sanovWord_entry_le hK (altWord t I J) i j, fun p hp => ?_⟩
    rw [sanovWord_modp_isScalar_iff hK _ (hlen.symm ▸ hp), freeAltLocus, Finset.mem_filter]
    simp
  · intro K hK t
    rw [card_freeAltLocus_eq hK t]
    rcases altStackCount_bounds K (2 * t) 0 t (by omega) with ⟨hl, hu⟩
    rw [(dyckStack_two_mul_zero t).1] at hl hu
    have hdiag : K ^ t ≤ (freeAltLocus K t).card := by
      have hsub : (Finset.univ.image fun I : Fin t → Fin K => (I, I)) ⊆ freeAltLocus K t := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨I, _, rfl⟩
        simp only [freeAltLocus, Finset.mem_filter, Finset.mem_univ, true_and]
        have hred_diag : ∀ (m : ℕ) (F : Fin m → Fin K), freeReduce (altWord m F F) = [] := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ihm =>
            intro F
            have hh : altWord (m + 1) F F =
                (F 0, false) :: (F 0, true) ::
                  altWord m (fun r => F r.succ) (fun r => F r.succ) := by
              simp [altWord, List.ofFn_succ]
            rw [hh, freeReduce, List.foldr_cons, List.foldr_cons]
            change freeStep (F 0, false) (freeStep (F 0, true) (freeReduce _)) = []
            rw [ihm]; simp [freeStep]
        exact hred_diag t I
      calc K ^ t = (Finset.univ : Finset (Fin t → Fin K)).card := by simp
        _ = (Finset.univ.image fun I : Fin t → Fin K => (I, I)).card :=
            (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1).symm
        _ ≤ (freeAltLocus K t).card := Finset.card_le_card hsub
    rw [card_freeAltLocus_eq hK t] at hdiag
    exact ⟨hdiag, hl, hu⟩
  · intro K hK
    simp only [card_freeAltLocus_eq hK]
    refine ⟨?_, ?_, ?_⟩
    · simp [altStackCount]
    · simp only [altStackCount, mul_one, mul_zero, add_zero]
      rcases K with _ | K'; · omega
      simp only [Nat.add_sub_cancel]; ring
    · simp only [altStackCount, mul_one, mul_zero, add_zero]
      rcases K with _ | K'; · omega
      simp only [Nat.add_sub_cancel]; ring
  · intro t
    have hlow : Filter.Tendsto
        (fun K : ℕ => (catalanNum t : ℝ) * (1 - (K : ℝ)⁻¹) ^ t)
        Filter.atTop (nhds (catalanNum t : ℝ)) := by
      have h1 : Filter.Tendsto (fun K : ℕ => 1 - (K : ℝ)⁻¹) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_inv_atTop_zero.comp (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge))
      simpa using (h1.pow t).const_mul (catalanNum t : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      rw [card_freeAltLocus_eq hK t]
      have hl : ((catalanNum t * (K - 1) ^ t : ℕ) : ℝ) ≤ (altStackCount K (2 * t) 0 : ℝ) := by
        exact_mod_cast (dyckStack_two_mul_zero t).1 ▸ (altStackCount_bounds K (2 * t) 0 t (by
          omega)).1
      rw [le_div_iff₀ (pow_pos hKR t), mul_assoc, ← mul_pow]
      have hsub : (1 - (K : ℝ)⁻¹) * (K : ℝ) = ((K - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hK, Nat.cast_one]; field_simp [hKR.ne']
      rw [hsub]; simpa using hl
    · filter_upwards [Filter.eventually_ge_atTop 1] with K hK
      have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      rw [card_freeAltLocus_eq hK t, div_le_iff₀ (pow_pos hKR t)]
      have hu := (dyckStack_two_mul_zero t).1 ▸ (altStackCount_bounds K (2 * t) 0 t (by omega)).2
      exact_mod_cast hu
  · intro t
    have hc : (freeAltLocus 2 t).card = Nat.choose (2 * t) t := by
      rw [card_freeAltLocus_eq (by omega) t, altStackCount_two (2 * t) 0 t (by omega)]; simp
    exact ⟨hc, hc ▸ centralBinom_sq_le t⟩
  · intro K hK t
    rw [card_freeAltLocus_eq (by omega) t]
    exact altStackCount_kesten hK t
  · intro K hK
    by_cases hK2 : K = 2
    · subst hK2
      have hsq_tend : Filter.Tendsto (fun t : ℕ => 1 / Real.sqrt (2 * (t : ℝ) + 1))
          Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun t : ℕ => 2 * (t : ℝ) + 1) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add
            ((Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge).const_mul_atTop (by norm_num))
              tendsto_const_nhds
        exact (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hlin)).congr (fun _ =>
          (one_div _).symm)
      refine squeeze_zero (fun t => by positivity) (fun t => ?_) hsq_tend
      have hc : (freeAltLocus 2 t).card = Nat.choose (2 * t) t := by
        rw [card_freeAltLocus_eq (by omega) t, altStackCount_two (2 * t) 0 t (by omega)]; simp
      have hcb : (2 * (t : ℝ) + 1) * ((freeAltLocus 2 t).card : ℝ) ^ 2 ≤ (16 : ℝ) ^ t := by
        rw [hc]; exact_mod_cast centralBinom_sq_le t
      have h2t : (((2 : ℕ) : ℝ) ^ (2 * t)) = (4 : ℝ) ^ t := by push_cast; rw [pow_mul]; norm_num
      rw [h2t, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity)), one_mul]
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm, ← pow_mul,
        show (4 : ℝ) ^ (t * 2) = (16 : ℝ) ^ t by rw [mul_comm, pow_mul]; norm_num]
      exact hcb
    · have hK3 : 3 ≤ K := by omega
      set θ : ℝ := 4 * ((K : ℝ) - 1) / (K : ℝ) ^ 2
      have hθ0 : 0 ≤ θ := by
        have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
        exact div_nonneg (by linarith) (by positivity)
      have hθ1 : θ < 1 := by
        have hKR : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
        rw [div_lt_one (by positivity)]
        have : 0 < ((K : ℝ) - 2) ^ 2 := sq_pos_of_pos (by linarith)
        nlinarith
      refine squeeze_zero (fun t => by positivity) (fun t => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1)
      have hk : ((freeAltLocus K t).card : ℝ) ≤ (4 * ((K : ℝ) - 1)) ^ t := by
        have := altStackCount_kesten hK t
        rw [← card_freeAltLocus_eq (by omega) t] at this
        have hcast : (((4 * (K - 1)) ^ t : ℕ) : ℝ) = (4 * ((K : ℝ) - 1)) ^ t := by
          rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
        exact hcast ▸ (by exact_mod_cast this)
      rw [pow_mul, show θ ^ t = (4 * ((K : ℝ) - 1)) ^ t / ((K : ℝ) ^ 2) ^ t from div_pow _ _ t]
      exact div_le_div_of_nonneg_right hk (by positivity)

/-! ### Section 4: Real orthogonal Steinberg pseudodesigns and the level-`1` dichotomy -/

/-- Real Householder orthonormal basis vectors `v_j ∈ 1^⊥ ⊂ ℝ^{d+1}` (`j : Fin d`, `d ≥ 1`):
`v_j(i) = δ_{i,j} - 1 / (s(s - 1))` for `i < d` and `v_j(d) = 1 / s`, where `s = √(d + 1)`. -/
noncomputable def householderBasis (d : ℕ) (j : Fin d) (x : Fin (d + 1)) : ℝ :=
  let s : ℝ := Real.sqrt ((d : ℝ) + 1)
  if x.1 < d then
    (if x.1 = j.1 then 1 else 0) - (s * (s - 1))⁻¹
  else
    s⁻¹

private lemma householderBasis_sum_zero {d : ℕ} (hd : 1 ≤ d) (j : Fin d) :
    ∑ x : Fin (d + 1), householderBasis d j x = 0 := by
  set s : ℝ := Real.sqrt ((d : ℝ) + 1)
  have hs2 : s ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs_gt : 1 < s := by
    have : (1 : ℝ) < (d : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_lt_sqrt (by norm_num) this
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  rw [Fin.sum_univ_castSucc]
  simp only [householderBasis, Fin.val_castSucc, Fin.is_lt, Fin.val_last, lt_self_iff_false,
    Fin.val_inj, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (1 : ℝ) - (d : ℝ) * (s * (s - 1))⁻¹ + s⁻¹ = 0
  have hd_eq : (d : ℝ) = (s - 1) * (s + 1) := by linarith [hs2]
  rw [hd_eq]; field_simp [hs0, hs1]; ring

private lemma householderBasis_orthonormal {d : ℕ} (hd : 1 ≤ d) (j k : Fin d) :
    ∑ x : Fin (d + 1), householderBasis d j x * householderBasis d k x =
      if j = k then 1 else 0 := by
  set s : ℝ := Real.sqrt ((d : ℝ) + 1)
  have hs2 : s ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs_gt : 1 < s := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  have hd_eq : (d : ℝ) = (s - 1) * (s + 1) := by linarith [hs2]
  set α : ℝ := (s * (s - 1))⁻¹
  rw [Fin.sum_univ_castSucc]
  simp only [householderBasis, Fin.val_castSucc, Fin.is_lt, Fin.val_last, lt_self_iff_false,
    Fin.val_inj]
  change (∑ i : Fin d, ((if i = j then (1 : ℝ) else 0) - α) *
      ((if i = k then (1 : ℝ) else 0) - α)) + s⁻¹ * s⁻¹ = if j = k then 1 else 0
  have hexp : ∀ i : Fin d,
      ((if i = j then (1 : ℝ) else 0) - α) * ((if i = k then (1 : ℝ) else 0) - α) =
      (if i = j then (if i = k then (1 : ℝ) else 0) else 0) -
      α * (if i = j then 1 else 0) - α * (if i = k then 1 else 0) + α ^ 2 := fun i => by
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  suffices htail : -2 * α + (d : ℝ) * α ^ 2 + s⁻¹ * s⁻¹ = 0 by linarith
  simp only [α, hd_eq]; field_simp [hs0, hs1]; ring

private lemma householderBasis_resolution {d : ℕ} (hd : 1 ≤ d) (x y : Fin (d + 1)) :
    ∑ j : Fin d, householderBasis d j x * householderBasis d j y =
      (if x = y then 1 else 0) - ((d : ℝ) + 1)⁻¹ := by
  set s : ℝ := Real.sqrt ((d : ℝ) + 1)
  have hs2 : s ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs_gt : 1 < s := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  have hd_eq : (d : ℝ) = (s - 1) * (s + 1) := by linarith [hs2]
  have hinv : ((d : ℝ) + 1)⁻¹ = (s ^ 2)⁻¹ := by rw [hs2]
  set α : ℝ := (s * (s - 1))⁻¹
  by_cases hx : x.1 < d <;> by_cases hy : y.1 < d
  · simp only [householderBasis, hx, hy, ↓reduceIte]
    have hiff : ∀ (z : Fin (d + 1)) (hz : z.1 < d) (j : Fin d), (z.1 = j.1) ↔ (j = ⟨z.1, hz⟩) :=
      fun z _ j => ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
    simp_rw [hiff x hx, hiff y hy]
    have : (x = y) ↔ ((⟨x.1, hx⟩ : Fin d) = ⟨y.1, hy⟩) :=
      ⟨fun h => by cases h; rfl, fun h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hexp : ∀ j : Fin d,
        ((if j = (⟨x.1, hx⟩ : Fin d) then (1 : ℝ) else 0) - α) *
        ((if j = ⟨y.1, hy⟩ then (1 : ℝ) else 0) - α) =
        (if j = ⟨x.1, hx⟩ then (if j = ⟨y.1, hy⟩ then (1 : ℝ) else 0) else 0) -
        α * (if j = ⟨x.1, hx⟩ then 1 else 0) - α * (if j = ⟨y.1, hy⟩ then 1 else 0) + α ^ 2 :=
      fun j => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => hexp j]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hinv]
    suffices hα : -2 * α + (d : ℝ) * α ^ 2 = -(s ^ 2)⁻¹ by
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]; linarith
      · have hxy' : ¬ ((⟨x.1, hx⟩ : Fin d) = ⟨y.1, hy⟩) := mt this.mpr hxy
        simp only [hxy, hxy', ↓reduceIte]; linarith
    simp only [α, hd_eq]; field_simp [hs0, hs1]; ring
  · have hxy : x ≠ y := fun h => hy (h ▸ hx)
    simp only [householderBasis, hx, hy, hxy, ↓reduceIte, zero_sub, hinv, ← Finset.sum_mul]
    have hiff : ∀ j : Fin d, (x.1 = j.1) ↔ (j = ⟨x.1, hx⟩) := fun j =>
      ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
    simp_rw [hiff]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs_eq : Real.sqrt ((d : ℝ) + 1) = s := rfl
    rw [hs_eq, hd_eq]
    field_simp [hs0, hs1]; ring
  · have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
    simp only [householderBasis, hx, hy, hxy, ↓reduceIte, zero_sub, hinv, ← Finset.mul_sum]
    have hiff : ∀ j : Fin d, (y.1 = j.1) ↔ (j = ⟨y.1, hy⟩) := fun j =>
      ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
    simp_rw [hiff]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hs_eq : Real.sqrt ((d : ℝ) + 1) = s := rfl
    rw [hs_eq, hd_eq]
    field_simp [hs0, hs1]; ring
  · have hxy : x = y := Fin.ext (by omega)
    simp only [householderBasis, hy, hxy, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hinv]
    change (d : ℝ) * (s⁻¹ * s⁻¹) = 1 - (s ^ 2)⁻¹
    rw [hd_eq]; field_simp [hs0]; ring

/-- Standard `d`-dimensional real orthogonal representation of `Equiv.Perm (Fin (d + 1))` on the
zero-sum hyperplane `1^⊥ ⊂ ℝ^{d+1}`, expressed in the Householder orthonormal basis. -/
noncomputable def stdPermReal (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k => ∑ x : Fin (d + 1), householderBasis d j (σ x) * householderBasis d k x

/-- Complexification of `stdPermReal d σ` as a `d × d` complex matrix (entrywise real orthogonal).
-/
noncomputable def stdPermMatrix (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    Matrix (Fin d) (Fin d) ℂ :=
  (stdPermReal d σ).map (algebraMap ℝ ℂ)

private lemma stdPermReal_one {d : ℕ} (hd : 1 ≤ d) : stdPermReal d 1 = 1 := by
  ext j k; simp [stdPermReal, householderBasis_orthonormal hd, Matrix.one_apply]

private lemma stdPermReal_transpose (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    (stdPermReal d σ).transpose = stdPermReal d σ⁻¹ := by
  ext j k
  simp only [Matrix.transpose_apply, stdPermReal, Matrix.of_apply]
  refine (Equiv.sum_comp σ⁻¹
    (fun x => householderBasis d k (σ x) * householderBasis d j x)).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ => by simp [mul_comm]

private lemma stdPermReal_mul {d : ℕ} (hd : 1 ≤ d) (σ τ : Equiv.Perm (Fin (d + 1))) :
    stdPermReal d σ * stdPermReal d τ = stdPermReal d (σ * τ) := by
  ext j k
  simp only [Matrix.mul_apply, stdPermReal, Matrix.of_apply, Equiv.Perm.mul_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∑ x : Fin (d + 1), ∑ l : Fin d, ∑ y : Fin (d + 1),
        householderBasis d j (σ x) * householderBasis d l x *
          (householderBasis d l (τ y) * householderBasis d k y) =
      ∑ x : Fin (d + 1), ∑ y : Fin (d + 1),
        householderBasis d j (σ x) * householderBasis d k y *
          (∑ l : Fin d, householderBasis d l x * householderBasis d l (τ y)) :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  rw [h1]
  simp_rw [householderBasis_resolution hd, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hdiag : ∑ y : Fin (d + 1), ∑ x : Fin (d + 1),
      householderBasis d j (σ x) * householderBasis d k y * (if x = τ y then (1 : ℝ) else 0) =
      ∑ y : Fin (d + 1), householderBasis d j (σ (τ y)) * householderBasis d k y :=
    Finset.sum_congr rfl fun y _ => by simp
  have hzero : ∑ x : Fin (d + 1), ∑ y : Fin (d + 1),
      householderBasis d j (σ x) * householderBasis d k y * ((d : ℝ) + 1)⁻¹ = 0 := by
    have : ∀ x : Fin (d + 1), ∑ y : Fin (d + 1),
        householderBasis d j (σ x) * householderBasis d k y * ((d : ℝ) + 1)⁻¹ =
        householderBasis d j (σ x) * ((d : ℝ) + 1)⁻¹ *
          ∑ y : Fin (d + 1), householderBasis d k y := fun x => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
    simp [this, householderBasis_sum_zero hd]
  rw [hdiag, hzero, sub_zero]

private lemma stdPermReal_trace {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (d + 1))) :
    (stdPermReal d σ).trace =
      ((Finset.univ.filter fun x : Fin (d + 1) => σ x = x).card : ℝ) - 1 := by
  simp only [Matrix.trace, Matrix.diag, stdPermReal, Matrix.of_apply]
  rw [Finset.sum_comm]
  simp_rw [householderBasis_resolution hd, Finset.sum_sub_distrib]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
  have : ((d : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_inv_cancel₀ this]

/-- Real orthogonal `d × d` matrices as a predicate on `Matrix (Fin d) (Fin d) ℂ`: entrywise real
(`star (O i j) = O i j`) and `O * Oᵀ = 1` (equivalently `O ∈ U(d)`). -/
def IsRealOrthogonalMatrix {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin d, star (O i j) = O i j) ∧ O * O.transpose = 1

private lemma isRealOrthogonal_stdPerm {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (d + 1))) :
    IsRealOrthogonalMatrix (stdPermMatrix d σ) ∧
    stdPermMatrix d σ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hreal : ∀ i j : Fin d, star (stdPermMatrix d σ i j) = stdPermMatrix d σ i j :=
    fun i j => by simp [stdPermMatrix]
  have hst : star (stdPermMatrix d σ) = stdPermMatrix d σ⁻¹ := by
    ext i j
    rw [Matrix.star_apply, hreal, stdPermMatrix, Matrix.map_apply,
      ← Matrix.transpose_apply (stdPermReal d σ), stdPermReal_transpose]; rfl
  have hmul : ∀ τ₁ τ₂, stdPermMatrix d τ₁ * stdPermMatrix d τ₂ = stdPermMatrix d (τ₁ * τ₂) :=
    fun τ₁ τ₂ => by
      rw [stdPermMatrix, stdPermMatrix, stdPermMatrix, ← stdPermReal_mul hd]
      exact ((Complex.ofRealHom : ℝ →+* ℂ).mapMatrix.map_mul _ _).symm
  have hone : stdPermMatrix d 1 = 1 := by
    ext i j; simp [stdPermMatrix, stdPermReal_one hd, Matrix.one_apply, apply_ite Complex.ofReal]
  have htr : (stdPermMatrix d σ).transpose = star (stdPermMatrix d σ) := by
    ext i j; simp [Matrix.star_apply, hreal]
  refine ⟨⟨hreal, by rw [htr, hst, hmul, mul_inv_cancel, hone]⟩, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff']
  rw [hst, hmul, inv_mul_cancel, hone]

/-- Unitary group element attached to `σ ∈ Perm (Fin (d + 1))` for `d ≥ 1` (identity for `d = 0`).
-/
noncomputable def stdPermUnitary (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  @dite _ (1 ≤ d ∧ stdPermMatrix d σ ∈ Matrix.unitaryGroup (Fin d) ℂ) (Classical.propDecidable _)
    (fun h => ⟨stdPermMatrix d σ, h.2⟩) (fun _ => 1)

private lemma stdPermUnitary_val {d : ℕ} (hd : 1 ≤ d) (σ : Equiv.Perm (Fin (d + 1))) :
    (stdPermUnitary d σ).1 = stdPermMatrix d σ := by
  have h : 1 ≤ d ∧ stdPermMatrix d σ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    ⟨hd, (isRealOrthogonal_stdPerm hd σ).2⟩
  exact congrArg Subtype.val (@dif_pos (1 ≤ d ∧ stdPermMatrix d σ ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (Classical.propDecidable _) h _ _ _)

/-- Fractional linear (Möbius) action of `g ∈ GL₂(𝔽_p)` on the projective line
`ℙ¹(𝔽_p) = Option (ZMod p)` (`none` represents `∞ = [1 : 0]`, `some z` represents `[z : 1]`). -/
noncomputable def mobiusFun (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Option (ZMod p) → Option (ZMod p)
  | none => if g 1 0 = 0 then none else some (g 0 0 * (g 1 0)⁻¹)
  | some z =>
      if g 1 0 * z + g 1 1 = 0 then none
      else some ((g 0 0 * z + g 0 1) * (g 1 0 * z + g 1 1)⁻¹)

private lemma mobiusFun_comp (p : ℕ) [Fact p.Prime]
    {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (_hg : g.det ≠ 0) (hh : h.det ≠ 0)
    (x : Option (ZMod p)) :
    mobiusFun p g (mobiusFun p h x) = mobiusFun p (g * h) x := by
  -- Homogeneous representative `rep x : Fin 2 → ZMod p` and projection `proj v`
  let rep : Option (ZMod p) → (Fin 2 → ZMod p)
    | none => ![1, 0]
    | some z => ![z, 1]
  let proj : (Fin 2 → ZMod p) → Option (ZMod p) :=
    fun v => if v 1 = 0 then none else some (v 0 * (v 1)⁻¹)
  have hproj_smul : ∀ (c : ZMod p), c ≠ 0 → ∀ v : Fin 2 → ZMod p,
      proj (c • v) = proj v := fun c hc v => by
    simp only [proj, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
    split_ifs with hv
    · rfl
    · congr 1; field_simp [hc, hv]
  have hmob : ∀ (A : Matrix (Fin 2) (Fin 2) (ZMod p)) (y : Option (ZMod p)),
      mobiusFun p A y = proj (A.mulVec (rep y)) := fun A y => by
    cases y <;> simp [mobiusFun, proj, rep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hrep_proj : ∀ v : Fin 2 → ZMod p, v ≠ 0 →
      ∃ c : ZMod p, c ≠ 0 ∧ rep (proj v) = c • v := fun v hv => by
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := fun hv0 => hv (by ext i; fin_cases i <;> assumption)
      refine ⟨(v 0)⁻¹, inv_ne_zero hv0, ?_⟩
      ext i; fin_cases i <;> simp [proj, rep, hv1, inv_mul_cancel₀ hv0]
    · refine ⟨(v 1)⁻¹, inv_ne_zero hv1, ?_⟩
      ext i; fin_cases i <;> simp [proj, rep, hv1, mul_comm]
  have hrep_ne : rep x ≠ 0 := by
    cases x <;> intro hc
    · exact one_ne_zero (congrFun hc 0)
    · exact one_ne_zero (congrFun hc 1)
  have hhv_ne : h.mulVec (rep x) ≠ 0 := fun hc => by
    rw [Matrix.det_fin_two] at hh
    have h0 : h 0 0 * rep x 0 + h 0 1 * rep x 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 0
    have h1 : h 1 0 * rep x 0 + h 1 1 * rep x 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hc 1
    apply hrep_ne; ext i; fin_cases i
    · refine mul_left_cancel₀ hh ?_
      change (h 0 0 * h 1 1 - h 0 1 * h 1 0) * rep x 0 = (h 0 0 * h 1 1 - h 0 1 * h 1 0) * 0
      linear_combination h 1 1 * h0 - h 0 1 * h1
    · refine mul_left_cancel₀ hh ?_
      change (h 0 0 * h 1 1 - h 0 1 * h 1 0) * rep x 1 = (h 0 0 * h 1 1 - h 0 1 * h 1 0) * 0
      linear_combination h 0 0 * h1 - h 1 0 * h0
  rcases hrep_proj (h.mulVec (rep x)) hhv_ne with ⟨c, hc, hcrep⟩
  rw [hmob h x, hmob g, hcrep, Matrix.mulVec_smul, hproj_smul c hc,
    Matrix.mulVec_mulVec, hmob (g * h) x]

private lemma mobiusFun_one (p : ℕ) [Fact p.Prime] (x : Option (ZMod p)) :
    mobiusFun p 1 x = x := by
  cases x <;> simp [mobiusFun, one_ne_zero]

private lemma mobiusFun_scalar (p : ℕ) [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0)
    (x : Option (ZMod p)) : mobiusFun p (c • 1) x = x := by
  cases x <;> simp [mobiusFun, hc, mul_right_comm c _ c⁻¹]

/-- Canonical enumeration `Option (ZMod p) ≃ Fin (p + 1)` (`some z ↦ z.val`, `none ↦ p`). -/
noncomputable def projLineEquiv (p : ℕ) [Fact p.Prime] : Option (ZMod p) ≃ Fin (p + 1) :=
  (Equiv.optionCongr (ZMod.finEquiv p).symm.toEquiv).trans (finSuccEquivLast (n := p)).symm

private noncomputable def gl2InvMat (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (g.det)⁻¹ • Matrix.of fun i j =>
    if i = 0 then (if j = 0 then g 1 1 else -g 0 1)
    else (if j = 0 then -g 1 0 else g 0 0)

private lemma gl2InvMat_mul_left (p : ℕ) [Fact p.Prime] {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g.det ≠ 0) : gl2InvMat p g * g = 1 := by
  have hadj : (Matrix.of fun i j : Fin 2 =>
      if i = 0 then (if j = 0 then g 1 1 else -g 0 1)
      else (if j = 0 then -g 1 0 else g 0 0)) * g = g.det • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  rw [gl2InvMat, smul_mul_assoc, hadj, smul_smul, inv_mul_cancel₀ hg, one_smul]

private lemma gl2InvMat_mul_right (p : ℕ) [Fact p.Prime] {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g.det ≠ 0) : g * gl2InvMat p g = 1 := by
  have hadj : g * (Matrix.of fun i j : Fin 2 =>
      if i = 0 then (if j = 0 then g 1 1 else -g 0 1)
      else (if j = 0 then -g 1 0 else g 0 0)) = g.det • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  rw [gl2InvMat, mul_smul_comm, hadj, smul_smul, inv_mul_cancel₀ hg, one_smul]

private lemma perm_fin_two (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  have h01 : π 0 = 0 ∨ π 0 = 1 := by
    have hlt := (π 0).2
    by_cases h : (π 0).1 = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (show (π 0).1 = 1 by omega))
  rcases h01 with h0 | h0
  · refine Or.inl (Equiv.ext fun i => ?_)
    have h1 : π 1 = 1 := by
      have hne : (π 1).1 ≠ 0 := fun h =>
        one_ne_zero (π.injective ((Fin.ext (h.trans (congrArg Fin.val h0.symm)))))
      have := (π 1).2; exact Fin.ext (by omega)
    fin_cases i
    · exact h0
    · exact h1
  · refine Or.inr (Equiv.ext fun i => ?_)
    have h1 : π 1 = 0 := by
      have hne : (π 1).1 ≠ 1 := fun h =>
        one_ne_zero (π.injective ((Fin.ext (h.trans (congrArg Fin.val h0.symm)))))
      have := (π 1).2; exact Fin.ext (by omega)
    fin_cases i; · exact h0.trans (Equiv.swap_apply_left 0 1).symm
    · exact h1.trans (Equiv.swap_apply_right 0 1).symm

private lemma mobiusFun_left_inv (p : ℕ) [Fact p.Prime] {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g.det ≠ 0) : Function.LeftInverse (mobiusFun p (gl2InvMat p g)) (mobiusFun p g) :=
  fun x => by
    have hprod : gl2InvMat p g * g = 1 := gl2InvMat_mul_left p hg
    have hdinv : (gl2InvMat p g).det ≠ 0 := fun h0 => by
      have := congrArg Matrix.det hprod; simp [Matrix.det_mul, h0] at this
    rw [mobiusFun_comp p hdinv hg, hprod, mobiusFun_one]

private lemma mobiusFun_right_inv (p : ℕ) [Fact p.Prime] {g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hg : g.det ≠ 0) : Function.RightInverse (mobiusFun p (gl2InvMat p g)) (mobiusFun p g) :=
  fun x => by
    have hprod : g * gl2InvMat p g = 1 := gl2InvMat_mul_right p hg
    have hdinv : (gl2InvMat p g).det ≠ 0 := fun h0 => by
      have := congrArg Matrix.det hprod; simp [Matrix.det_mul, h0] at this
    rw [mobiusFun_comp p hg hdinv, hprod, mobiusFun_one]

/-- Permutation of `Fin (p + 1)` induced by `g ∈ GL₂(𝔽_p)` via its Möbius action on `ℙ¹(𝔽_p)`. -/
noncomputable def mobiusPerm (p : ℕ) [Fact p.Prime] (g : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Equiv.Perm (Fin (p + 1)) :=
  @dite _ (Function.Bijective (mobiusFun p g)) (Classical.propDecidable _)
    (fun h => ((projLineEquiv p).symm.trans (Equiv.ofBijective (mobiusFun p g) h)).trans
      (projLineEquiv p))
    (fun _ => 1)

private lemma mobiusPerm_apply_of_det {p : ℕ} [Fact p.Prime]
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g.det ≠ 0) (i : Fin (p + 1)) :
    mobiusPerm p g i = projLineEquiv p (mobiusFun p g ((projLineEquiv p).symm i)) := by
  have hb : Function.Bijective (mobiusFun p g) :=
    ⟨(mobiusFun_left_inv p hg).injective, (mobiusFun_right_inv p hg).surjective⟩
  simp only [mobiusPerm, dif_pos hb, Equiv.trans_apply, Equiv.ofBijective_apply]

/-- Every non-scalar `g ∈ GL₂(𝔽_p)` fixes at most `2` points of `ℙ¹(𝔽_p)`, and fixes the whole
projective line iff `g` is scalar. -/
private lemma mobiusFun_fixed_card_le_two (p : ℕ) [Fact p.Prime]
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g.det ≠ 0) (hnsc : ¬ IsScalarMat2 p g) :
    (Finset.univ.filter fun x : Option (ZMod p) => mobiusFun p g x = x).card ≤ 2 := by
  by_cases h10 : g 1 0 = 0
  · -- Upper-triangular case: `none` is fixed, and `some z` is fixed iff `(g 0 0 - g 1 1) z = -g 0
    -- 1`
    have hg11 : g 1 1 ≠ 0 := fun h0 => hg (by rw [Matrix.det_fin_two, h10, h0]; ring)
    by_cases hdiag : g 0 0 = g 1 1
    · have h01 : g 0 1 ≠ 0 := fun h01 => hnsc ⟨g 0 0, by
        ext i j; fin_cases i <;> fin_cases j <;> simp [h10, h01, hdiag]⟩
      have hsub : (Finset.univ.filter fun x : Option (ZMod p) => mobiusFun p g x = x) ⊆ {none} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
        cases x with
        | none => rfl
        | some z =>
          simp only [mobiusFun, h10, zero_mul, zero_add, hg11, ↓reduceIte, Option.some.injEq] at hx
          have := congrArg (· * g 1 1) hx
          simp only [mul_assoc, inv_mul_cancel₀ hg11, mul_one, hdiag] at this
          exact absurd (by linear_combination this) h01
      exact (Finset.card_le_card hsub).trans (by simp)
    · let z₀ : ZMod p := -g 0 1 * (g 0 0 - g 1 1)⁻¹
      have hsub : (Finset.univ.filter fun x : Option (ZMod p) => mobiusFun p g x = x) ⊆
          {none, some z₀} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        cases x with
        | none => exact Or.inl rfl
        | some z =>
          right; congr 1
          simp only [mobiusFun, h10, zero_mul, zero_add, hg11, ↓reduceIte, Option.some.injEq] at hx
          have hmul := congrArg (· * g 1 1) hx
          simp only [mul_assoc, inv_mul_cancel₀ hg11, mul_one] at hmul
          have hne : g 0 0 - g 1 1 ≠ 0 := sub_ne_zero.mpr hdiag
          have hz : (g 0 0 - g 1 1) * z = -g 0 1 := by linear_combination hmul
          simp only [z₀]; rw [← hz, mul_comm (g 0 0 - g 1 1) z, mul_assoc,
            mul_inv_cancel₀ hne, mul_one]
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · -- Non-triangular case: `none` is not fixed; any fixed `some z` satisfies monic quadratic
    let b : ZMod p := (g 1 1 - g 0 0) * (g 1 0)⁻¹
    let c : ZMod p := -g 0 1 * (g 1 0)⁻¹
    set S := Finset.univ.filter fun x : Option (ZMod p) => mobiusFun p g x = x
    have hquad : ∀ x ∈ S, ∃ z : ZMod p, x = some z ∧ z ^ 2 + b * z + c = 0 := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      cases x with
      | none => simp [mobiusFun, h10] at hx
      | some z =>
        refine ⟨z, rfl, ?_⟩
        simp only [mobiusFun] at hx
        split_ifs at hx with hden
        simp only [Option.some.injEq] at hx
        have hmul := congrArg (· * (g 1 0 * z + g 1 1)) hx
        simp only [mul_assoc, inv_mul_cancel₀ hden, mul_one] at hmul
        have hq : g 1 0 * z ^ 2 + (g 1 1 - g 0 0) * z - g 0 1 = 0 := by
          linear_combination -hmul
        have hq' := congrArg (· * (g 1 0)⁻¹) hq
        simp only [b, c]; field_simp [h10] at hq' ⊢; linear_combination hq'
    by_cases hempty : S = ∅
    · simp [hempty]
    · rcases Finset.nonempty_iff_ne_empty.mpr hempty with ⟨x₁, hx₁⟩
      rcases hquad x₁ hx₁ with ⟨z₁, rfl, hz₁⟩
      let z₂ : ZMod p := -b - z₁
      have hsub : S ⊆ {some z₁, some z₂} := fun x hx => by
        rcases hquad x hx with ⟨z, rfl, hz⟩
        have hfac : (z - z₁) * (z - z₂) = 0 := by
          simp only [z₂]; linear_combination hz - hz₁
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (sub_eq_zero.mp h2)
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- The `p`-dimensional real orthogonal Steinberg representation `ρ_p : GL₂(𝔽_p) → O(p) ⊂ U(p)`
for a prime `p`, descending faithfully to `PGL₂(𝔽_p)`. -/
noncomputable def steinbergUnitary (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix.unitaryGroup (Fin p) ℂ :=
  stdPermUnitary p (mobiusPerm p g)

/-- The `K`-element real orthogonal Sanov-Steinberg pseudodesign ensemble in `O(p) ⊂ U(p)` given by
`U_a = ρ_p(S_a mod p)` for `a ∈ Fin K`. -/
noncomputable def sanovSteinbergEnsemble (p K : ℕ) [Fact p.Prime] :
    Fin K → Matrix.unitaryGroup (Fin p) ℂ :=
  fun a => steinbergUnitary p (modpMat2 p (sanovGen a.1))

private lemma mobiusPerm_mul (p : ℕ) [Fact p.Prime]
    {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    mobiusPerm p (g * h) = mobiusPerm p g * mobiusPerm p h := by
  have hgh : (g * h).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hg hh
  ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply, mobiusPerm_apply_of_det hgh,
    mobiusPerm_apply_of_det hg, mobiusPerm_apply_of_det hh, Equiv.symm_apply_apply,
    mobiusFun_comp p hg hh]

private lemma steinbergUnitary_mul (p : ℕ) [Fact p.Prime]
    {g h : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g.det ≠ 0) (hh : h.det ≠ 0) :
    (steinbergUnitary p (g * h)).1 = (steinbergUnitary p g).1 * (steinbergUnitary p h).1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  simp only [steinbergUnitary, stdPermUnitary_val hp1, mobiusPerm_mul p hg hh,
    stdPermMatrix, ← Matrix.map_mul, stdPermReal_mul hp1]

private lemma steinbergUnitary_star (p : ℕ) [Fact p.Prime]
    {g ginv : Matrix (Fin 2) (Fin 2) (ZMod p)} (hinv : ginv * g = 1) :
    star (steinbergUnitary p g).1 = (steinbergUnitary p ginv).1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hdet := congrArg Matrix.det hinv
  simp only [Matrix.det_mul, Matrix.det_one] at hdet
  have hg : g.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hgi : ginv.det ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hprod : (steinbergUnitary p ginv).1 * (steinbergUnitary p g).1 = 1 := by
    rw [← steinbergUnitary_mul p hgi hg, hinv]
    have h1 : mobiusPerm p 1 = 1 := by
      ext i; rw [mobiusPerm_apply_of_det (by simp : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0),
        mobiusFun_one, Equiv.apply_symm_apply]; rfl
    simp [steinbergUnitary, stdPermUnitary_val hp1, h1, stdPermMatrix, stdPermReal_one hp1]
  have hu := Matrix.mem_unitaryGroup_iff.mp (steinbergUnitary p g).2
  have h0 := congrArg ((steinbergUnitary p ginv).1 * ·) hu
  rwa [← mul_assoc, hprod, one_mul, mul_one] at h0

private lemma steinbergUnitary_trace_nonscalar (p : ℕ) [Fact p.Prime]
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g.det ≠ 0) (hnsc : ¬ IsScalarMat2 p g) :
    (steinbergUnitary p g).1.trace = -1 ∨ (steinbergUnitary p g).1.trace = 0 ∨
      (steinbergUnitary p g).1.trace = 1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have htr : (steinbergUnitary p g).1.trace =
      (((stdPermReal p (mobiusPerm p g)).trace : ℝ) : ℂ) := by
    simp [steinbergUnitary, stdPermUnitary_val hp1, stdPermMatrix, Matrix.trace, Matrix.diag]
  rw [htr, stdPermReal_trace hp1]
  have hcard : (Finset.univ.filter fun i : Fin (p + 1) => mobiusPerm p g i = i).card =
      (Finset.univ.filter fun x : Option (ZMod p) => mobiusFun p g x = x).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv (projLineEquiv p).symm fun i => ?_)
    rw [mobiusPerm_apply_of_det hg, ← Equiv.eq_symm_apply]
  rw [hcard]
  set c := (Finset.univ.filter fun x : Option (ZMod p) => mobiusFun p g x = x).card
  have hc : c ≤ 2 := mobiusFun_fixed_card_le_two p hg hnsc
  interval_cases c <;> norm_num

private lemma steinbergUnitary_eq_one_iff_scalar (p : ℕ) [Fact p.Prime]
    {g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hg : g.det ≠ 0) :
    steinbergUnitary p g = 1 ↔ IsScalarMat2 p g := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  constructor
  · intro h1
    by_contra hnsc
    have htr : (steinbergUnitary p g).1.trace = (p : ℂ) := by
      rw [h1]; simp
    have hcases := steinbergUnitary_trace_nonscalar p hg hnsc
    rw [htr] at hcases
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    rcases hcases with h | h | h <;>
      { have := congrArg Complex.re h; simp at this; linarith }
  · rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h0 => hg (by simp [h0])
    have hm : mobiusPerm p (c • 1) = 1 := by
      ext i; rw [mobiusPerm_apply_of_det hg, mobiusFun_scalar p hc, Equiv.apply_symm_apply]; rfl
    have hp1 : 1 ≤ p := by omega
    apply Subtype.ext
    simp [steinbergUnitary, stdPermUnitary_val hp1, hm, stdPermMatrix, stdPermReal_one hp1]

/-- Exact level-`2` Haar moment projection of the orthogonal Brauer Bell vector. -/
private theorem haarMomentOp_orthTwo {d : ℕ} (hd : 2 ≤ d) :
    haarMomentOp d 2
      (WithLp.toLp 2 fun q : TensorIdx d 2 =>
        if q.1 0 = q.1 1 ∧ q.2 0 = q.2 1 then (1 : ℂ) else 0) =
    (((d : ℂ) + 1)⁻¹) • (walledPermVec d 2 1 + walledPermVec d 2 (Equiv.swap 0 1)) := by
  let ξ₂ : TensorSpace d 2 := WithLp.toLp 2 fun q =>
    if q.1 0 = q.1 1 ∧ q.2 0 = q.2 1 then (1 : ℂ) else 0
  have hcard2 : (Finset.univ.filter fun I : Fin 2 → Fin d => I 0 = I 1).card = d := by
    rw [← Fintype.card_subtype]
    refine (Fintype.card_congr
      { toFun := fun a : Fin d => ⟨fun _ => a, rfl⟩
        invFun := fun f => f.1 0
        left_inv := fun _ => rfl
        right_inv := fun ⟨I, hI⟩ => by
          apply Subtype.ext; refine funext fun i => ?_; fin_cases i
          · rfl
          · exact hI }).symm.trans (Fintype.card_fin d)
  have hmem : haarMomentOp d 2 ξ₂ ∈ LinearMap.range (haarMomentOp d 2).toLinearMap := ⟨ξ₂, rfl⟩
  rw [(schur_weyl_haar_fixed_space hd).1, Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hperm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext π; simp [perm_fin_two π]
  have hne_sw : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h =>
    absurd (congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h) (by simp)
  rw [hperm2, Finset.sum_pair hne_sw] at hc
  rcases haarMomentOp_isOrthogonalProjection d 2 with ⟨hsa2, _, _, hf2, _⟩
  have hip : ∀ π : Equiv.Perm (Fin 2),
      (inner ℂ (walledPermVec d 2 π) (haarMomentOp d 2 ξ₂)) = (d : ℂ) := fun π => by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hsa2,
      (hf2 _).mpr (fun V => tensorPowerOp_walledPermVec V π)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec, ξ₂,
      Pi.star_apply, (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
      Fintype.sum_prod_type]
    have hinner : ∀ I : Fin 2 → Fin d,
        (∑ J : Fin 2 → Fin d, if J = I ∘ π then (if I 0 = I 1 ∧ J 0 = J 1 then (1 : ℂ) else 0)
          else 0) = if I 0 = I 1 then 1 else 0 := fun I => by
      rw [Finset.sum_ite_eq' Finset.univ (I ∘ π)]; simp only [Finset.mem_univ, ↓reduceIte]
      by_cases hI : I 0 = I 1
      · rcases perm_fin_two π with rfl | rfl <;> simp [hI]
      · simp [hI]
    rw [Finset.sum_congr rfl fun I _ => hinner I, ← Finset.sum_filter]
    simp [hcard2]
  have hw_ip : ∀ π₁ π₂ : Equiv.Perm (Fin 2),
      (inner ℂ (walledPermVec d 2 π₁) (walledPermVec d 2 π₂)) =
        if π₁ = π₂ then (d : ℂ) ^ 2 else (d : ℂ) := fun π₁ π₂ => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec, Pi.star_apply,
      (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases he : π₁ = π₂
    · subst he; simp [Fintype.card_fin]
    · rw [if_neg he]
      have hiff : ∀ I : Fin 2 → Fin d, (I ∘ π₁ = I ∘ π₂) ↔ I 0 = I 1 := fun I => by
        rcases perm_fin_two π₁ with rfl | rfl <;> rcases perm_fin_two π₂ with rfl | rfl
        · exact (he rfl).elim
        · exact ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i <;> simp [h]⟩
        · exact ⟨fun h => (congrFun h 0).symm, fun h => funext fun i => by fin_cases i <;> simp [h]⟩
        · exact (he rfl).elim
      rw [Finset.sum_congr rfl fun I _ => if_congr (hiff I) rfl rfl]
      simp [hcard2]
  have heq1 := hip 1
  have heq2 := hip (Equiv.swap 0 1)
  rw [← hc, inner_add_right, inner_smul_right, inner_smul_right,
    hw_ip 1 1, hw_ip 1 (Equiv.swap 0 1), if_pos rfl, if_neg hne_sw] at heq1
  rw [← hc, inner_add_right, inner_smul_right, inner_smul_right,
    hw_ip (Equiv.swap 0 1) 1, hw_ip (Equiv.swap 0 1) (Equiv.swap 0 1),
    if_neg hne_sw.symm, if_pos rfl] at heq2
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdm1 : (d : ℂ) - 1 ≠ 0 := fun h => by
    have : d = 1 := by exact_mod_cast sub_eq_zero.mp h
    omega
  have hdp1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show d + 1 ≠ 0 by omega)
  have hcsame : c 1 = c (Equiv.swap 0 1) :=
    mul_left_cancel₀ (mul_ne_zero hd0 hdm1) (by linear_combination heq1 - heq2)
  have hc1 : c 1 = ((d : ℂ) + 1)⁻¹ := by
    rw [← hcsame] at heq1
    apply mul_left_cancel₀ (mul_ne_zero hd0 hdp1)
    have h1 : (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) + 1)⁻¹ = (d : ℂ) := by
      rw [mul_assoc, mul_inv_cancel₀ hdp1, mul_one]
    linear_combination heq1 - h1
  rw [← hc, ← hcsame, hc1, ← smul_add]

/-- Universal exact operator-norm gap `‖momentOp t U - haarMomentOp d t‖ = 1` for every nonempty
real orthogonal family `U : Fin K → O(d) ⊂ U(d)` whenever `d ≥ 2` and `t ≥ 2`, witnessed by the
orthogonal Brauer tensor `ξ_O(d, t)` minus its Schur-Weyl projection. -/
theorem realOrthogonal_momentOp_gap_eq_one {d K t : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (ht : 2 ≤ t)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ)
    (horth : ∀ a : Fin K, IsRealOrthogonalMatrix (U a).1) :
    ‖momentOp t U - haarMomentOp d t‖ = 1 := by
  have hd_pos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  set M := momentOp t U
  set P := haarMomentOp d t
  rcases haarMomentOp_isOrthogonalProjection d t with ⟨hsa, hpid, habs, hfix, hmom⟩
  have hTP : ∀ a : Fin K, (tensorPowerOp t (U a).1) * P = P := fun a => (habs (U a)).1
  have hMP : M * P = P := (hmom hK U).1
  have hM_le : ‖M‖ ≤ 1 := by
    have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    simp only [M, momentOp]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    have h1 : ∀ a : Fin K, ‖tensorPowerOp t (U a).1‖ ≤ 1 := fun a =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [tensorPowerOp_norm_eq t (U a), one_mul]
    calc (K : ℝ)⁻¹ * ∑ a : Fin K, ‖tensorPowerOp t (U a).1‖
        ≤ (K : ℝ)⁻¹ * ∑ _a : Fin K, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h1 a) (by positivity)
      _ = 1 := by simp [inv_mul_cancel₀ hKR.ne']
  have h1mP_le : ∀ v : TensorSpace d t, ‖v - P v‖ ≤ ‖v‖ := fun v => by
    have horth_v : (inner ℂ (P v) (v - P v)) = 0 := by
      have hpp : (inner ℂ (P v) (P v)) = (inner ℂ (P v) v) := by
        rw [← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, hsa, ← clm_mul_apply, hpid]
      rw [inner_sub_right, hpp, sub_self]
    have hpyth : ‖v‖ ^ 2 = ‖P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
      have hsplit : v = P v + (v - P v) := by abel
      conv_lhs => rw [hsplit]
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P v) (v - P v) horth_v
      linarith
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖P v‖]) (norm_nonneg v)
  have hle : ‖M - P‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      have heq : (M - P) v = M (v - P v) := by
        rw [sub_apply, map_sub, ← clm_mul_apply, hMP]
      rw [heq, one_mul]
      exact ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _))).trans
        (by rw [one_mul]; exact h1mP_le v)
  -- Lower bound `1 ≤ ‖M - P‖`: construct nonzero `η = ξ - u` with `M η = η` and `P η = 0`
  let r0 : Fin t := ⟨0, by omega⟩
  let r1 : Fin t := ⟨1, by omega⟩
  have hr01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
  let OrthCond : TensorIdx d t → Prop := fun p =>
    p.1 r0 = p.1 r1 ∧ p.2 r0 = p.2 r1 ∧ ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r
  classical
  let ξ : TensorSpace d t := WithLp.toLp 2 fun p =>
    if OrthCond p then (1 : ℂ) else 0
  let u : TensorSpace d t := (((d : ℂ) + 1)⁻¹) •
    (walledPermVec d t 1 + walledPermVec d t (Equiv.swap r0 r1))
  let η : TensorSpace d t := ξ - u
  -- Every real orthogonal `O` fixes `ξ`
  have hO_fix : ∀ (O : Matrix (Fin d) (Fin d) ℂ), IsRealOrthogonalMatrix O →
      tensorPowerOp t O ξ = ξ := fun O ⟨hreal, hOOt⟩ => by
    have hrow : ∀ i₁ i₂ : Fin d, ∑ a : Fin d, O i₁ a * O i₂ a = if i₁ = i₂ then 1 else 0 :=
      fun i₁ i₂ => by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hOOt i₁) i₂
    ext p
    simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, tensorPowerMatrix, Matrix.of_apply, ξ, mul_ite, mul_one, mul_zero,
      hreal]
    -- Factor sum over `q = (I, J)` with `I r0 = I r1`, `J r0 = J r1`, and `I r = J r` for `r ≥ 2`
    let Srest := {r : Fin t // 2 ≤ r.1}
    let e : (Fin d × Fin d × (Srest → Fin d)) ≃ {q : TensorIdx d t // OrthCond q} :=
      { toFun := fun ⟨a, b, f⟩ =>
          ⟨(fun r => if hr : 2 ≤ r.1 then f ⟨r, hr⟩ else a,
            fun r => if hr : 2 ≤ r.1 then f ⟨r, hr⟩ else b),
           by refine ⟨by simp [r0, r1], by simp [r0, r1], fun r hr => by simp [hr]⟩⟩
        invFun := fun ⟨q, _⟩ => (q.1 r0, q.2 r0, fun r => q.1 r.1)
        left_inv := fun ⟨a, b, f⟩ => by
          ext; · simp [r0]
          · simp [r0]
          · rename_i r; simp [r.2]
        right_inv := fun ⟨⟨I, J⟩, hI, hJ, hrest⟩ => by
          apply Subtype.ext; apply Prod.ext <;> ext r <;> dsimp
          · split_ifs with hr; · rfl
            have h01r : r = r0 ∨ r = r1 := by
              have hle : r.1 < 2 := by simpa [Srest] using hr
              by_cases h0 : r.1 = 0
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext (show r.1 = 1 by omega))
            rcases h01r with rfl | rfl <;> [rfl; exact congrArg Fin.val (show I r0 = I r1 from hI)]
          · split_ifs with hr; · exact congrArg Fin.val (hrest r hr)
            have h01r : r = r0 ∨ r = r1 := by
              have hle : r.1 < 2 := by simpa [Srest] using hr
              by_cases h0 : r.1 = 0
              · exact Or.inl (Fin.ext h0)
              · exact Or.inr (Fin.ext (show r.1 = 1 by omega))
            rcases h01r with rfl | rfl <;>
              [rfl; exact congrArg Fin.val (show J r0 = J r1 from hJ)] }
    rw [← Finset.sum_filter, ← Finset.sum_attach (Finset.univ.filter fun q => OrthCond q)]
    let e' : (Fin d × Fin d × (Srest → Fin d)) ≃
        {q // q ∈ Finset.univ.filter fun q : TensorIdx d t => OrthCond q} :=
      e.trans (Equiv.subtypeEquivRight fun _ => by simp)
    rw [← Finset.univ_eq_attach, ← Equiv.sum_comp e']
    have hsplit_prod : ∀ (g : Fin t → ℂ),
        ∏ r : Fin t, g r = g r0 * g r1 * ∏ r : Srest, g r.1 := fun g => by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin t => r.1 < 2)]
      have hpair : (Finset.univ.filter fun r : Fin t => r.1 < 2) = {r0, r1} := by
        ext ⟨rv, hrv⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, r0, r1, Fin.ext_iff]; omega
      rw [hpair, Finset.prod_pair hr01]
      congr 1
      rw [← Finset.prod_subtype (Finset.univ.filter fun r : Fin t => ¬ r.1 < 2)
        (p := fun r : Fin t => 2 ≤ r.1) (fun r => by simp; omega)]
    have hterm : ∀ x : Fin d × Fin d × (Srest → Fin d),
        (∏ r : Fin t, O (p.1 r) ((e' x).1.1 r)) * (∏ r : Fin t, O (p.2 r) ((e' x).1.2 r)) =
        (O (p.1 r0) x.1 * O (p.1 r1) x.1) * (O (p.2 r0) x.2.1 * O (p.2 r1) x.2.1) *
          ∏ r : Srest, (O (p.1 r.1) (x.2.2 r) * O (p.2 r.1) (x.2.2 r)) := fun ⟨a, b, f⟩ => by
      rw [hsplit_prod, hsplit_prod, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      have ha0 : ¬ (2 ≤ r0.1) := by simp [r0]
      have ha1 : ¬ (2 ≤ r1.1) := by simp [r1]
      have hpr : (∏ r : Srest, O (p.1 r.1) ((e' (a, b, f)).1.1 r.1) *
            O (p.2 r.1) ((e' (a, b, f)).1.2 r.1)) =
          ∏ r : Srest, O (p.1 r.1) (f r) * O (p.2 r.1) (f r) :=
        Finset.prod_congr rfl fun r _ => by have hr2 : 2 ≤ r.1.1 := r.2; simp [e', e, hr2]
      rw [hpr]
      simp only [e', e, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe, Equiv.coe_fn_mk,
        ha0, ha1, ↓reduceDIte]
    rw [Finset.sum_congr rfl fun x _ => hterm x, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hpsO : (∑ f : Srest → Fin d,
          ∏ r : Srest, O (p.1 r.1) (f r) * O (p.2 r.1) (f r)) =
        ∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0 := by
      let gF : Srest → Fin d → ℂ := fun r c => O (p.1 r.1) c * O (p.2 r.1) c
      change (∑ f : Srest → Fin d, ∏ r : Srest, gF r (f r)) = _
      rw [← Fintype.prod_sum]
      exact Finset.prod_congr rfl fun r _ => hrow _ _
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [← Finset.mul_sum, hpsO]).trans ?_
    have hfacO : (∑ a : Fin d, ∑ b : Fin d,
          O (p.1 r0) a * O (p.1 r1) a * (O (p.2 r0) b * O (p.2 r1) b) *
            ∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0) =
        (∑ a : Fin d, O (p.1 r0) a * O (p.1 r1) a) *
          (∑ b : Fin d, O (p.2 r0) b * O (p.2 r1) b) *
          ∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hfacO, hrow, hrow]
    by_cases hc : OrthCond p
    · rcases hc with ⟨h1, h2, h3⟩
      have hp1 : (∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun r _ => if_pos (h3 r.1 r.2)
      have hc' : OrthCond p := ⟨h1, h2, h3⟩
      rw [if_pos h1, if_pos h2, hp1, if_pos hc']; ring
    · simp only [hc, ↓reduceIte]
      by_cases h1 : p.1 r0 = p.1 r1
      · by_cases h2 : p.2 r0 = p.2 r1
        · have : ∃ r : Srest, p.1 r.1 ≠ p.2 r.1 := by
            by_contra hall; simp only [not_exists, not_not] at hall
            exact hc ⟨h1, h2, fun r hr => hall ⟨r, hr⟩⟩
          rcases this with ⟨r, hr⟩
          simp only [h1, h2, ↓reduceIte, one_mul]
          exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)
        · simp [h1, h2]
      · simp [h1]
  have hMξ : M ξ = ξ := by
    have hKR : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [M, momentOp, hO_fix _ (horth _), inv_mul_cancel₀ hKR, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul]
  have hu_fix : P u = u := by
    have hw1 : P (walledPermVec d t 1) = walledPermVec d t 1 :=
      (hfix _).mpr fun V => tensorPowerOp_walledPermVec V 1
    have hw2 : P (walledPermVec d t (Equiv.swap r0 r1)) = walledPermVec d t (Equiv.swap r0 r1) :=
      (hfix _).mpr fun V => tensorPowerOp_walledPermVec V (Equiv.swap r0 r1)
    simp only [u, map_smul, map_add, hw1, hw2]
  have hMu : M u = u := by
    have h1 : ∀ a : Fin K, tensorPowerOp t (U a).1 u = u := fun a => by
      rw [← hu_fix, ← clm_mul_apply, hTP]
    have hKR : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [M, momentOp, h1, inv_mul_cancel₀ hKR, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hMη : M η = η := by simp [η, hMξ, hMu]
  -- Compute `P ξ = u` by reducing the `t = 2` slice via `schur_weyl_haar_fixed_space` and
  -- tensoring with fixed Bell pairs on `{r : Fin t // 2 ≤ r.1}`
  have hPξ : P ξ = u := by
    have hV_slice : ∀ V : Matrix.unitaryGroup (Fin d) ℂ, ∀ p : TensorIdx d t,
        (tensorPowerOp t V.1 ξ).ofLp p =
        (if ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r then (1 : ℂ) else 0) *
          ((∑ a : Fin d, V.1 (p.1 r0) a * V.1 (p.1 r1) a) *
           (∑ b : Fin d, star (V.1 (p.2 r0) b) * star (V.1 (p.2 r1) b))) := fun V p => by
      have hVV : ∀ i₁ i₂ : Fin d, ∑ c : Fin d, V.1 i₁ c * star (V.1 i₂ c) =
          if i₁ = i₂ then 1 else 0 := fun i₁ i₂ => by
        have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2) i₁) i₂
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, tensorPowerMatrix, Matrix.of_apply, ξ, mul_ite, mul_one,
        mul_zero]
      let Srest := {r : Fin t // 2 ≤ r.1}
      let e : (Fin d × Fin d × (Srest → Fin d)) ≃
          {q // q ∈ Finset.univ.filter fun q : TensorIdx d t => OrthCond q} :=
        { toFun := fun ⟨a, b, f⟩ =>
            ⟨(fun r => if hr : 2 ≤ r.1 then f ⟨r, hr⟩ else a,
              fun r => if hr : 2 ≤ r.1 then f ⟨r, hr⟩ else b),
             by simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrthCond]
                exact ⟨by simp [r0, r1], by simp [r0, r1], fun r hr => by simp [hr]⟩⟩
          invFun := fun ⟨q, _⟩ => (q.1 r0, q.2 r0, fun r => q.1 r.1)
          left_inv := fun ⟨a, b, f⟩ => by
            ext; · simp [r0]
            · simp [r0]
            · rename_i r; simp [r.2]
          right_inv := fun ⟨⟨I, J⟩, hmem⟩ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrthCond] at hmem
            rcases hmem with ⟨hI, hJ, hrest⟩
            apply Subtype.ext; apply Prod.ext <;> ext r <;> dsimp
            · split_ifs with hr; · rfl
              have hle : r.1 < 2 := by simpa [Srest] using hr
              by_cases h0 : r.1 = 0
              · exact congrArg (fun x => (I x).1) (Fin.ext h0.symm)
              · exact (congrArg Fin.val hI).trans
                  (congrArg (fun x => (I x).1) (Fin.ext (show 1 = r.1 by omega)))
            · split_ifs with hr; · exact congrArg Fin.val (hrest r hr)
              have hle : r.1 < 2 := by simpa [Srest] using hr
              by_cases h0 : r.1 = 0
              · exact congrArg (fun x => (J x).1) (Fin.ext h0.symm)
              · exact (congrArg Fin.val hJ).trans
                  (congrArg (fun x => (J x).1) (Fin.ext (show 1 = r.1 by omega))) }
      rw [← Finset.sum_filter, ← Finset.sum_attach, ← Finset.univ_eq_attach, ← Equiv.sum_comp e]
      have hsplit_prod : ∀ g : Fin t → ℂ,
          ∏ r : Fin t, g r = g r0 * g r1 * ∏ r : Srest, g r.1 := fun g => by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin t => r.1 < 2)]
        have hpair : (Finset.univ.filter fun r : Fin t => r.1 < 2) = {r0, r1} := by
          ext ⟨rv, hrv⟩; simp [r0, r1, Fin.ext_iff]; omega
        rw [hpair, Finset.prod_pair hr01]; congr 1
        rw [← Finset.prod_subtype (Finset.univ.filter fun r : Fin t => ¬ r.1 < 2)
          (p := fun r : Fin t => 2 ≤ r.1) (fun r => by simp; omega)]
      have hterm : ∀ x : Fin d × Fin d × (Srest → Fin d),
          (∏ r : Fin t, V.1 (p.1 r) ((e x).1.1 r)) *
            (∏ r : Fin t, star (V.1 (p.2 r) ((e x).1.2 r))) =
          (V.1 (p.1 r0) x.1 * V.1 (p.1 r1) x.1) *
            (star (V.1 (p.2 r0) x.2.1) * star (V.1 (p.2 r1) x.2.1)) *
            ∏ r : Srest, (V.1 (p.1 r.1) (x.2.2 r) * star (V.1 (p.2 r.1) (x.2.2 r))) :=
        fun ⟨a, b, f⟩ => by
          rw [hsplit_prod, hsplit_prod, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
          have hpr : (∏ r : Srest, V.1 (p.1 r.1) ((e (a, b, f)).1.1 r.1) *
                star (V.1 (p.2 r.1) ((e (a, b, f)).1.2 r.1))) =
              ∏ r : Srest, V.1 (p.1 r.1) (f r) * star (V.1 (p.2 r.1) (f r)) :=
            Finset.prod_congr rfl fun r _ => by have hr2 : 2 ≤ r.1.1 := r.2; simp [e, hr2]
          rw [hpr]
          simp only [e, Equiv.coe_fn_mk, show ¬ (2 ≤ r0.1) by simp [r0],
            show ¬ (2 ≤ r1.1) by simp [r1], ↓reduceDIte]
      rw [Finset.sum_congr rfl fun x _ => hterm x, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hpsV : (∑ f : Srest → Fin d,
            ∏ r : Srest, V.1 (p.1 r.1) (f r) * star (V.1 (p.2 r.1) (f r))) =
          ∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0 := by
        let gF : Srest → Fin d → ℂ := fun r c => V.1 (p.1 r.1) c * star (V.1 (p.2 r.1) c)
        change (∑ f : Srest → Fin d, ∏ r : Srest, gF r (f r)) = _
        rw [← Fintype.prod_sum]
        exact Finset.prod_congr rfl fun r _ => hVV _ _
      have hredV : (∑ a : Fin d, ∑ b : Fin d,
            ∑ f : Srest → Fin d, V.1 (p.1 r0) a * V.1 (p.1 r1) a *
              (star (V.1 (p.2 r0) b) * star (V.1 (p.2 r1) b)) *
              ∏ r : Srest, V.1 (p.1 r.1) (f r) * star (V.1 (p.2 r.1) (f r))) =
          (∑ a : Fin d, V.1 (p.1 r0) a * V.1 (p.1 r1) a) *
            (∑ b : Fin d, star (V.1 (p.2 r0) b) * star (V.1 (p.2 r1) b)) *
            ∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0 := by
        refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [← Finset.mul_sum, hpsV]).trans ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hredV]
      have hprod_if : (∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0) =
          if ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r then 1 else 0 := by
        by_cases h : ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r
        · rw [if_pos h]; exact Finset.prod_eq_one fun r _ => if_pos (h r.1 r.2)
        · rw [if_neg h]; simp only [not_forall] at h; rcases h with ⟨r, hr, hne⟩
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨r, hr⟩) (if_neg hne)
      rw [hprod_if]; ring
    -- Apply `t = 2` Schur-Weyl projection to `ξ₂ ∈ TensorSpace d 2`
    let ξ₂ : TensorSpace d 2 := WithLp.toLp 2 fun q =>
      if q.1 0 = q.1 1 ∧ q.2 0 = q.2 1 then (1 : ℂ) else 0
    let u₂ : TensorSpace d 2 := (((d : ℂ) + 1)⁻¹) •
      (walledPermVec d 2 1 + walledPermVec d 2 (Equiv.swap 0 1))
    have hP₂ : haarMomentOp d 2 ξ₂ = u₂ := haarMomentOp_orthTwo hd
    ext p
    let p₂ : TensorIdx d 2 := (fun i => if i = 0 then p.1 r0 else p.1 r1,
      fun i => if i = 0 then p.2 r0 else p.2 r1)
    have hV2 : ∀ V : Matrix.unitaryGroup (Fin d) ℂ,
        (tensorPowerOp 2 V.1 ξ₂).ofLp p₂ =
          (∑ a : Fin d, V.1 (p.1 r0) a * V.1 (p.1 r1) a) *
          (∑ b : Fin d, star (V.1 (p.2 r0) b) * star (V.1 (p.2 r1) b)) := fun V => by
      simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, tensorPowerMatrix,
        Matrix.of_apply, ξ₂, mul_ite, mul_one, mul_zero, Fin.prod_univ_two, p₂, Fin.isValue,
        ↓reduceIte, one_ne_zero, Fintype.sum_prod_type]
      have hsumI : ∀ X Y : Fin d → ℂ,
          (∑ I : Fin 2 → Fin d, if I 0 = I 1 then X (I 0) * Y (I 1) else 0) =
          ∑ a : Fin d, X a * Y a := fun X Y => by
        let he2 : (Fin d × Fin d) ≃ (Fin 2 → Fin d) :=
          { toFun := fun q i => if i = 0 then q.1 else q.2
            invFun := fun I => (I 0, I 1)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun I => funext fun i => by fin_cases i <;> rfl }
        rw [← Equiv.sum_comp he2, Fintype.sum_prod_type]
        simp [he2, Finset.sum_ite_eq]
      have hfac : (∑ I : Fin 2 → Fin d, ∑ J : Fin 2 → Fin d,
            if I 0 = I 1 ∧ J 0 = J 1 then
              V.1 (p.1 r0) (I 0) * V.1 (p.1 r1) (I 1) *
                (star (V.1 (p.2 r0) (J 0)) * star (V.1 (p.2 r1) (J 1))) else 0) =
          (∑ I : Fin 2 → Fin d, if I 0 = I 1 then V.1 (p.1 r0) (I 0) * V.1 (p.1 r1) (I 1) else 0) *
          (∑ J : Fin 2 → Fin d, if J 0 = J 1 then
            star (V.1 (p.2 r0) (J 0)) * star (V.1 (p.2 r1) (J 1)) else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hI : I 0 = I 1
        · simp only [hI, true_and, ↓reduceIte, Finset.mul_sum, mul_ite, mul_zero]
        · simp only [hI, false_and, ↓reduceIte, Finset.sum_const_zero, zero_mul]
      rw [hfac, hsumI (fun c => V.1 (p.1 r0) c) (fun c => V.1 (p.1 r1) c),
        hsumI (fun c => star (V.1 (p.2 r0) c)) (fun c => star (V.1 (p.2 r1) c))]
    let evCoord : ∀ (s : ℕ) (w : TensorSpace d s) (q : TensorIdx d s),
        (TensorSpace d s →L[ℂ] TensorSpace d s) →L[ℂ] ℂ := fun s w q =>
      (EuclideanSpace.proj q).comp (ContinuousLinearMap.apply ℂ (TensorSpace d s) w)
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    let _ : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
    let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := compactSpace_unitaryGroup d
    let μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
      MeasureTheory.Measure.haarMeasure ⊤
    have hint_t := (continuous_tensorPowerOp d t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := μ)
    have hint_2 := (continuous_tensorPowerOp d 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := μ)
    have hlhs : (P ξ).ofLp p = ∫ V, (tensorPowerOp t V.1 ξ).ofLp p ∂μ :=
      ((evCoord t ξ p).integral_comp_comm hint_t).symm
    have hlhs2 : (haarMomentOp d 2 ξ₂).ofLp p₂ = ∫ V, (tensorPowerOp 2 V.1 ξ₂).ofLp p₂ ∂μ :=
      ((evCoord 2 ξ₂ p₂).integral_comp_comm hint_2).symm
    simp_rw [hV_slice, ← hV2] at hlhs
    rw [hlhs, MeasureTheory.integral_const_mul, ← hlhs2, hP₂]
    -- Compare explicit coordinates of `u₂ p₂` and `u p`
    simp only [u, u₂, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, walledPermVec, p₂]
    have h1_iff : (p.2 = p.1 ∘ (1 : Equiv.Perm (Fin t))) ↔
        ((∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r) ∧
          ((fun i : Fin 2 => if i = 0 then p.2 r0 else p.2 r1) =
           (fun i : Fin 2 => if i = 0 then p.1 r0 else p.1 r1) ∘ (1 : Equiv.Perm (Fin 2)))) := by
      constructor
      · intro h; rw [h]; exact ⟨fun _ _ => rfl, rfl⟩
      · rintro ⟨hr, h01⟩
        refine funext fun r => ?_
        by_cases h2 : 2 ≤ r.1
        · exact (hr r h2).symm
        · by_cases h0 : r = r0
          · subst h0; simpa using congrFun h01 0
          · have h1 : r = r1 := Fin.ext (by simp [r0, r1, Fin.ext_iff] at h0 ⊢; omega)
            subst h1; simpa using congrFun h01 1
    have hsw_iff : (p.2 = p.1 ∘ Equiv.swap r0 r1) ↔
        ((∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r) ∧
          ((fun i : Fin 2 => if i = 0 then p.2 r0 else p.2 r1) =
           (fun i : Fin 2 => if i = 0 then p.1 r0 else p.1 r1) ∘ Equiv.swap 0 1)) := by
      constructor
      · intro h; rw [h]
        refine ⟨fun r h2 => ?_, ?_⟩
        · have hne0 : r ≠ r0 := by simp [r0, Fin.ext_iff]; omega
          have hne1 : r ≠ r1 := by simp [r1, Fin.ext_iff]; omega
          simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        · refine funext fun i => ?_; fin_cases i <;> simp
      · rintro ⟨hr, h01⟩
        refine funext fun r => ?_
        by_cases h2 : 2 ≤ r.1
        · have hne0 : r ≠ r0 := by simp [r0, Fin.ext_iff]; omega
          have hne1 : r ≠ r1 := by simp [r1, Fin.ext_iff]; omega
          change p.2 r = p.1 (Equiv.swap r0 r1 r)
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, hr r h2]
        · by_cases h0 : r = r0
          · subst h0; simpa [r0, r1] using congrFun h01 0
          · have h1 : r = r1 := Fin.ext (by simp [r0, r1, Fin.ext_iff] at h0 ⊢; omega)
            subst h1; simpa [r0, r1, hr01.symm] using congrFun h01 1
    have h1_iff' : (p.2 = p.1) ↔
        ((∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r) ∧
          ((fun i : Fin 2 => if i = 0 then p.2 r0 else p.2 r1) =
           (fun i : Fin 2 => if i = 0 then p.1 r0 else p.1 r1))) := h1_iff
    simp only [Equiv.Perm.coe_one, Function.comp_id, h1_iff', hsw_iff]
    by_cases hrest : ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r
    · rw [if_pos hrest, one_mul]
      simp only [and_iff_right hrest]
      congr 1
    · simp only [hrest, false_and, ↓reduceIte, add_zero, mul_zero, zero_mul]
  have hMP_η : (M - P) η = η := by
    rw [sub_apply, hMη]
    have hPη : P η = 0 := by simp [η, hPξ, hu_fix]
    rw [hPη, sub_zero]
  -- Nonvanishing of `η`: evaluate at `p_wit` with `p_wit.1 = 0`, `p_wit.2 r0 = p_wit.2 r1 = 1`,
  -- `p_wit.2 r = 0` for `r ≥ 2`: `ξ p_wit = 1` and `u p_wit = 0`!
  have hη_ne : η ≠ 0 := by
    let a0 : Fin d := ⟨0, by omega⟩
    let a1 : Fin d := ⟨1, by omega⟩
    have ha01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
    let pw : TensorIdx d t := (fun _ => a0, fun r => if r.1 < 2 then a1 else a0)
    intro h0
    have hev := congrArg (fun w : TensorSpace d t => w.ofLp pw) h0
    have hξw : ξ.ofLp pw = 1 := by
      simp only [ξ, if_pos (show OrthCond pw from
        ⟨rfl, by simp [pw, r0, r1], fun r hr => by simp [pw, show ¬ r.1 < 2 by omega]⟩)]
    have huw : u.ofLp pw = 0 := by
      have h1 : pw.2 ≠ pw.1 ∘ (1 : Equiv.Perm (Fin t)) := fun h =>
        ha01.symm (by simpa [pw, r0] using congrFun h r0)
      have h2 : pw.2 ≠ pw.1 ∘ Equiv.swap r0 r1 := fun h =>
        ha01.symm (by simpa [pw, r0] using congrFun h r0)
      have h1' : pw.2 ≠ pw.1 := h1
      simp [u, walledPermVec, h1', h2]
    simp [η, hξw, huw] at hev
  have hge : 1 ≤ ‖M - P‖ := by
    have hpos : 0 < ‖η‖ := norm_pos_iff.mpr hη_ne
    have := (M - P).le_opNorm η
    rw [hMP_η] at this
    exact le_of_mul_le_mul_right (by simpa using this) hpos
  exact le_antisymm hle hge

private theorem pgl2_unreduced_perm_pseudodesign (p : ℕ) [Fact p.Prime] :
    ∃ (K : ℕ) (U : Fin K → Matrix.unitaryGroup (Fin (p + 1)) ℂ),
      K = p * (p ^ 2 - 1) ∧
      Function.Injective U ∧
      (∀ a b : Fin K, a ≠ b →
        ‖wordTrace 1 U (fun _ => a) (fun _ => b)‖ ≤ 2 / ((p : ℝ) + 1)) ∧
      ‖momentOp 1 U - haarMomentOp (p + 1) 1‖ = 1 := by
  have hp_prime : p.Prime := Fact.out
  let permMat : Equiv.Perm (Fin (p + 1)) → Matrix.unitaryGroup (Fin (p + 1)) ℂ := fun σ =>
    ⟨Matrix.of fun i j => if σ j = i then 1 else 0, by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]⟩
  let G := {g : Matrix (Fin 2) (Fin 2) (ZMod p) // g.det ≠ 0}
  let PGL_set : Finset (Equiv.Perm (Fin (p + 1))) :=
    Finset.univ.image fun g : G => mobiusPerm p g.1
  -- Count `|G| = (p² - 1)(p² - p)` and scalar kernel `p - 1`, giving `|PGL_set| = p(p² - 1)`
  have hcard_PGL : PGL_set.card = p * (p ^ 2 - 1) := by
    -- Each element of `PGL_set` has fiber of cardinality `p - 1` (nonzero scalars)
    have hfiber : ∀ σ ∈ PGL_set,
        (Finset.univ.filter fun g : G => mobiusPerm p g.1 = σ).card = p - 1 := fun σ hσ => by
      rcases Finset.mem_image.mp hσ with ⟨g₀, _, rfl⟩
      have hiff : ∀ g : G, mobiusPerm p g.1 = mobiusPerm p g₀.1 ↔
          ∃ c : (ZMod p)ˣ, g.1 = (c : ZMod p) • g₀.1 := fun g => by
        constructor
        · intro heq
          let g₀inv : Matrix (Fin 2) (Fin 2) (ZMod p) := gl2InvMat p g₀.1
          have hinv : g₀inv * g₀.1 = 1 := by
            exact gl2InvMat_mul_left p g₀.2
          have hgi : g₀inv.det ≠ 0 :=
            left_ne_zero_of_mul_eq_one (by simpa [Matrix.det_mul] using congrArg Matrix.det hinv)
          have hm1 : mobiusPerm p (g₀inv * g.1) = 1 := by
            rw [mobiusPerm_mul p hgi g.2, heq, ← mobiusPerm_mul p hgi g₀.2, hinv]
            ext i; rw [mobiusPerm_apply_of_det (by simp : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det
              ≠ 0), mobiusFun_one, Equiv.apply_symm_apply]; rfl
          have hdet' : (g₀inv * g.1).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hgi g.2
          have hsc : IsScalarMat2 p (g₀inv * g.1) := by
            by_contra hnsc
            have hle := mobiusFun_fixed_card_le_two p hdet' hnsc
            have hall : ∀ x : Option (ZMod p), mobiusFun p (g₀inv * g.1) x = x := fun x => by
              have := congrFun (congrArg DFunLike.coe hm1) (projLineEquiv p x)
              rw [mobiusPerm_apply_of_det hdet', Equiv.symm_apply_apply] at this
              exact (projLineEquiv p).injective this
            have hcard : (Finset.univ.filter fun x : Option (ZMod p) =>
                mobiusFun p (g₀inv * g.1) x = x).card = p + 1 := by
              simp [hall, Fintype.card_option, ZMod.card]
            have := hp_prime.two_le; omega
          rcases hsc with ⟨c, hc⟩
          have hc0 : c ≠ 0 := fun h0 => hdet' (by simp [hc, h0])
          refine ⟨Units.mk0 c hc0, ?_⟩
          have hginv2 : g₀.1 * g₀inv = 1 := gl2InvMat_mul_right p g₀.2
          have := congrArg (g₀.1 * ·) hc
          simpa [← mul_assoc, hginv2, Algebra.mul_smul_comm] using this
        · rintro ⟨c, hc⟩
          have hsc_det : ((c : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).det ≠ 0 := by
            simp [c.ne_zero]
          have hrew : g.1 = ((c : ZMod p) • 1) * g₀.1 := by simp [hc]
          rw [hrew, mobiusPerm_mul p hsc_det g₀.2]
          have hm : mobiusPerm p ((c : ZMod p) • 1) = 1 := by
            ext i; rw [mobiusPerm_apply_of_det hsc_det, mobiusFun_scalar p c.ne_zero,
              Equiv.apply_symm_apply]; rfl
          rw [hm, one_mul]
      have hbij_u : Function.Bijective (fun c : (ZMod p)ˣ =>
          (⟨⟨(c : ZMod p) • g₀.1, by
              rw [Matrix.det_smul, Fintype.card_fin]
              exact mul_ne_zero (pow_ne_zero 2 c.ne_zero) g₀.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ⟨c, rfl⟩⟩⟩ :
            {g : G // g ∈ Finset.univ.filter fun g : G => mobiusPerm p g.1 = mobiusPerm p g₀.1})) :=
              by
        refine ⟨fun c₁ c₂ he => Units.ext ?_, fun ⟨g, hg⟩ => ?_⟩
        · have hsm : (c₁ : ZMod p) • g₀.1 = (c₂ : ZMod p) • g₀.1 :=
            congrArg (fun x => x.1.1) he
          have hsm1 : ∀ c : (ZMod p)ˣ,
              ((c : ZMod p) • g₀.1 * gl2InvMat p g₀.1) 0 0 = (c : ZMod p) := fun c => by
            have h1 := congrFun (congrFun (gl2InvMat_mul_right p g₀.2) 0) 0
            simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
              ← Finset.mul_sum, Matrix.one_apply_eq] at h1 ⊢
            rw [h1, mul_one]
          have hmul := congrFun (congrFun (congrArg (· * gl2InvMat p g₀.1) hsm) 0) 0
          exact (hsm1 c₁).symm.trans (hmul.trans (hsm1 c₂))
        · rcases (hiff g).mp (Finset.mem_filter.mp hg).2 with ⟨c, hc⟩
          exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩
      rw [← Fintype.card_coe, ← Fintype.card_congr (Equiv.ofBijective _ hbij_u),
        ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
    have hcard_G : Fintype.card G = (p ^ 2 - 1) * (p ^ 2 - p) := by
      -- First row `v ≠ 0` has `p² - 1` choices; second row not in `𝔽_p · v` has `p² - p` choices
      let R1 := {v : Fin 2 → ZMod p // v ≠ 0}
      have hR1 : Fintype.card R1 = p ^ 2 - 1 := by
        have := Fintype.card_subtype_compl (fun v : Fin 2 → ZMod p => v = 0)
        change Fintype.card {v : Fin 2 → ZMod p // ¬ v = 0} = p ^ 2 - 1
        rw [this]; simp [ZMod.card]
      have hfib_row : ∀ v : R1,
          Fintype.card {w : Fin 2 → ZMod p // v.1 0 * w 1 - v.1 1 * w 0 ≠ 0} = p ^ 2 - p :=
        fun v => by
          have hcol : ∀ w : Fin 2 → ZMod p,
              v.1 0 * w 1 - v.1 1 * w 0 = 0 ↔ ∃ c : ZMod p, w = c • v.1 := fun w => by
            refine ⟨fun h => ?_, fun ⟨c, hc⟩ => by subst hc; simp; ring⟩
            by_cases hv0 : v.1 0 = 0
            · have hv1 : v.1 1 ≠ 0 := fun hv1 => v.2 (by ext i; fin_cases i <;> assumption)
              have hw0 : w 0 = 0 := by simpa [hv0, hv1] using h
              refine ⟨w 1 * (v.1 1)⁻¹, ?_⟩
              ext i; fin_cases i <;> simp [hv0, hw0, mul_assoc, inv_mul_cancel₀ hv1]
            · refine ⟨w 0 * (v.1 0)⁻¹, ?_⟩
              ext i; fin_cases i
              · simp [mul_assoc, inv_mul_cancel₀ hv0]
              · simp only [Pi.smul_apply, smul_eq_mul]
                apply mul_left_cancel₀ hv0
                have hrw : v.1 0 * (w 0 * (v.1 0)⁻¹ * v.1 1) = v.1 1 * w 0 := by
                  rw [← mul_assoc, ← mul_assoc, mul_comm (v.1 0) (w 0), mul_assoc (w 0),
                    mul_inv_cancel₀ hv0, mul_one, mul_comm]
                change v.1 0 * w 1 = v.1 0 * (w 0 * (v.1 0)⁻¹ * v.1 1)
                rw [hrw]; linear_combination h
          have hsub_c : Fintype.card {w : Fin 2 → ZMod p // v.1 0 * w 1 - v.1 1 * w 0 = 0} = p :=
            (Fintype.card_congr
              { toFun := fun c : ZMod p => ⟨c • v.1, (hcol _).mpr ⟨c, rfl⟩⟩
                invFun := fun w => ((hcol w.1).mp w.2).choose
                left_inv := fun c => by
                  have hs := ((hcol (c • v.1)).mp ((hcol _).mpr ⟨c, rfl⟩)).choose_spec
                  by_cases hv0 : v.1 0 = 0
                  · have hv1 : v.1 1 ≠ 0 := fun hv1 => v.2 (by ext i; fin_cases i <;> assumption)
                    exact mul_right_cancel₀ hv1 (by simpa using (congrFun hs 1).symm)
                  · exact mul_right_cancel₀ hv0 (by simpa using (congrFun hs 0).symm)
                right_inv := fun ⟨w, hw⟩ => Subtype.ext ((hcol w).mp hw).choose_spec.symm
              }).symm.trans (ZMod.card p)
          have hc := Fintype.card_subtype_compl
            (fun w : Fin 2 → ZMod p => v.1 0 * w 1 - v.1 1 * w 0 = 0)
          change Fintype.card {w : Fin 2 → ZMod p // ¬ (v.1 0 * w 1 - v.1 1 * w 0 = 0)} = _
          rw [hc, hsub_c]; simp [ZMod.card]
      let eG : G ≃ Σ v : R1, {w : Fin 2 → ZMod p // v.1 0 * w 1 - v.1 1 * w 0 ≠ 0} :=
        { toFun := fun g =>
            ⟨⟨fun j => g.1 0 j, fun h0 => g.2 (by
              rw [Matrix.det_fin_two, congrFun h0 0, congrFun h0 1]; simp)⟩,
             ⟨fun j => g.1 1 j, by simpa [Matrix.det_fin_two] using g.2⟩⟩
          invFun := fun ⟨v, w⟩ =>
            ⟨Matrix.of fun i j => if i = 0 then v.1 j else w.1 j,
             by simpa [Matrix.det_fin_two] using w.2⟩
          left_inv := fun ⟨g, _⟩ => by apply Subtype.ext; ext i j; fin_cases i <;> rfl
          right_inv := fun ⟨⟨v, _⟩, ⟨w, _⟩⟩ => by ext j <;> rfl }
      rw [Fintype.card_congr eG, Fintype.card_sigma]
      simp_rw [hfib_row]; simp [hR1]
    have hpart : Fintype.card G = PGL_set.card * (p - 1) := by
      have h1 : Fintype.card G = ∑ σ ∈ PGL_set,
          (Finset.univ.filter fun g : G => mobiusPerm p g.1 = σ).card := by
        rw [← Finset.card_biUnion (fun _ _ _ _ hne => Finset.disjoint_filter.mpr
          fun _ _ h1 h2 => hne (h1.symm.trans h2))]
        have : PGL_set.biUnion (fun σ => Finset.univ.filter fun g : G => mobiusPerm p g.1 = σ) =
            Finset.univ := by ext g; simp [PGL_set]
        rw [this, Finset.card_univ]
      rw [h1, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hfactor : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_left_distrib, sq, mul_one]
    rw [hcard_G, hfactor] at hpart
    exact Nat.eq_of_mul_eq_mul_right (by omega)
      (hpart.symm.trans (by ring : (p ^ 2 - 1) * (p * (p - 1)) = p * (p ^ 2 - 1) * (p - 1)))
  let eP : Fin PGL_set.card ≃ {σ // σ ∈ PGL_set} :=
    (finCongr (Fintype.card_coe PGL_set).symm).trans (Fintype.equivFin _).symm
  let U : Fin PGL_set.card → Matrix.unitaryGroup (Fin (p + 1)) ℂ := fun a => permMat (eP a).1
  have hinj : Function.Injective U := fun a b hab => by
    apply eP.injective; apply Subtype.ext; ext i
    have := congrFun (congrFun (congrArg Subtype.val hab) ((eP a).1 i)) i
    simp only [U, permMat, Matrix.of_apply, ↓reduceIte] at this
    split_ifs at this with h
    · exact congrArg Fin.val h.symm
    · exact (one_ne_zero this).elim
  refine ⟨PGL_set.card, U, hcard_PGL, hinj, ?_, ?_⟩
  · intro a b hab
    rcases Finset.mem_image.mp (eP a).2 with ⟨ga, _, hga⟩
    rcases Finset.mem_image.mp (eP b).2 with ⟨gb, _, hgb⟩
    let gainv : Matrix (Fin 2) (Fin 2) (ZMod p) := gl2InvMat p ga.1
    have hinv : gainv * ga.1 = 1 := gl2InvMat_mul_left p ga.2
    have hgi : gainv.det ≠ 0 :=
      left_ne_zero_of_mul_eq_one (by simpa [Matrix.det_mul] using congrArg Matrix.det hinv)
    have hmul_p : star (U a).1 * (U b).1 = (permMat (((eP a).1)⁻¹ * (eP b).1)).1 := by
      ext i j
      simp only [U, permMat, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply,
        (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.Perm.inv_def,
        Equiv.Perm.mul_apply]
      by_cases h : (eP a).1 i = (eP b).1 j
      · have hs : ((eP a).1).symm ((eP b).1 j) = i := by rw [← h, Equiv.symm_apply_apply]
        simp [h, hs]
      · have hs : ¬ (((eP a).1).symm ((eP b).1 j) = i) := fun e =>
          h (by rw [← e, Equiv.apply_symm_apply])
        simp [h, hs]
    have hσ : ((eP a).1)⁻¹ * (eP b).1 = mobiusPerm p (gainv * gb.1) := by
      have h1 : mobiusPerm p gainv * mobiusPerm p ga.1 = 1 := by
        rw [← mobiusPerm_mul p hgi ga.2, hinv]; ext i
        rw [mobiusPerm_apply_of_det (by simp : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0),
          mobiusFun_one, Equiv.apply_symm_apply]; rfl
      rw [mobiusPerm_mul p hgi gb.2, ← hgb, ← hga, eq_inv_of_mul_eq_one_left h1]
    have hdet' : (gainv * gb.1).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hgi gb.2
    have hnsc : ¬ IsScalarMat2 p (gainv * gb.1) := fun ⟨c, hc⟩ => hab (by
      have hc0 : c ≠ 0 := fun h0 => hdet' (by simp [hc, h0])
      have hm1 : mobiusPerm p (gainv * gb.1) = 1 := by
        rw [hc]; ext i
        rw [mobiusPerm_apply_of_det (hc ▸ hdet'), mobiusFun_scalar p hc0,
          Equiv.apply_symm_apply]; rfl
      rw [← hσ, inv_mul_eq_one] at hm1
      exact eP.injective (Subtype.ext hm1))
    have htr : (permMat (mobiusPerm p (gainv * gb.1))).1.trace =
        ((Finset.univ.filter fun x : Option (ZMod p) =>
          mobiusFun p (gainv * gb.1) x = x).card : ℂ) := by
      simp only [permMat, Matrix.trace, Matrix.diag, Matrix.of_apply, Finset.sum_boole]
      congr 1
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquiv (projLineEquiv p).symm fun i => ?_)
      rw [mobiusPerm_apply_of_det hdet']
      exact ⟨fun h => by simpa using congrArg (projLineEquiv p).symm h,
        fun h => by simpa using congrArg (projLineEquiv p) h⟩
    have hle2 : ((Finset.univ.filter fun x : Option (ZMod p) =>
        mobiusFun p (gainv * gb.1) x = x).card : ℝ) ≤ 2 := by
      exact_mod_cast mobiusFun_fixed_card_le_two p hdet' hnsc
    simp only [wordTrace, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      hmul_p, hσ, normalizedTrace, htr, norm_mul, norm_inv, Complex.norm_natCast, Nat.cast_add,
      Nat.cast_one]
    have hnp1 : ‖(p : ℂ) + 1‖ = (p : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (p + 1)
    rw [hnp1, div_eq_mul_inv, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hle2
      (inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg p) zero_le_one))
  · -- `‖momentOp 1 U - haarMomentOp (p + 1) 1‖ = 1` witnessed by `1 ⊗ 1 - (1/(p+1)) W_1`!
    let d := p + 1
    have hK_pos : 1 ≤ PGL_set.card := by
      have hp2' : 2 ≤ p := hp_prime.two_le
      have h4 : 4 ≤ p ^ 2 := by nlinarith
      have h3 : 3 ≤ p ^ 2 - 1 := by omega
      rw [hcard_PGL]; exact le_trans (by omega : 1 ≤ 2 * 3) (Nat.mul_le_mul hp2' h3)
    set M := momentOp 1 U
    set P := haarMomentOp d 1
    rcases haarMomentOp_isOrthogonalProjection d 1 with ⟨hsa, _, _, hfix, hmom⟩
    have hp2' : 2 ≤ p := hp_prime.two_le
    let ones : TensorSpace d 1 := WithLp.toLp 2 fun _ => (1 : ℂ)
    let η : TensorSpace d 1 := ones - walledPermVec d 1 1
    have hM_ones : M ones = ones := by
      have h1 : ∀ a, tensorPowerOp 1 (U a).1 ones = ones := fun a => by
        ext q
        simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, tensorPowerMatrix,
          Matrix.of_apply, ones, mul_one, Fin.prod_univ_one, Fintype.sum_prod_type,
          U, permMat, (apply_ite star), star_one, star_zero]
        have hrow : ∀ i : Fin d,
            ∑ j : Fin 1 → Fin d, (if (eP a).1 (j 0) = i then (1 : ℂ) else 0) = 1 := fun i => by
          let e1 : Fin d ≃ (Fin 1 → Fin d) :=
            { toFun := fun c _ => c, invFun := fun f => f 0,
              left_inv := fun _ => rfl,
              right_inv := fun f => funext fun k => by rw [Subsingleton.elim k 0] }
          rw [← Equiv.sum_comp e1]
          simp [e1, ← Equiv.eq_symm_apply]
        refine (Finset.sum_congr rfl
          (g := fun x : Fin 1 → Fin d => if (eP a).1 (x 0) = q.1 0 then (1 : ℂ) else 0)
          fun x _ => ?_).trans (hrow (q.1 0))
        by_cases hx : (eP a).1 (x 0) = q.1 0
        · simp only [hx, ↓reduceIte, one_mul]; exact hrow (q.2 0)
        · simp only [hx, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      have hKR : (PGL_set.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [M, momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, h1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul, inv_mul_cancel₀ hKR, one_smul]
    have hW_fix : P (walledPermVec d 1 1) = walledPermVec d 1 1 :=
      (hfix _).mpr (fun V => tensorPowerOp_walledPermVec V 1)
    have hP_ones : P ones = walledPermVec d 1 1 := by
      have hmem : P ones ∈ LinearMap.range P.toLinearMap := ⟨ones, rfl⟩
      rw [(schur_weyl_haar_fixed_space (by omega : 1 ≤ d)).1,
        Submodule.mem_span_range_iff_exists_fun] at hmem
      rcases hmem with ⟨c, hc⟩
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
        ext π; simp [Subsingleton.elim π 1]
      rw [huniv, Finset.sum_singleton] at hc
      have hip : (inner ℂ (walledPermVec d 1 1) (P ones)) = (d : ℂ) := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hsa, hW_fix, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, walledPermVec, ones, Pi.star_apply, Equiv.Perm.coe_one,
          Function.comp_id, Fintype.sum_prod_type]
        refine (Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) fun x _ =>
          (Finset.sum_congr rfl (g := fun y => if y = x then (1 : ℂ) else 0) fun y _ => by
            by_cases h : y = x <;> simp [h]).trans (by simp)).trans
          (by simp)
      have hww : (inner ℂ (walledPermVec d 1 1) (walledPermVec d 1 1)) = (d : ℂ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, walledPermVec, WithLp.ofLp_toLp, Pi.star_apply, (apply_ite star),
          Fintype.sum_prod_type, Finset.sum_ite_eq', Fintype.card_fin]
      change c 1 • walledPermVec d 1 1 = P ones at hc
      rw [← hc, inner_smul_right, hww] at hip
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc1 : c 1 = 1 := mul_right_cancel₀ hd0 (by simpa using hip)
      rw [← hc, hc1, one_smul]
    have hPη : P η = 0 := by rw [map_sub, hP_ones, hW_fix, sub_self]
    have hMη : M η = η := by
      have hMW : M (walledPermVec d 1 1) = walledPermVec d 1 1 := by
        rw [← hW_fix, ← clm_mul_apply, (hmom hK_pos U).1]
      rw [map_sub, hM_ones, hMW]
    have hη_ne : η ≠ 0 := fun h0 => by
      let q : TensorIdx d 1 := (fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩)
      have hne_q : q.2 ≠ q.1 := fun h => by
        have := congrArg Fin.val (congrFun h 0); simp [q] at this
      have hev := congrArg (fun w : TensorSpace d 1 => w.ofLp q) h0
      simp [η, ones, walledPermVec, hne_q] at hev
    exact (hmom hK_pos U).2.2.2 ⟨η, hη_ne, hMη, hPη⟩

/-- **Theorem 3 (Deterministic real orthogonal Sanov-Steinberg pseudodesigns and exact level-`1`
dichotomy).**
1. For every `K ≥ 1`, `t ≥ 1`, and prime `p > 2K (1 + 8K)^{2t}`, the `K`-element real orthogonal
   Sanov-Steinberg ensemble `U = sanovSteinbergEnsemble p K` in `O(p) ⊂ U(p)` is injective, is
   entrywise real orthogonal, satisfies `‖wordTrace t U I J‖ ≤ 1 / p` for every
   `(I, J) ∉ freeAltLocus K t` (with `|freeAltLocus K t| ≤ C_t K^t` and `w_t(I, J) = 1` on
   `freeAltLocus K t`), and for every `t ≥ 2` has exact design error
   `‖momentOp t U - haarMomentOp p t‖ = 1` (not even an approximate `2`-design).
2. **Level-`1` dichotomy**:
   - The full finite Steinberg group ensemble `g ↦ ρ_p(g)` over `GL₂(𝔽_p)` (descending to
     `PGL₂(𝔽_p)` of order `p(p² - 1)`) is an exact unitary `1`-design (`‖M_1 - P_1‖ = 0`) yet has
     `‖M_t - P_t‖ = 1` for all `t ≥ 2` and `|w_1(g, h)| ≤ 1 / p` whenever `g⁻¹ h` is non-scalar.
   - Conversely, the unreduced permutation representation of `PGL₂(𝔽_p)` on `ℂ^{p+1}` has dimension
     `d = p + 1`, faithful cardinality `K = p(p² - 1) = d(d - 1)(d - 2)` (growing as `d³ ≫ d²`),
     all distinct off-diagonal traces `|w_1(g, h)| ≤ 2 / d`, and yet fixes `1 ∈ ℂ^d`, so
     `‖M_1 - P_1‖ = 1` (failing to be a `1`-design despite `K ≫ d²` and `|w_1| = O(1/d)`). -/
theorem orthogonal_brauer_pseudodesign :
    (∀ (K t p : ℕ) [Fact p.Prime], 1 ≤ K → 1 ≤ t → 2 * K * (1 + 8 * K) ^ (2 * t) < p →
      let U := sanovSteinbergEnsemble p K
      Function.Injective U ∧
      (∀ a : Fin K, IsRealOrthogonalMatrix (U a).1) ∧
      (freeAltLocus K t).card ≤ catalanNum t * K ^ t ∧
      (∀ I J : Fin t → Fin K, (I, J) ∈ freeAltLocus K t → wordTrace t U I J = 1) ∧
      (∀ I J : Fin t → Fin K, (I, J) ∉ freeAltLocus K t →
        ‖wordTrace t U I J‖ ≤ 1 / (p : ℝ)) ∧
      (2 ≤ t → ‖momentOp t U - haarMomentOp p t‖ = 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      let G := {g : Matrix (Fin 2) (Fin 2) (ZMod p) // g.det ≠ 0}
      ∃ (K : ℕ) (hK : K = Fintype.card G) (e : Fin K ≃ G),
        let _ := hK
        let U : Fin K → Matrix.unitaryGroup (Fin p) ℂ := fun a => steinbergUnitary p (e a).1
        1 ≤ K ∧
        ‖momentOp 1 U - haarMomentOp p 1‖ = 0 ∧
        (∀ t : ℕ, 2 ≤ t → ‖momentOp t U - haarMomentOp p t‖ = 1) ∧
        (∀ a b : Fin K, U a ≠ U b → ‖wordTrace 1 U (fun _ => a) (fun _ => b)‖ ≤ 1 / (p : ℝ))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      ∃ (K : ℕ) (U : Fin K → Matrix.unitaryGroup (Fin (p + 1)) ℂ),
        K = p * (p ^ 2 - 1) ∧
        Function.Injective U ∧
        (∀ a b : Fin K, a ≠ b →
          ‖wordTrace 1 U (fun _ => a) (fun _ => b)‖ ≤ 2 / ((p : ℝ) + 1)) ∧
        ‖momentOp 1 U - haarMomentOp (p + 1) 1‖ = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K t p hp_fact hK ht hp
    have hp_prime : p.Prime := Fact.out
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hdet_gen : ∀ a : ℕ, (modpMat2 p (sanovGen a)).det ≠ 0 := fun a => by
      have : (modpMat2 p (sanovGen a)).det = 1 := by
        rw [modpMat2_eq_mapMatrix, ← (Int.castRingHom (ZMod p)).map_det, sanovGen_det, map_one]
      rw [this]; exact one_ne_zero
    have hdet_word : ∀ w : List (Fin K × Bool), (modpMat2 p (sanovWord w)).det = 1 := fun w => by
      rw [modpMat2_eq_mapMatrix, ← (Int.castRingHom (ZMod p)).map_det, (sanovWord_inSanovCong w).1,
        map_one]
    have hword_eval : ∀ I J : Fin t → Fin K,
        (List.ofFn fun r : Fin t =>
          star (sanovSteinbergEnsemble p K (I r)).1 *
            (sanovSteinbergEnsemble p K (J r)).1).prod =
        (steinbergUnitary p (modpMat2 p (sanovWord (altWord t I J)))).1 := fun I J => by
      have hfactor : ∀ r : Fin t,
          star (sanovSteinbergEnsemble p K (I r)).1 * (sanovSteinbergEnsemble p K (J r)).1 =
          (steinbergUnitary p (modpMat2 p (sanovGenInv (I r).1) *
            modpMat2 p (sanovGen (J r).1))).1 := fun r => by
        have hinv : modpMat2 p (sanovGenInv (I r).1) * modpMat2 p (sanovGen (I r).1) = 1 := by
          rw [← modpMat2_mul, sanovGenInv_mul, modpMat2_one]
        have hdi : (modpMat2 p (sanovGenInv (I r).1)).det ≠ 0 :=
          left_ne_zero_of_mul_eq_one (by simpa [Matrix.det_mul] using congrArg Matrix.det hinv)
        rw [sanovSteinbergEnsemble, steinbergUnitary_star p hinv,
          sanovSteinbergEnsemble, steinbergUnitary_mul p hdi (hdet_gen (J r).1)]
      have hhom : ∀ l : List (Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ A ∈ l, A.det ≠ 0) →
          (l.map fun A => (steinbergUnitary p A).1).prod = (steinbergUnitary p l.prod).1 := by
        intro l hl
        induction l with
        | nil =>
          have h1 : mobiusPerm p 1 = 1 := by
            ext i
            rw [mobiusPerm_apply_of_det (by simp : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0),
              mobiusFun_one, Equiv.apply_symm_apply]
            rfl
          simp [steinbergUnitary, stdPermUnitary, hp_prime.one_le, h1, stdPermMatrix,
            stdPermReal_one hp_prime.one_le]
        | cons A As ih =>
          have hA := hl A (List.mem_cons_self ..)
          have hAs : As.prod.det ≠ 0 := by
            have hdp : ∀ L : List (Matrix (Fin 2) (Fin 2) (ZMod p)), (∀ B ∈ L,
              B.det ≠ 0) → L.prod.det ≠ 0 := by
              intro L; induction L with
              | nil => intro _; simp
              | cons B Bs ihL =>
                intro hB; rw [List.prod_cons, Matrix.det_mul]
                exact mul_ne_zero (hB B List.mem_cons_self)
                  (ihL fun C hC => hB C (List.mem_cons_of_mem _ hC))
            exact hdp As (fun B hB => hl B (List.mem_cons_of_mem _ hB))
          simp only [List.map_cons, List.prod_cons,
            ih (fun B hB => hl B (List.mem_cons_of_mem _ hB)),
            steinbergUnitary_mul p hA hAs]
      simp_rw [hfactor]
      have hmap : (List.ofFn fun r : Fin t =>
            (steinbergUnitary p (modpMat2 p (sanovGenInv (I r).1) *
              modpMat2 p (sanovGen (J r).1))).1) =
          ((List.ofFn fun r : Fin t =>
            modpMat2 p (sanovGenInv (I r).1) * modpMat2 p (sanovGen (J r).1)).map
            fun A => (steinbergUnitary p A).1) := by
        simp [List.map_ofFn]; rfl
      rw [hmap, hhom]
      · congr 2
        have hprod_alt : ∀ (m : ℕ) (I' J' : Fin m → Fin K),
            (List.ofFn fun r : Fin m =>
              modpMat2 p (sanovGenInv (I' r).1) * modpMat2 p (sanovGen (J' r).1)).prod =
            modpMat2 p (sanovWord (altWord m I' J')) := by
          intro m; induction m with
          | zero => intro _ _; simp [altWord, sanovWord, modpMat2_one]
          | succ s ihs =>
            intro I' J'
            simp only [List.ofFn_succ, List.prod_cons, altWord, List.flatten_cons, sanovWord,
              List.map_cons, List.map_append, List.prod_append, List.map_nil, List.prod_nil,
              mul_one, sanovLetter, ↓reduceIte, Bool.false_eq_true]
            rw [ihs (fun r : Fin s => I' r.succ) (fun r : Fin s => J' r.succ)]
            simp only [modpMat2_mul, mul_assoc]; rfl
        exact hprod_alt t I J
      · intro A hA
        rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
        rw [Matrix.det_mul, modpMat2_eq_mapMatrix, modpMat2_eq_mapMatrix,
          ← (Int.castRingHom (ZMod p)).map_det, ← (Int.castRingHom (ZMod p)).map_det,
          sanovGenInv_det, sanovGen_det]; simp
    have hinj : Function.Injective (sanovSteinbergEnsemble p K) := fun a b hab => by
      by_contra hne
      have hinv : modpMat2 p (sanovGenInv a.1) * modpMat2 p (sanovGen a.1) = 1 := by
        rw [← modpMat2_mul, sanovGenInv_mul, modpMat2_one]
      have hdi : (modpMat2 p (sanovGenInv a.1)).det ≠ 0 :=
        left_ne_zero_of_mul_eq_one (by simpa [Matrix.det_mul] using congrArg Matrix.det hinv)
      let w : List (Fin K × Bool) := [(a, false), (b, true)]
      have hw_mod : modpMat2 p (sanovWord w) =
          modpMat2 p (sanovGenInv a.1) * modpMat2 p (sanovGen b.1) := by
        simp [w, sanovWord, sanovLetter, modpMat2_mul]
      have hst1 : steinbergUnitary p (modpMat2 p (sanovWord w)) = 1 := by
        apply Subtype.ext
        rw [hw_mod, steinbergUnitary_mul p hdi (hdet_gen b.1),
          ← steinbergUnitary_star p hinv]
        change star (sanovSteinbergEnsemble p K a).1 * (sanovSteinbergEnsemble p K b).1 = 1
        rw [hab]; exact Matrix.mem_unitaryGroup_iff'.mp (sanovSteinbergEnsemble p K b).2
      have hw_len : 2 * K * (1 + 8 * K) ^ w.length < p := by
        have hle : (1 + 8 * K) ^ 2 ≤ (1 + 8 * K) ^ (2 * t) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hle) hp
      have hsc := (steinbergUnitary_eq_one_iff_scalar p
        (by rw [hdet_word]; exact one_ne_zero)).mp hst1
      have hred := (sanovWord_modp_isScalar_iff hK w hw_len).mp hsc
      simp [w, freeReduce, freeStep, hne] at hred
    have horth : ∀ a : Fin K, IsRealOrthogonalMatrix (sanovSteinbergEnsemble p K a).1 := fun a => by
      simp only [sanovSteinbergEnsemble, steinbergUnitary, stdPermUnitary, hp_prime.one_le]
      change IsRealOrthogonalMatrix (stdPermUnitary p _).1
      rw [stdPermUnitary_val hp_prime.one_le]
      exact (isRealOrthogonal_stdPerm hp_prime.one_le _).1
    have hcat : (freeAltLocus K t).card ≤ catalanNum t * K ^ t := by
      rw [card_freeAltLocus_eq hK t, ← (dyckStack_two_mul_zero t).1]
      exact (altStackCount_bounds K (2 * t) 0 t (by omega)).2
    have hon : ∀ I J : Fin t → Fin K, (I, J) ∈ freeAltLocus K t →
        wordTrace t (sanovSteinbergEnsemble p K) I J = 1 := fun I J hmem => by
      simp only [freeAltLocus, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hw1 : sanovWord (altWord t I J) = 1 := (sanovWord_eq_one_iff _).mpr hmem
      have hsc : IsScalarMat2 p (modpMat2 p (sanovWord (altWord t I J))) :=
        ⟨1, by rw [hw1]; ext i j; fin_cases i <;> fin_cases j <;> simp [modpMat2]⟩
      have hst1 := (steinbergUnitary_eq_one_iff_scalar p
        (by rw [hdet_word]; exact one_ne_zero)).mpr hsc
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
      simp [wordTrace, hword_eval, hst1, normalizedTrace, inv_mul_cancel₀ hp0]
    have hoff : ∀ I J : Fin t → Fin K, (I, J) ∉ freeAltLocus K t →
        ‖wordTrace t (sanovSteinbergEnsemble p K) I J‖ ≤ 1 / (p : ℝ) := fun I J hmem => by
      simp only [freeAltLocus, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hlen : (altWord t I J).length = 2 * t := by
        simp [altWord, List.length_flatten, List.map_ofFn, Function.comp_def, mul_comm]
      have hnsc : ¬ IsScalarMat2 p (modpMat2 p (sanovWord (altWord t I J))) := fun hsc =>
        hmem ((sanovWord_modp_isScalar_iff hK _ (hlen.symm ▸ hp)).mp hsc)
      have hcases := steinbergUnitary_trace_nonscalar p
        (by rw [hdet_word]; exact one_ne_zero) hnsc
      simp only [wordTrace, hword_eval, normalizedTrace, norm_mul, norm_inv, Complex.norm_natCast]
      have htr_le : ‖(steinbergUnitary p (modpMat2 p (sanovWord (altWord t I J)))).1.trace‖ ≤ 1 :=
        by
        rcases hcases with h | h | h <;> simp [h]
      simpa [one_div] using mul_le_mul_of_nonneg_left htr_le (by positivity)
    exact ⟨hinj, horth, hcat, hon, hoff,
      fun ht2 => realOrthogonal_momentOp_gap_eq_one hp2 hK ht2 _ horth⟩
  · -- Level-`1` exact `1`-design on full `GL₂(𝔽_p)` via `framePotential 1 U = 1` (Burnside on `ℙ¹`)
    intro p hp_fact
    have hp_prime : p.Prime := Fact.out
    have hp2 : 2 ≤ p := hp_prime.two_le
    let G := {g : Matrix (Fin 2) (Fin 2) (ZMod p) // g.det ≠ 0}
    let e := (Fintype.equivFin G).symm
    have h1_mem : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by simp
    have hK_pos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨⟨1, h1_mem⟩⟩
    let U : Fin (Fintype.card G) → Matrix.unitaryGroup (Fin p) ℂ :=
      fun a => steinbergUnitary p (e a).1
    refine ⟨Fintype.card G, rfl, e, hK_pos, ?_, ?_, ?_⟩
    · -- Prove `framePotential 1 U = 1` by doubly-transitive action of `GL₂(𝔽_p)` on `ℙ¹(𝔽_p)`:
      -- `(1/|G|) ∑_g (|Fix(g)| - 1)^2 = (1/|G|) ∑_g |Fix(g)|(|Fix(g)| - 1) - (1/|G|) ∑_g |Fix(g)|
      -- + 1 = 1 - 1 + 1 = 1`!
      rcases frame_potential_and_sharp_pairwise_threshold (d := p) (t := 1) (K :=
        Fintype.card G) le_rfl hp_prime.one_le hK_pos U
        with ⟨_, _, heq_iff, _, _, _, _, _⟩
      suffices hfp : framePotential 1 U = 1 by
        have hex : momentOp 1 U = haarMomentOp p 1 := heq_iff.mp (by simpa using hfp)
        change ‖momentOp 1 U - haarMomentOp p 1‖ = 0
        simp [hex]
      let grpG : Group G :=
        { mul := fun a b => ⟨a.1 * b.1, by rw [Matrix.det_mul]; exact mul_ne_zero a.2 b.2⟩
          one := ⟨1, h1_mem⟩
          inv := fun a => ⟨gl2InvMat p a.1, left_ne_zero_of_mul_eq_one (by
            simpa [Matrix.det_mul] using congrArg Matrix.det (gl2InvMat_mul_left p a.2))⟩
          mul_assoc := fun a b c => Subtype.ext (Matrix.mul_assoc a.1 b.1 c.1)
          one_mul := fun a => Subtype.ext (Matrix.one_mul a.1)
          mul_one := fun a => Subtype.ext (Matrix.mul_one a.1)
          inv_mul_cancel := fun a => Subtype.ext (gl2InvMat_mul_left p a.2) }
      -- Double transitivity: for every `x` there exists `g` taking `none` to `x`, and for every
      -- `x ≠ y` there exists `g` taking `(none, some 0)` to `(x, y)`
      let fixCnt : G → ℕ := fun g =>
        (Finset.univ.filter fun x : Option (ZMod p) => mobiusFun p g.1 x = x).card
      have htr_G : ∀ g : G, ‖(steinbergUnitary p g.1).1.trace‖ ^ 2 = ((fixCnt g : ℝ) - 1) ^ 2 :=
        fun g => by
          have h1 : (steinbergUnitary p g.1).1.trace =
              (((stdPermReal p (mobiusPerm p g.1)).trace : ℝ) : ℂ) := by
            simp [steinbergUnitary, stdPermUnitary_val, hp_prime.one_le, stdPermMatrix,
              Matrix.trace, Matrix.diag]
          have hcard : (Finset.univ.filter fun i : Fin (p + 1) => mobiusPerm p g.1 i = i).card =
              fixCnt g := by
            dsimp only [fixCnt]
            rw [← Fintype.card_subtype, ← Fintype.card_subtype]
            refine Fintype.card_congr (Equiv.subtypeEquiv (projLineEquiv p).symm fun i => ?_)
            rw [mobiusPerm_apply_of_det g.2]
            exact ⟨fun h => by simpa using congrArg (projLineEquiv p).symm h,
              fun h => by simpa using congrArg (projLineEquiv p) h⟩
          rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, stdPermReal_trace hp_prime.one_le,
            hcard]
      -- Compute `∑ g, fixCnt g = |G|` and `∑ g, (fixCnt g)^2 = 2 |G|` by Burnside double counting
      have h2trans : ∀ x y : Option (ZMod p), x ≠ y →
          ∃ g : G, mobiusFun p g.1 none = x ∧ mobiusFun p g.1 (some 0) = y := fun x y hxy => by
        cases x with
        | none =>
          cases y with
          | none => exact (hxy rfl).elim
          | some b =>
            let A : Matrix (Fin 2) (Fin 2) (ZMod p) :=
              Matrix.of fun i j => if i = 0 then (if j = 0 then 1 else b)
                else (if j = 0 then 0 else 1)
            exact ⟨⟨A, by rw [Matrix.det_fin_two]; simp [A]⟩,
              by simp [mobiusFun, A], by simp [mobiusFun, A]⟩
        | some a =>
          cases y with
          | none =>
            let A : Matrix (Fin 2) (Fin 2) (ZMod p) :=
              Matrix.of fun i j => if i = 0 then (if j = 0 then a else 1)
                else (if j = 0 then 1 else 0)
            exact ⟨⟨A, by rw [Matrix.det_fin_two]; simp [A]⟩,
              by simp [mobiusFun, A], by simp [mobiusFun, A]⟩
          | some b =>
            have hab : a ≠ b := fun h => hxy (h ▸ rfl)
            let A : Matrix (Fin 2) (Fin 2) (ZMod p) :=
              Matrix.of fun i j => if i = 0 then (if j = 0 then a else b)
                else (if j = 0 then 1 else 1)
            exact ⟨⟨A, by rw [Matrix.det_fin_two]; simpa [A] using sub_ne_zero.mpr hab⟩,
              by simp [mobiusFun, A], by simp [mobiusFun, A]⟩
      have hstab1 : ∀ x : Option (ZMod p),
          (Finset.univ.filter fun g : G => mobiusFun p g.1 x = x).card * (p + 1) =
            Fintype.card G := fun x => by
        let act : G → Option (ZMod p) := fun g => mobiusFun p g.1 x
        have hfib : ∀ y : Option (ZMod p),
            (Finset.univ.filter fun g : G => act g = y).card =
            (Finset.univ.filter fun g : G => act g = x).card := fun y => by
          by_cases hyx : y = x; · subst hyx; rfl
          rcases h2trans x (if x = none then some 0 else none) (by cases x <;> simp) with
            ⟨gx, hgx, _⟩
          rcases h2trans y (if y = none then some 0 else none) (by cases y <;> simp) with
            ⟨gy, hgy, _⟩
          let h : G := gy * gx⁻¹
          have hh : mobiusFun p h.1 x = y := by
            have h1 : mobiusFun p (gx⁻¹).1 x = none := by
              rw [← hgx, mobiusFun_comp p (gx⁻¹).2 gx.2]
              change mobiusFun p (gx⁻¹ * gx).1 none = none
              rw [inv_mul_cancel]; exact mobiusFun_one p none
            change mobiusFun p (gy.1 * (gx⁻¹).1) x = y
            rw [← mobiusFun_comp p gy.2 (gx⁻¹).2, h1, hgy]
          rw [← Fintype.card_subtype, ← Fintype.card_subtype]
          refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft h⁻¹) fun g => ?_)
          simp only [act, Equiv.coe_mulLeft]
          constructor
          · intro hgy'
            change mobiusFun p (h⁻¹.1 * g.1) x = x
            rw [← mobiusFun_comp p h⁻¹.2 g.2, hgy', ← hh, mobiusFun_comp p h⁻¹.2 h.2]
            change mobiusFun p (h⁻¹ * h).1 x = x
            rw [inv_mul_cancel]; exact mobiusFun_one p x
          · intro hgx'
            have := congrArg (mobiusFun p h.1) hgx'
            rw [hh, mobiusFun_comp p h.2 (h⁻¹ * g).2] at this
            change mobiusFun p (h * (h⁻¹ * g)).1 x = y at this
            rwa [mul_inv_cancel_left] at this
        have hpart : Fintype.card G = ∑ y : Option (ZMod p),
            (Finset.univ.filter fun g : G => act g = y).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp
        have hcardP : Fintype.card (Option (ZMod p)) = p + 1 := by
          simp [Fintype.card_option, ZMod.card]
        rw [hpart]; simp_rw [hfib]
        simp only [Finset.sum_const, Finset.card_univ, hcardP, smul_eq_mul, mul_comm]; rfl
      have hsum1 : ∑ g : G, fixCnt g = Fintype.card G := by
        simp_rw [fixCnt, Finset.card_filter]; rw [Finset.sum_comm]
        simp_rw [← Finset.card_filter]
        have hcardP : Fintype.card (Option (ZMod p)) = p + 1 := by
          simp [Fintype.card_option, ZMod.card]
        have := congrArg (fun f : Option (ZMod p) → ℕ => ∑ x, f x) (funext hstab1)
        simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, hcardP,
          smul_eq_mul] at this
        exact Nat.eq_of_mul_eq_mul_right (by omega) (this.trans (mul_comm _ _))
      -- Pair stabilizer: all `p(p + 1)` distinct pairs have identical stabilizer size `|G| /
      -- (p(p+1))`
      let Dpair := {q : Option (ZMod p) × Option (ZMod p) // q.1 ≠ q.2}
      have hcardD : Fintype.card Dpair = (p + 1) * p := by
        have hcompl := Fintype.card_subtype_compl (fun q : Option (ZMod p) × Option (ZMod p) =>
          q.1 = q.2)
        have hdiag_c : Fintype.card {q : Option (ZMod p) × Option (ZMod p) // q.1 = q.2} = p + 1
          := by
          refine (Fintype.card_congr
            { toFun := fun q => q.1.1, invFun := fun x => ⟨(x, x), rfl⟩,
              left_inv := fun ⟨⟨a, b⟩, h⟩ => Subtype.ext (Prod.ext rfl h),
              right_inv := fun _ => rfl }).trans ?_
          simp [Fintype.card_option, ZMod.card]
        have htot : Fintype.card (Option (ZMod p) × Option (ZMod p)) = (p + 1) * (p + 1) := by
          simp [Fintype.card_option, ZMod.card]
        change Fintype.card {q : Option (ZMod p) × Option (ZMod p) // ¬ q.1 = q.2} = (p + 1) * p
        rw [hcompl, htot, hdiag_c]
        have : (p + 1) * (p + 1) = (p + 1) * p + (p + 1) := by ring
        omega
      have hsum_pairs : ∑ g : G, fixCnt g * (fixCnt g - 1) = Fintype.card G := by
        have hpair_g : ∀ g : G, fixCnt g * (fixCnt g - 1) =
            (Finset.univ.filter fun q : Dpair =>
              mobiusFun p g.1 q.1.1 = q.1.1 ∧ mobiusFun p g.1 q.1.2 = q.1.2).card := fun g => by
          set S := Finset.univ.filter fun x : Option (ZMod p) => mobiusFun p g.1 x = x
          have h1 : (Finset.univ.filter fun q : Dpair =>
              mobiusFun p g.1 q.1.1 = q.1.1 ∧ mobiusFun p g.1 q.1.2 = q.1.2).card =
              S.offDiag.card := by
            rw [← Fintype.card_subtype, ← Fintype.card_coe]
            refine Fintype.card_congr
              { toFun := fun ⟨⟨q, hne⟩, hq⟩ =>
                  ⟨q, by simp [Finset.mem_offDiag, S, hq.1, hq.2, hne]⟩
                invFun := fun ⟨q, hq⟩ => by
                  simp only [Finset.mem_offDiag, S, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hq
                  exact ⟨⟨q, hq.2.2⟩, by simp [hq.1, hq.2.1]⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [h1, Finset.offDiag_card]; change fixCnt g * (fixCnt g - 1) = _
          have hSc : S.card = fixCnt g := rfl
          rw [hSc]
          rcases fixCnt g with _ | m; · simp
          have hsq : (m + 1) * m + (m + 1) = (m + 1) * (m + 1) := by ring
          exact Nat.eq_sub_of_add_eq hsq
        simp_rw [hpair_g, Finset.card_filter]; rw [Finset.sum_comm]
        simp_rw [← Finset.card_filter]
        have hstab2 : ∀ q : Dpair,
            (Finset.univ.filter fun g : G =>
              mobiusFun p g.1 q.1.1 = q.1.1 ∧ mobiusFun p g.1 q.1.2 = q.1.2).card *
              ((p + 1) * p) = Fintype.card G := fun q => by
          let act2 : G → Dpair := fun g =>
            ⟨(mobiusFun p g.1 q.1.1, mobiusFun p g.1 q.1.2), fun heq => by
              have h1 := congrArg (mobiusFun p (g⁻¹).1) heq
              rw [mobiusFun_comp p (g⁻¹).2 g.2, mobiusFun_comp p (g⁻¹).2 g.2] at h1
              change mobiusFun p (g⁻¹ * g).1 q.1.1 = mobiusFun p (g⁻¹ * g).1 q.1.2 at h1
              rw [inv_mul_cancel] at h1
              change mobiusFun p 1 q.1.1 = mobiusFun p 1 q.1.2 at h1
              rw [mobiusFun_one, mobiusFun_one] at h1
              exact q.2 h1⟩
          rcases h2trans q.1.1 q.1.2 q.2 with ⟨gq, hgq1, hgq2⟩
          have hfib2 : ∀ r : Dpair,
              (Finset.univ.filter fun g : G => act2 g = r).card =
              (Finset.univ.filter fun g : G => act2 g = q).card := fun r => by
            rcases h2trans r.1.1 r.1.2 r.2 with ⟨gr, hgr1, hgr2⟩
            let h : G := gr * gq⁻¹
            have hh1 : mobiusFun p h.1 q.1.1 = r.1.1 := by
              change mobiusFun p (gr.1 * (gq⁻¹).1) q.1.1 = r.1.1
              rw [← mobiusFun_comp p gr.2 (gq⁻¹).2, ← hgq1, mobiusFun_comp p (gq⁻¹).2 gq.2]
              change mobiusFun p gr.1 (mobiusFun p (gq⁻¹ * gq).1 none) = r.1.1
              rw [inv_mul_cancel]; change mobiusFun p gr.1 (mobiusFun p 1 none) = r.1.1
              rw [mobiusFun_one, hgr1]
            have hh2 : mobiusFun p h.1 q.1.2 = r.1.2 := by
              change mobiusFun p (gr.1 * (gq⁻¹).1) q.1.2 = r.1.2
              rw [← mobiusFun_comp p gr.2 (gq⁻¹).2, ← hgq2, mobiusFun_comp p (gq⁻¹).2 gq.2]
              change mobiusFun p gr.1 (mobiusFun p (gq⁻¹ * gq).1 (some 0)) = r.1.2
              rw [inv_mul_cancel]; change mobiusFun p gr.1 (mobiusFun p 1 (some 0)) = r.1.2
              rw [mobiusFun_one, hgr2]
            rw [← Fintype.card_subtype, ← Fintype.card_subtype]
            refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.mulLeft h⁻¹) fun g => ?_)
            have hiff_eq : ∀ (x : G) (s : Dpair), act2 x = s ↔
                mobiusFun p x.1 q.1.1 = s.1.1 ∧ mobiusFun p x.1 q.1.2 = s.1.2 := fun x s =>
              ⟨fun hs => ⟨congrArg (fun z : Dpair => z.1.1) hs,
                  congrArg (fun z : Dpair => z.1.2) hs⟩,
               fun ⟨h1, h2⟩ => Subtype.ext (Prod.ext h1 h2)⟩
            simp only [Equiv.coe_mulLeft, hiff_eq]
            constructor
            · rintro ⟨h1, h2⟩; constructor
              · change mobiusFun p (h⁻¹.1 * g.1) q.1.1 = q.1.1
                rw [← mobiusFun_comp p h⁻¹.2 g.2, h1, ← hh1, mobiusFun_comp p h⁻¹.2 h.2]
                change mobiusFun p (h⁻¹ * h).1 q.1.1 = q.1.1; rw [inv_mul_cancel]
                exact mobiusFun_one p _
              · change mobiusFun p (h⁻¹.1 * g.1) q.1.2 = q.1.2
                rw [← mobiusFun_comp p h⁻¹.2 g.2, h2, ← hh2, mobiusFun_comp p h⁻¹.2 h.2]
                change mobiusFun p (h⁻¹ * h).1 q.1.2 = q.1.2; rw [inv_mul_cancel]
                exact mobiusFun_one p _
            · rintro ⟨h1, h2⟩; constructor
              · have := congrArg (mobiusFun p h.1) h1
                rw [hh1, mobiusFun_comp p h.2 (h⁻¹ * g).2] at this
                change mobiusFun p (h * (h⁻¹ * g)).1 q.1.1 = r.1.1 at this
                rwa [mul_inv_cancel_left] at this
              · have := congrArg (mobiusFun p h.1) h2
                rw [hh2, mobiusFun_comp p h.2 (h⁻¹ * g).2] at this
                change mobiusFun p (h * (h⁻¹ * g)).1 q.1.2 = r.1.2 at this
                rwa [mul_inv_cancel_left] at this
          have hpart : Fintype.card G = ∑ r : Dpair,
              (Finset.univ.filter fun g : G => act2 g = r).card := by
            simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp
          rw [hpart]; simp_rw [hfib2]
          have : (Finset.univ.filter fun g : G => act2 g = q) =
              (Finset.univ.filter fun g : G =>
                mobiusFun p g.1 q.1.1 = q.1.1 ∧ mobiusFun p g.1 q.1.2 = q.1.2) := by
            ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => ⟨congrArg (fun z : Dpair => z.1.1) h, congrArg (fun z : Dpair =>
              z.1.2) h⟩,
              fun ⟨h1, h2⟩ => Subtype.ext (Prod.ext h1 h2)⟩
          rw [← this]; simp [hcardD, mul_comm]
        have := congrArg (fun f : Dpair → ℕ => ∑ q, f q) (funext hstab2)
        simp only [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, hcardD,
          smul_eq_mul] at this
        exact Nat.eq_of_mul_eq_mul_right (by positivity) (this.trans (mul_comm _ _))
      -- Conclude `∑ g : G, ((fixCnt g : ℝ) - 1)^2 = |G|`, hence `framePotential 1 U = 1`!
      have hsum_sq : ∑ g : G, ((fixCnt g : ℝ) - 1) ^ 2 = (Fintype.card G : ℝ) := by
        have hpt : ∀ g : G, ((fixCnt g : ℝ) - 1) ^ 2 =
            ((fixCnt g * (fixCnt g - 1) : ℕ) : ℝ) - (fixCnt g : ℝ) + 1 := fun g => by
          rcases fixCnt g with _ | m
          · norm_num
          · simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hs1 : ∑ g : G, (fixCnt g : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hsum1
        have hs2 : ∑ g : G, ((fixCnt g * (fixCnt g - 1) : ℕ) : ℝ) = (Fintype.card G : ℝ) := by
          exact_mod_cast hsum_pairs
        rw [hs1, hs2]; simp
      have hsingle : ∀ a : Fin (Fintype.card G),
          ∑ b : Fin (Fintype.card G), ‖(star (U a).1 * (U b).1).trace‖ ^ 2 =
            (Fintype.card G : ℝ) := fun a => by
        rw [← Equiv.sum_comp e.symm]
        have hstep : ∀ g : G, ‖(star (U a).1 * (U (e.symm g)).1).trace‖ ^ 2 =
            ‖(steinbergUnitary p ((e a)⁻¹ * g).1).1.trace‖ ^ 2 := fun g => by
          have hinv : ((e a)⁻¹).1 * (e a).1 = 1 := congrArg Subtype.val (inv_mul_cancel (e a))
          simp only [U, Equiv.apply_symm_apply, steinbergUnitary_star p hinv,
            ← steinbergUnitary_mul p ((e a)⁻¹).2 g.2]; rfl
        simp_rw [hstep, htr_G]
        exact (Equiv.sum_comp (Equiv.mulLeft (e a)⁻¹) fun g : G => ((fixCnt g : ℝ) - 1) ^ 2).trans
          hsum_sq
      have hGR : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hK_pos
      simp only [framePotential, hsingle, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hGR.ne']
    · intro t ht2
      refine realOrthogonal_momentOp_gap_eq_one hp2 hK_pos ht2 U fun a => ?_
      simp only [U, steinbergUnitary, stdPermUnitary, hp_prime.one_le]
      change IsRealOrthogonalMatrix (stdPermUnitary p _).1
      rw [stdPermUnitary_val hp_prime.one_le]
      exact (isRealOrthogonal_stdPerm hp_prime.one_le _).1
    · intro a b hne
      let ainv : Matrix (Fin 2) (Fin 2) (ZMod p) :=
        ((e a).1.det)⁻¹ • Matrix.of fun i j =>
          if i = 0 then (if j = 0 then (e a).1 1 1 else -(e a).1 0 1)
          else (if j = 0 then -(e a).1 1 0 else (e a).1 0 0)
      have hinv : ainv * (e a).1 = 1 := by
        exact gl2InvMat_mul_left p (e a).2
      have hdai : ainv.det ≠ 0 :=
        left_ne_zero_of_mul_eq_one (by simpa [Matrix.det_mul] using congrArg Matrix.det hinv)
      have hprod : star (U a).1 * (U b).1 = (steinbergUnitary p (ainv * (e b).1)).1 := by
        simp only [U, steinbergUnitary_star p hinv, steinbergUnitary_mul p hdai (e b).2]
      have hdet_ab : (ainv * (e b).1).det ≠ 0 := by
        rw [Matrix.det_mul]; exact mul_ne_zero hdai (e b).2
      have hnsc : ¬ IsScalarMat2 p (ainv * (e b).1) := fun hsc => hne (by
        have h1 := (steinbergUnitary_eq_one_iff_scalar p hdet_ab).mpr hsc
        apply Subtype.ext
        have hmul1 := congrArg ((U a).1 * ·) (hprod.trans (congrArg Subtype.val h1))
        have h1u : (U a).1 * star (U a).1 = 1 := Matrix.mem_unitaryGroup_iff.mp (U a).2
        change (U a).1 * (star (U a).1 * (U b).1) = (U a).1 * 1 at hmul1
        rw [← mul_assoc, h1u, one_mul, mul_one] at hmul1
        exact hmul1.symm)
      have hcases := steinbergUnitary_trace_nonscalar p hdet_ab hnsc
      simp only [wordTrace, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, normalizedTrace, norm_mul, norm_inv, Complex.norm_natCast]
      have hle : ‖(steinbergUnitary p (ainv * (e b).1)).1.trace‖ ≤ 1 := by
        rcases hcases with h | h | h <;> simp [h]
      have hle' : ‖(star (U a).1 * (U b).1).trace‖ ≤ 1 := by rwa [hprod]
      rw [one_div]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hle' (inv_nonneg.mpr (Nat.cast_nonneg p))
  · exact fun p _ => pgl2_unreduced_perm_pseudodesign p

/-! ### Section 5: Compact symplectic pseudodesigns, partition-algebra invariants, and Dyson law -/

/-- Standard skew-symmetric symplectic form `J_m = [[0, I_m], [-I_m, 0]]` on `ℂ^{2m}`. -/
def symplecticForm (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun i j =>
    if i.1 + m = j.1 then 1 else if j.1 + m = i.1 then -1 else 0

/-- A `2m × 2m` complex matrix lies in the compact symplectic group `USp(2m) = U(2m) ∩ Sp(2m, ℂ)`
if it is unitary and preserves `symplecticForm m`: `V * J_m * Vᵀ = J_m`. -/
def IsCompactSymplecticMatrix {m : ℕ} (V : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) : Prop :=
  V ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ ∧
  V * symplecticForm m * V.transpose = symplecticForm m

/-- Kronecker tensor product `Q ⊗ A ∈ M_{2d}(ℂ)` for `Q ∈ M_2(ℂ)` and `A ∈ M_d(ℂ)` (`d ≥ 1`). -/
def kroneckerTwo {d : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ :=
  Matrix.of fun i j =>
    if hd : 0 < d then
      Q (if i.1 < d then 0 else 1) (if j.1 < d then 0 else 1) *
        A ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ ⟨j.1 % d, Nat.mod_lt j.1 hd⟩
    else 0

private lemma kroneckerTwo_mul {d : ℕ} (hd : 0 < d)
    (Q₁ Q₂ : Matrix (Fin 2) (Fin 2) ℂ) (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ) :
    kroneckerTwo Q₁ A₁ * kroneckerTwo Q₂ A₂ = kroneckerTwo (Q₁ * Q₂) (A₁ * A₂) := by
  let e : (Fin 2 × Fin d) ≃ Fin (2 * d) :=
    { toFun := fun ⟨q, a⟩ => ⟨q.1 * d + a.1, by have := q.2; have := a.2; nlinarith⟩
      invFun := fun i => (if i.1 < d then 0 else 1, ⟨i.1 % d, Nat.mod_lt i.1 hd⟩)
      left_inv := fun ⟨q, a⟩ => by
        fin_cases q
        · simp [Nat.mod_eq_of_lt a.2]
        · refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
            simp [show ¬ (d + a.1 < d) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt a.2]
      right_inv := fun i => by
        dsimp; split_ifs with hi
        · simp [Nat.mod_eq_of_lt hi]
        · apply Fin.ext; dsimp
          have hsub : i.1 = d + (i.1 - d) := by omega
          have hlt : i.1 - d < d := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, one_mul] }
  ext i j
  simp only [Matrix.mul_apply, kroneckerTwo, Matrix.of_apply, hd, ↓reduceDIte]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  have hq : (if (e (q, a)).1 < d then (0 : Fin 2) else 1) = q := by
    fin_cases q <;> simp [e, show ¬ (d + a.1 < d) by omega]
  have ha : (⟨(e (q, a)).1 % d, Nat.mod_lt _ hd⟩ : Fin d) = a := by
    fin_cases q <;> simp [e, Nat.mod_eq_of_lt a.2, Nat.add_mod_left]
  rw [hq, ha]; ring

private lemma kroneckerTwo_one {d : ℕ} (hd : 0 < d) :
    kroneckerTwo (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext i j
  simp only [kroneckerTwo, Matrix.of_apply, hd, ↓reduceDIte, Matrix.one_apply, Fin.ext_iff]
  by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
  · simp [hi, hj, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  · have hne : i.1 ≠ j.1 := by omega
    simp [hi, hj, hne]
  · have hne : i.1 ≠ j.1 := by omega
    simp [hi, hj, hne]
  · have hi' : i.1 % d = i.1 - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hj' : j.1 % d = j.1 - d := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp only [hi, hj, ↓reduceIte, one_mul, hi', hj']
    by_cases he : i.1 = j.1 <;> [simp [he]; (rw [if_neg (by omega), if_neg he])]

private lemma kroneckerTwo_star {d : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    star (kroneckerTwo Q A) = kroneckerTwo (star Q) (star A) := by
  ext i j; simp only [Matrix.star_apply, kroneckerTwo, Matrix.of_apply]
  split_ifs <;> simp

private lemma kroneckerTwo_transpose {d : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (kroneckerTwo Q A).transpose = kroneckerTwo Q.transpose A.transpose := by
  ext i j; simp [kroneckerTwo]

private lemma kroneckerTwo_trace {d : ℕ} (hd : 0 < d) (Q : Matrix (Fin 2) (Fin 2) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (kroneckerTwo Q A).trace = Q.trace * A.trace := by
  let e : (Fin 2 × Fin d) ≃ Fin (2 * d) :=
    { toFun := fun ⟨q, a⟩ => ⟨q.1 * d + a.1, by have := q.2; have := a.2; nlinarith⟩
      invFun := fun i => (if i.1 < d then 0 else 1, ⟨i.1 % d, Nat.mod_lt i.1 hd⟩)
      left_inv := fun ⟨q, a⟩ => by
        fin_cases q <;> simp [Nat.mod_eq_of_lt a.2, show ¬ (d + a.1 < d) by omega,
          Nat.add_mod_left]
      right_inv := fun i => by
        dsimp; split_ifs with hi
        · simp [Nat.mod_eq_of_lt hi]
        · apply Fin.ext; dsimp
          have hsub : i.1 = d + (i.1 - d) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), one_mul] }
  simp only [Matrix.trace, Matrix.diag, kroneckerTwo, Matrix.of_apply, hd, ↓reduceDIte]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  fin_cases q <;> simp [e, Nat.mod_eq_of_lt a.2, show ¬ (d + a.1 < d) by omega, Nat.add_mod_left]

private lemma kroneckerTwo_symplectic {d : ℕ} (hd : 0 < d)
    {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQu : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hQd : Q.det = 1)
    {O : Matrix (Fin d) (Fin d) ℂ} (hOu : O ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hOo : IsRealOrthogonalMatrix O) :
    IsCompactSymplecticMatrix (kroneckerTwo Q O) := by
  have hJ : symplecticForm d = kroneckerTwo (symplecticForm 1) (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    simp only [symplecticForm, kroneckerTwo, Matrix.of_apply, hd, ↓reduceDIte, Matrix.one_apply,
      Fin.ext_iff]
    by_cases hi : i.1 < d <;> by_cases hj : j.1 < d
    · simp [hi, hj, show ¬ (i.1 + d = j.1) by omega, show ¬ (j.1 + d = i.1) by omega]
    · have hj' : j.1 % d = j.1 - d := by
        have hjd : j.1 - d < d := by omega
        conv_lhs => rw [show j.1 = d + (j.1 - d) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hjd]
      simp only [hi, hj, ↓reduceIte, Fin.val_zero, Fin.val_one, zero_add, one_mul,
        Nat.mod_eq_of_lt hi, hj', show ¬ (j.1 + d = i.1) by omega]
      by_cases h : i.1 + d = j.1
      · rw [if_pos h, if_pos (show i.1 = j.1 - d by omega)]
      · rw [if_neg h, if_neg (show ¬ (i.1 = j.1 - d) by omega)]
    · have hi' : i.1 % d = i.1 - d := by
        have hid : i.1 - d < d := by omega
        conv_lhs => rw [show i.1 = d + (i.1 - d) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hid]
      simp only [hi, hj, ↓reduceIte, Fin.val_one, Fin.val_zero, zero_add,
        show ¬ (1 + 1 = 0) by omega, neg_one_mul, hi', Nat.mod_eq_of_lt hj,
        show ¬ (i.1 + d = j.1) by omega]
      by_cases h : j.1 + d = i.1
      · rw [if_pos h, if_pos (show i.1 - d = j.1 by omega)]
      · rw [if_neg h, if_neg (show ¬ (i.1 - d = j.1) by omega)]; simp
    · simp [hi, hj, show ¬ (i.1 + d = j.1) by omega, show ¬ (j.1 + d = i.1) by omega]
  have hQJ : Q * symplecticForm 1 * Q.transpose = symplecticForm 1 := by
    rw [Matrix.det_fin_two] at hQd
    let J1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    have hJ1 : (symplecticForm 1 : Matrix (Fin 2) (Fin 2) ℂ) = J1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [symplecticForm, J1]
    change Q * (symplecticForm 1 : Matrix (Fin 2) (Fin 2) ℂ) * Q.transpose = _
    rw [hJ1]
    have hent : ∀ i j : Fin 2, (Q * J1 * Q.transpose) i j =
        Q i 0 * Q j 1 - Q i 1 * Q j 0 := fun i j => by
      simp [Matrix.mul_apply, Fin.sum_univ_two, J1]; ring
    ext i j; rw [hent i j]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, J1, Matrix.of_apply,
      Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]
    · ring
    · linear_combination hQd
    · linear_combination -hQd
    · ring
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff'] at hQu hOu ⊢
    rw [kroneckerTwo_star, kroneckerTwo_mul hd, hQu, hOu, kroneckerTwo_one hd]
  · rw [hJ, kroneckerTwo_transpose, kroneckerTwo_mul hd, kroneckerTwo_mul hd, hQJ, mul_one,
      hOo.2]

/-- Swierczkowski unit-quaternion generators `su2GenA = diag((3+4i)/5, (3-4i)/5)` and
`su2GenB = [[3/5, 4/5], [-4/5, 3/5]]` in `SU(2) = USp(2)`, and the countably infinite family
`su2SympGen 0 = su2GenA`, `su2SympGen (a + 1) = su2GenB^{a+1} * su2GenA * su2GenB^{a+1}`. -/
noncomputable def su2GenA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (3 + 4 * Complex.I) / 5 else 0)
    else (if j = 0 then 0 else (3 - 4 * Complex.I) / 5)

/-- Second Swierczkowski generator `[[3/5, 4/5], [-4/5, 3/5]] ∈ SU(2)`. -/
noncomputable def su2GenB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (3 : ℂ) / 5 else (4 : ℂ) / 5)
    else (if j = 0 then -(4 : ℂ) / 5 else (3 : ℂ) / 5)

/-- Explicit sequence `Q_a ∈ SU(2) = USp(2)` with `Q_0 = su2GenA` (giving exact transpose trace
`tr_2(Q_0ᵀ Q_0) = -7/25`, `|tr_2(Q_0ᵀ Q_0)|² = 49/625`) and `Q_{a+1} = B^{a+1} A B^{a+1}`. -/
noncomputable def su2SympGen : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => su2GenA
  | a + 1 => su2GenB ^ (a + 1) * su2GenA * su2GenB ^ (a + 1)

private lemma su2SympGen_mem_SU2 (a : ℕ) :
    su2SympGen a ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ (su2SympGen a).det = 1 := by
  have hA : su2GenA ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ su2GenA.det = 1 := by
    refine ⟨?_, by
      rw [Matrix.det_fin_two]; simp only [su2GenA, Matrix.of_apply];
        norm_num [Complex.ext_iff]⟩
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su2GenA, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.ext_iff] <;> norm_num
  have hB : su2GenB ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ su2GenB.det = 1 := by
    refine ⟨?_, by rw [Matrix.det_fin_two]; simp [su2GenB, Complex.ext_iff]; norm_num⟩
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [su2GenB, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Complex.ext_iff] <;> norm_num
  cases a with
  | zero => exact hA
  | succ m =>
    have hBp : su2GenB ^ (m + 1) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Submonoid.pow_mem _ hB.1 (m + 1)
    exact ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ hBp hA.1) hBp,
      by simp [su2SympGen, Matrix.det_mul, Matrix.det_pow, hA.2, hB.2]⟩

/-- The `K`-element compact symplectic pseudodesign `V_a = Q_a ⊗ ρ_p(S_a mod p) ∈ USp(2p) ⊂ U(2p)`
for a prime `p`. -/
noncomputable def symplecticSteinbergEnsemble (p K : ℕ) [Fact p.Prime] :
    Fin K → Matrix.unitaryGroup (Fin (2 * p)) ℂ :=
  fun a =>
    @dite _ (kroneckerTwo (su2SympGen a.1) (sanovSteinbergEnsemble p K a).1 ∈
        Matrix.unitaryGroup (Fin (2 * p)) ℂ) (Classical.propDecidable _)
      (fun h => ⟨kroneckerTwo (su2SympGen a.1) (sanovSteinbergEnsemble p K a).1, h⟩)
      (fun _ => 1)

private lemma symplecticSteinbergEnsemble_val (p K : ℕ) [Fact p.Prime] (a : Fin K) :
    (symplecticSteinbergEnsemble p K a).1 =
      kroneckerTwo (su2SympGen a.1) (sanovSteinbergEnsemble p K a).1 := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  have horth : IsRealOrthogonalMatrix (sanovSteinbergEnsemble p K a).1 := by
    rw [sanovSteinbergEnsemble, steinbergUnitary, stdPermUnitary_val hp1]
    exact (isRealOrthogonal_stdPerm hp1 _).1
  have hm := (kroneckerTwo_symplectic (Fact.out : p.Prime).pos
    (su2SympGen_mem_SU2 a.1).1 (su2SympGen_mem_SU2 a.1).2
    (sanovSteinbergEnsemble p K a).2 horth).1
  exact congrArg Subtype.val (@dif_pos _ (Classical.propDecidable _) hm _ _ _)

/-- Transpose-trace diagnostic `tr_d(Uᵀ U)` (equivalently `star (tr_d(U^* conj(U)))`) distinguishing
the Dyson threefold-way symmetry classes `O(d)`, `USp(2m)`, and `U(d)`. -/
noncomputable def transposeSelfTrace {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  normalizedTrace (U.transpose * U)

/-- Exact level-`2` Haar moment projection of the compact symplectic Brauer vector. -/
private theorem haarMomentOp_sympTwo {m : ℕ} (hm : 2 ≤ m) :
    haarMomentOp (2 * m) 2
      (WithLp.toLp 2 fun q : TensorIdx (2 * m) 2 =>
        symplecticForm m (q.1 0) (q.1 1) * symplecticForm m (q.2 0) (q.2 1)) =
    (((2 * m : ℕ) : ℂ) - 1)⁻¹ •
      (walledPermVec (2 * m) 2 1 - walledPermVec (2 * m) 2 (Equiv.swap 0 1)) := by
  set d := 2 * m
  set J := symplecticForm m
  let ξ₂ : TensorSpace d 2 := WithLp.toLp 2 fun q => J (q.1 0) (q.1 1) * J (q.2 0) (q.2 1)
  have hJ_skew : ∀ i j : Fin d, J j i = -J i j := fun i j => by
    simp only [J, symplecticForm, Matrix.of_apply]
    by_cases h1 : i.1 + m = j.1
    · have h2 : ¬ (j.1 + m = i.1) := by omega
      simp [h1, h2]
    · by_cases h2 : j.1 + m = i.1 <;> simp [h1, h2]
  have hJ_norm : ∑ i : Fin d, ∑ j : Fin d, J i j * J i j = (d : ℂ) := by
    have hrow : ∀ i : Fin d, ∑ j : Fin d, J i j * J i j = 1 := fun i => by
      by_cases hi : i.1 < m
      · rw [Finset.sum_eq_single ⟨i.1 + m, by omega⟩
          (fun j _ hne => by
            have h1 : ¬ (i.1 + m = j.1) := fun h => hne (Fin.ext h.symm)
            have h2 : ¬ (j.1 + m = i.1) := by omega
            simp [J, symplecticForm, h1, h2])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [J, symplecticForm]
      · rw [Finset.sum_eq_single ⟨i.1 - m, by omega⟩
          (fun j _ hne => by
            have h1 : ¬ (i.1 + m = j.1) := by omega
            have h2 : ¬ (j.1 + m = i.1) := fun h =>
              hne (Fin.ext (show j.1 = i.1 - m by omega))
            simp [J, symplecticForm, h1, h2])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [J, symplecticForm, show ¬ (i.1 + m = i.1 - m) by omega,
          show i.1 - m + m = i.1 by omega]
    simp [hrow]
  have hmem : haarMomentOp d 2 ξ₂ ∈ LinearMap.range (haarMomentOp d 2).toLinearMap := ⟨ξ₂, rfl⟩
  rw [(schur_weyl_haar_fixed_space (by omega : 2 ≤ d)).1,
    Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  have hperm2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext π; simp [perm_fin_two π]
  have hne_sw : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := fun h =>
    absurd (congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h) (by simp)
  rw [hperm2, Finset.sum_pair hne_sw] at hc
  rcases haarMomentOp_isOrthogonalProjection d 2 with ⟨hsa2, _, _, hf2, _⟩
  let heI : (Fin 2 → Fin d) ≃ (Fin d × Fin d) :=
    { toFun := fun I => (I 0, I 1)
      invFun := fun q i => if i = 0 then q.1 else q.2
      left_inv := fun I => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hip1 : (inner ℂ (walledPermVec d 2 1) (haarMomentOp d 2 ξ₂)) = (d : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hsa2,
      (hf2 _).mpr (fun V => tensorPowerOp_walledPermVec V 1)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec, ξ₂,
      Pi.star_apply, Equiv.Perm.coe_one, Function.comp_id, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
    simpa [heI] using hJ_norm
  have hip2 : (inner ℂ (walledPermVec d 2 (Equiv.swap 0 1)) (haarMomentOp d 2 ξ₂)) = -(d : ℂ) := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hsa2,
      (hf2 _).mpr (fun V => tensorPowerOp_walledPermVec V (Equiv.swap 0 1))]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec, ξ₂,
      Pi.star_apply, (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
      Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
    have hpt : ∀ a b : Fin d,
        J (heI.symm (a, b) 0) (heI.symm (a, b) 1) *
          J (heI.symm (a, b) 1) (heI.symm (a, b) 0) = -(J a b * J a b) := fun a b => by
      change J a b * J b a = _; rw [hJ_skew a b, mul_neg]
    simp_rw [hpt, Finset.sum_neg_distrib]; rw [hJ_norm]
  have hw11 : (inner ℂ (walledPermVec d 2 1) (walledPermVec d 2 1)) = (d : ℂ) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, walledPermVec, Pi.star_apply, (apply_ite star), Fintype.sum_prod_type,
      Fintype.card_fin, sq]
  have hw22 : (inner ℂ (walledPermVec d 2 (Equiv.swap 0 1))
      (walledPermVec d 2 (Equiv.swap 0 1))) = (d : ℂ) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, walledPermVec, Pi.star_apply, (apply_ite star), Fintype.sum_prod_type,
      Fintype.card_fin, sq]
  have hw12 : (inner ℂ (walledPermVec d 2 1) (walledPermVec d 2 (Equiv.swap 0 1))) = (d : ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec, Pi.star_apply,
      Equiv.Perm.coe_one, Function.comp_id, ite_mul, one_mul, zero_mul, Fintype.sum_prod_type,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
    have hiff : ∀ a b : Fin d,
        (heI.symm (a, b) = heI.symm (a, b) ∘ Equiv.swap 0 1) ↔ a = b := fun a b =>
      ⟨fun h => by simpa [heI] using congrFun h 0,
       fun h => by subst h; ext i; fin_cases i <;> rfl⟩
    have hiff' : ∀ a b : Fin d,
        (heI.symm (a, b) ∘ Equiv.swap 0 1 = heI.symm (a, b)) ↔ a = b := fun a b =>
      eq_comm.trans (hiff a b)
    simp [hiff', Finset.sum_ite_eq]
  have hw21 : (inner ℂ (walledPermVec d 2 (Equiv.swap 0 1)) (walledPermVec d 2 1)) = (d : ℂ) := by
    rw [← inner_conj_symm, hw12]; simp
  rw [← hc, inner_add_right, inner_smul_right, inner_smul_right, hw11, hw12] at hip1
  rw [← hc, inner_add_right, inner_smul_right, inner_smul_right, hw21, hw22] at hip2
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdm1 : (d : ℂ) - 1 ≠ 0 := fun h => by
    have : d = 1 := by exact_mod_cast sub_eq_zero.mp h
    omega
  have hdp1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show d + 1 ≠ 0 by omega)
  have hsum0 : c 1 + c (Equiv.swap 0 1) = 0 :=
    mul_left_cancel₀ (mul_ne_zero hd0 hdp1) (by linear_combination hip1 + hip2)
  have hc2 : c (Equiv.swap 0 1) = -c 1 := by linear_combination hsum0
  have hc1 : c 1 = ((d : ℂ) - 1)⁻¹ := by
    rw [hc2] at hip1
    apply mul_left_cancel₀ (mul_ne_zero hd0 hdm1)
    have h1 : (d : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) - 1)⁻¹ = (d : ℂ) := by
      rw [mul_assoc, mul_inv_cancel₀ hdm1, mul_one]
    linear_combination hip1 - h1
  rw [← hc, hc2, hc1, neg_smul, ← sub_eq_add_neg, ← smul_sub]

/-- Universal exact operator-norm gap `‖momentOp t V - haarMomentOp (2 * m) t‖ = 1` for every
nonempty compact symplectic family `V : Fin K → USp(2m) ⊂ U(2m)` whenever `m ≥ 2` and `t ≥ 2`,
witnessed by the symplectic Brauer tensor `ξ_Sp(m, t)` minus its Schur-Weyl
antisymmetric projection `(1 / (2m - 1)) (W_1 - W_{(0 1)})`. -/
theorem compactSymplectic_momentOp_gap_eq_one {m K t : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K) (ht : 2 ≤ t)
    (V : Fin K → Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (hsymp : ∀ a : Fin K, IsCompactSymplecticMatrix (V a).1) :
    ‖momentOp t V - haarMomentOp (2 * m) t‖ = 1 := by
  let d := 2 * m
  have hd4 : 4 ≤ d := by omega
  set M := momentOp t V
  set P := haarMomentOp d t
  rcases haarMomentOp_isOrthogonalProjection d t with ⟨_, _, _, hfix, hmom⟩
  have hle : ‖M - P‖ ≤ 1 := (hmom hK V).2.2.1
  let r0 : Fin t := ⟨0, by omega⟩
  let r1 : Fin t := ⟨1, by omega⟩
  have hr01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
  let J := symplecticForm m
  have hJ_real : ∀ i j : Fin d, star (J i j) = J i j := fun i j => by
    simp only [J, symplecticForm, Matrix.of_apply]; split_ifs <;> simp
  classical
  let ξ : TensorSpace d t := WithLp.toLp 2 fun p =>
    (if ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r then (1 : ℂ) else 0) *
      (J (p.1 r0) (p.1 r1) * J (p.2 r0) (p.2 r1))
  let u : TensorSpace d t := (((d : ℂ) - 1)⁻¹) •
    (walledPermVec d t 1 - walledPermVec d t (Equiv.swap r0 r1))
  let η : TensorSpace d t := ξ - u
  -- Slice factorization `(tensorPowerOp t W.1 ξ)_p = δ_{rest} * (W J Wᵀ)_{p.1} * conj((W J
  -- Wᵀ)_{p.2})`
  have hW_slice : ∀ W : Matrix.unitaryGroup (Fin d) ℂ, ∀ p : TensorIdx d t,
      (tensorPowerOp t W.1 ξ).ofLp p =
      (if ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r then (1 : ℂ) else 0) *
        (((W.1 * J * W.1.transpose) (p.1 r0) (p.1 r1)) *
         star ((W.1 * J * W.1.transpose) (p.2 r0) (p.2 r1))) := fun W p => by
    have hWW : ∀ i₁ i₂ : Fin d, ∑ c : Fin d, W.1 i₁ c * star (W.1 i₂ c) =
        if i₁ = i₂ then 1 else 0 := fun i₁ i₂ => by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp W.2) i₁) i₂
    simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, tensorPowerMatrix, Matrix.of_apply, ξ]
    let Srest := {r : Fin t // 2 ≤ r.1}
    let RestOk : TensorIdx d t → Prop := fun q => ∀ r : Fin t, 2 ≤ r.1 → q.1 r = q.2 r
    let e : ((Fin d × Fin d) × (Fin d × Fin d) × (Srest → Fin d)) ≃
        {q // q ∈ Finset.univ.filter fun q : TensorIdx d t => RestOk q} :=
      { toFun := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩, f⟩ =>
          ⟨(fun r => if hr : 2 ≤ r.1 then f ⟨r, hr⟩ else if r.1 = 0 then a0 else a1,
            fun r => if hr : 2 ≤ r.1 then f ⟨r, hr⟩ else if r.1 = 0 then b0 else b1),
           by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro r hr; simp [hr]⟩
        invFun := fun ⟨q, _⟩ => ((q.1 r0, q.1 r1), (q.2 r0, q.2 r1), fun r => q.1 r.1)
        left_inv := fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩, f⟩ => by
          refine Prod.ext (Prod.ext (by simp [r0]) (by simp [r1]))
            (Prod.ext (Prod.ext (by simp [r0]) (by simp [r1]))
              (funext fun r => by simp [r.2]))
        right_inv := fun ⟨⟨I, J'⟩, hq⟩ => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, RestOk] at hq
          apply Subtype.ext; apply Prod.ext <;> ext r <;> dsimp
          · split_ifs with hr h0
            · rfl
            · exact congrArg (fun x => (I x).1) (Fin.ext h0.symm)
            · have hlt2 : r.1 < 2 := by simpa [Srest] using hr
              exact congrArg (fun x => (I x).1) (Fin.ext (show 1 = r.1 by omega))
          · split_ifs with hr h0
            · exact congrArg Fin.val (hq r hr)
            · exact congrArg (fun x => (J' x).1) (Fin.ext h0.symm)
            · have hlt2 : r.1 < 2 := by simpa [Srest] using hr
              exact congrArg (fun x => (J' x).1) (Fin.ext (show 1 = r.1 by omega)) }
    have hfilt : ∀ q : TensorIdx d t,
        (∏ r, W.1 (p.1 r) (q.1 r)) * (∏ r, star (W.1 (p.2 r) (q.2 r))) *
          ((if RestOk q then 1 else 0) * (J (q.1 r0) (q.1 r1) * J (q.2 r0) (q.2 r1))) =
        if RestOk q then (∏ r, W.1 (p.1 r) (q.1 r)) * (∏ r, star (W.1 (p.2 r) (q.2 r))) *
          (J (q.1 r0) (q.1 r1) * J (q.2 r0) (q.2 r1)) else 0 := fun q => by
      split_ifs <;> ring
    change ∑ q : TensorIdx d t, _ = _
    rw [Finset.sum_congr rfl fun q _ => hfilt q, ← Finset.sum_filter, ← Finset.sum_attach,
      ← Finset.univ_eq_attach, ← Equiv.sum_comp e]
    have hsplit : ∀ g : Fin t → ℂ, ∏ r : Fin t, g r = g r0 * g r1 * ∏ r : Srest,
      g r.1 := fun g => by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin t => r.1 < 2)]
      have hp' : (Finset.univ.filter fun r : Fin t => r.1 < 2) = {r0, r1} := by
        ext ⟨rv, _⟩; simp [r0, r1, Fin.ext_iff]; omega
      rw [hp', Finset.prod_pair hr01]; congr 1
      rw [← Finset.prod_subtype (Finset.univ.filter fun r : Fin t => ¬ r.1 < 2)
        (p := fun r : Fin t => 2 ≤ r.1) (fun r => by simp; omega)]
    have hWJW : ∀ i₁ i₂ : Fin d, (W.1 * J * W.1.transpose) i₁ i₂ =
        ∑ a : Fin d × Fin d, W.1 i₁ a.1 * W.1 i₂ a.2 * J a.1 a.2 := fun i₁ i₂ => by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a0 _ =>
        Finset.sum_congr rfl fun a1 _ => by ring
    have hWJW_st : ∀ j₁ j₂ : Fin d, star ((W.1 * J * W.1.transpose) j₁ j₂) =
        ∑ b : Fin d × Fin d, star (W.1 j₁ b.1) * star (W.1 j₂ b.2) * J b.1 b.2 := fun j₁ j₂ => by
      rw [hWJW, star_sum]; refine Finset.sum_congr rfl fun b _ => by simp [hJ_real, mul_assoc]
    have hterm : ∀ x : (Fin d × Fin d) × (Fin d × Fin d) × (Srest → Fin d),
        (∏ r, W.1 (p.1 r) ((e x).1.1 r)) * (∏ r, star (W.1 (p.2 r) ((e x).1.2 r))) *
          (J ((e x).1.1 r0) ((e x).1.1 r1) * J ((e x).1.2 r0) ((e x).1.2 r1)) =
        (W.1 (p.1 r0) x.1.1 * W.1 (p.1 r1) x.1.2 * J x.1.1 x.1.2) *
          (star (W.1 (p.2 r0) x.2.1.1) * star (W.1 (p.2 r1) x.2.1.2) * J x.2.1.1 x.2.1.2) *
          ∏ r : Srest, (W.1 (p.1 r.1) (x.2.2 r) * star (W.1 (p.2 r.1) (x.2.2 r))) :=
      fun ⟨⟨a0, a1⟩, ⟨b0, b1⟩, f⟩ => by
        rw [hsplit, hsplit]
        have hrearr : ∀ a b c d e : ℂ, (a * b) * (c * d) * e = a * c * e * (b * d) := by
          intros; ring
        rw [hrearr, ← Finset.prod_mul_distrib]
        have hpr : (∏ r : Srest, W.1 (p.1 r.1) ((e ((a0, a1), (b0, b1), f)).1.1 r.1) *
              star (W.1 (p.2 r.1) ((e ((a0, a1), (b0, b1), f)).1.2 r.1))) =
            ∏ r : Srest, W.1 (p.1 r.1) (f r) * star (W.1 (p.2 r.1) (f r)) :=
          Finset.prod_congr rfl fun r _ => by have hr2 : 2 ≤ r.1.1 := r.2; simp [e, hr2]
        rw [hpr]
        have hd0 : (e ((a0, a1), (b0, b1), f)).1.1 r0 = a0 := by simp [e, r0]
        have hd1 : (e ((a0, a1), (b0, b1), f)).1.1 r1 = a1 := by simp [e, r1]
        have he0 : (e ((a0, a1), (b0, b1), f)).1.2 r0 = b0 := by simp [e, r0]
        have he1 : (e ((a0, a1), (b0, b1), f)).1.2 r1 = b1 := by simp [e, r1]
        rw [hd0, hd1, he0, he1]; ring
    rw [Finset.sum_congr rfl fun x _ => hterm x, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
    have hprod_sum : (∑ f : Srest → Fin d,
          ∏ r : Srest, W.1 (p.1 r.1) (f r) * star (W.1 (p.2 r.1) (f r))) =
        ∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0 := by
      let gF : Srest → Fin d → ℂ := fun r c => W.1 (p.1 r.1) c * star (W.1 (p.2 r.1) c)
      change (∑ f : Srest → Fin d, ∏ r : Srest, gF r (f r)) = _
      rw [← Fintype.prod_sum]
      exact Finset.prod_congr rfl fun r _ => hWW _ _
    have hredW : (∑ x : Fin d, ∑ x_1 : Fin d, ∑ x_2 : Fin d, ∑ x_3 : Fin d,
          (W.1 (p.1 r0) x * W.1 (p.1 r1) x_1 * J x x_1) *
            (star (W.1 (p.2 r0) x_2) * star (W.1 (p.2 r1) x_3) * J x_2 x_3) *
            ∑ f : Srest → Fin d,
              ∏ r : Srest, W.1 (p.1 r.1) (f r) * star (W.1 (p.2 r.1) (f r))) =
        (W.1 * J * W.1.transpose) (p.1 r0) (p.1 r1) *
          star ((W.1 * J * W.1.transpose) (p.2 r0) (p.2 r1)) *
          ∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0 := by
      refine (Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
        Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun b1 _ => by
          rw [hprod_sum]).trans ?_
      have hA := (hWJW (p.1 r0) (p.1 r1)).symm
      have hB := (hWJW_st (p.2 r0) (p.2 r1)).symm
      calc _ = (∑ a0 : Fin d, ∑ a1 : Fin d, W.1 (p.1 r0) a0 * W.1 (p.1 r1) a1 * J a0 a1) *
            (∑ b0 : Fin d, ∑ b1 : Fin d,
              star (W.1 (p.2 r0) b0) * star (W.1 (p.2 r1) b1) * J b0 b1) *
            ∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0 := by
              simp only [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ = _ := by
          rw [Fintype.sum_prod_type] at hA hB
          exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hA hB) rfl
    rw [hredW]
    have hif : (∏ r : Srest, if p.1 r.1 = p.2 r.1 then (1 : ℂ) else 0) =
        if ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r then 1 else 0 := by
      by_cases h : ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r
      · rw [if_pos h]; exact Finset.prod_eq_one fun r _ => if_pos (h r.1 r.2)
      · rw [if_neg h]; simp only [not_forall] at h; rcases h with ⟨r, hr, hne⟩
        exact Finset.prod_eq_zero (Finset.mem_univ ⟨r, hr⟩) (if_neg hne)
    rw [hif]; ring
  have hMξ : M ξ = ξ := by
    have h1 : ∀ a : Fin K, tensorPowerOp t (V a).1 ξ = ξ := fun a => by
      ext p; rw [hW_slice]
      have hJa : (V a).1 * J * (V a).1.transpose = J := (hsymp a).2
      rw [hJa, hJ_real]
    have hKR : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [M, momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, h1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hKR, one_smul]
  have hu_fix : P u = u := by
    have hw1 : P (walledPermVec d t 1) = walledPermVec d t 1 :=
      (hfix _).mpr fun W => tensorPowerOp_walledPermVec W 1
    have hw2 : P (walledPermVec d t (Equiv.swap r0 r1)) = walledPermVec d t (Equiv.swap r0 r1) :=
      (hfix _).mpr fun W => tensorPowerOp_walledPermVec W (Equiv.swap r0 r1)
    simp only [u, map_smul, map_sub, hw1, hw2]
  have hMη : M η = η := by
    have hMu : M u = u := by
      have h1 : ∀ a, tensorPowerOp t (V a).1 u = u := fun a => by
        rw [← hu_fix, ← clm_mul_apply, ((haarMomentOp_isOrthogonalProjection d t).2.2.1 (V a)).1]
      have hKR : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [M, momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, h1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hKR, one_smul]
    simp [η, hMξ, hMu]
  -- Exact `t = 2` Schur-Weyl projection `P_2 ξ_2 = ((d - 1)⁻¹) • (W_1 - W_{(0 1)})`
  have hPξ : P ξ = u := by
    let ξ₂ : TensorSpace d 2 := WithLp.toLp 2 fun q => J (q.1 0) (q.1 1) * J (q.2 0) (q.2 1)
    let u₂ : TensorSpace d 2 := (((d : ℂ) - 1)⁻¹) •
      (walledPermVec d 2 1 - walledPermVec d 2 (Equiv.swap 0 1))
    have hJ_skew : ∀ i j : Fin d, J j i = -J i j := fun i j => by
      simp only [J, symplecticForm, Matrix.of_apply]
      by_cases h1 : i.1 + m = j.1
      · simp [h1, show ¬ (j.1 + m = i.1) by omega]
      · by_cases h2 : j.1 + m = i.1 <;> simp [h1, h2]
    have hJ_norm : ∑ i : Fin d, ∑ j : Fin d, J i j * J i j = (d : ℂ) := by
      have hrow : ∀ i : Fin d, ∑ j : Fin d, J i j * J i j = 1 := fun i => by
        by_cases hi : i.1 < m
        · rw [Finset.sum_eq_single ⟨i.1 + m, by omega⟩
            (fun j _ hne => by
              have h1 : ¬ (i.1 + m = j.1) := fun h => hne (Fin.ext h.symm)
              have h2 : ¬ (j.1 + m = i.1) := by omega
              simp [J, symplecticForm, h1, h2])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [J, symplecticForm]
        · rw [Finset.sum_eq_single ⟨i.1 - m, by omega⟩
            (fun j _ hne => by
              have h1 : ¬ (i.1 + m = j.1) := by omega
              have h2 : ¬ (j.1 + m = i.1) := fun h =>
                hne (Fin.ext (show j.1 = i.1 - m by omega))
              simp [J, symplecticForm, h1, h2])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [J, symplecticForm, show ¬ (i.1 + m = i.1 - m) by omega,
            show i.1 - m + m = i.1 by omega]
      simp [hrow]
    have hP₂ : haarMomentOp d 2 ξ₂ = u₂ := by simpa [d, J, ξ₂, u₂] using haarMomentOp_sympTwo hm
    ext p
    let p₂ : TensorIdx d 2 := (fun i => if i = 0 then p.1 r0 else p.1 r1,
      fun i => if i = 0 then p.2 r0 else p.2 r1)
    have hW2 : ∀ W : Matrix.unitaryGroup (Fin d) ℂ,
        (tensorPowerOp 2 W.1 ξ₂).ofLp p₂ =
          ((W.1 * J * W.1.transpose) (p.1 r0) (p.1 r1)) *
          star ((W.1 * J * W.1.transpose) (p.2 r0) (p.2 r1)) := fun W => by
      let heI : (Fin d × Fin d) ≃ (Fin 2 → Fin d) :=
        { toFun := fun q i => if i = 0 then q.1 else q.2
          invFun := fun I => (I 0, I 1)
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun I => funext fun i => by fin_cases i <;> rfl }
      simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, tensorPowerMatrix, Matrix.of_apply, ξ₂, Fin.prod_univ_two, p₂,
        Fin.isValue, ↓reduceIte, one_ne_zero, Fintype.sum_prod_type]
      have hfac : ∀ i₁ i₂ : Fin d, (W.1 * J * W.1.transpose) i₁ i₂ =
          ∑ I : Fin 2 → Fin d, W.1 i₁ (I 0) * W.1 i₂ (I 1) * J (I 0) (I 1) := fun i₁ i₂ => by
        rw [← Equiv.sum_comp heI, Fintype.sum_prod_type]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, heI, Equiv.coe_fn_mk,
          ↓reduceIte, one_ne_zero]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => by ring
      have hfac_st : ∀ j₁ j₂ : Fin d, star ((W.1 * J * W.1.transpose) j₁ j₂) =
          ∑ I : Fin 2 → Fin d, star (W.1 j₁ (I 0)) * star (W.1 j₂ (I 1)) * J (I 0) (I 1) :=
        fun j₁ j₂ => by
          rw [hfac, star_sum]
          exact Finset.sum_congr rfl fun _ _ => by simp [hJ_real, mul_assoc]
      rw [hfac, hfac_st, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J' _ => by ring
    let evCoord : ∀ (s : ℕ) (w : TensorSpace d s) (q : TensorIdx d s),
        (TensorSpace d s →L[ℂ] TensorSpace d s) →L[ℂ] ℂ := fun s w q =>
      (EuclideanSpace.proj q).comp (ContinuousLinearMap.apply ℂ (TensorSpace d s) w)
    let _ : MeasurableSpace (Matrix.unitaryGroup (Fin d) ℂ) := borel _
    let _ : BorelSpace (Matrix.unitaryGroup (Fin d) ℂ) := ⟨rfl⟩
    let _ : CompactSpace (Matrix.unitaryGroup (Fin d) ℂ) := compactSpace_unitaryGroup d
    let μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ) :=
      MeasureTheory.Measure.haarMeasure ⊤
    have hint_t := (continuous_tensorPowerOp d t).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := μ)
    have hint_2 := (continuous_tensorPowerOp d 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _) (μ := μ)
    have hlhs : (P ξ).ofLp p = ∫ W, (tensorPowerOp t W.1 ξ).ofLp p ∂μ :=
      ((evCoord t ξ p).integral_comp_comm hint_t).symm
    have hlhs2 : (haarMomentOp d 2 ξ₂).ofLp p₂ = ∫ W, (tensorPowerOp 2 W.1 ξ₂).ofLp p₂ ∂μ :=
      ((evCoord 2 ξ₂ p₂).integral_comp_comm hint_2).symm
    simp_rw [hW_slice, ← hW2] at hlhs
    rw [hlhs, MeasureTheory.integral_const_mul, ← hlhs2, hP₂]
    simp only [u, u₂, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, walledPermVec, p₂]
    by_cases hrest : ∀ r : Fin t, 2 ≤ r.1 → p.1 r = p.2 r
    · have h1 : (p.2 = p.1 ∘ (1 : Equiv.Perm (Fin t))) ↔
          ((fun i : Fin 2 => if i = 0 then p.2 r0 else p.2 r1) =
           (fun i : Fin 2 => if i = 0 then p.1 r0 else p.1 r1) ∘ (1 : Equiv.Perm (Fin 2))) :=
        ⟨fun h => by rw [h]; rfl, fun h => funext fun r => by
          by_cases h2 : 2 ≤ r.1
          · exact (hrest r h2).symm
          · by_cases h0 : r.1 = 0
            · rw [show r = r0 from Fin.ext h0]; simpa using congrFun h 0
            · rw [show r = r1 from Fin.ext (show r.1 = 1 by omega)]; simpa using congrFun h 1⟩
      have h2 : (p.2 = p.1 ∘ Equiv.swap r0 r1) ↔
          ((fun i : Fin 2 => if i = 0 then p.2 r0 else p.2 r1) =
           (fun i : Fin 2 => if i = 0 then p.1 r0 else p.1 r1) ∘ Equiv.swap 0 1) :=
        ⟨fun h => by rw [h]; exact funext fun i => by fin_cases i <;> simp,
         fun h => funext fun r => by
          by_cases h2 : 2 ≤ r.1
          · dsimp only [Function.comp_apply]
            rw [Equiv.swap_apply_of_ne_of_ne (by simp [r0, Fin.ext_iff]; omega)
              (by simp [r1, Fin.ext_iff]; omega), hrest r h2]
          · by_cases h0 : r.1 = 0
            · rw [show r = r0 from Fin.ext h0]; simpa [hr01] using congrFun h 0
            · rw [show r = r1 from Fin.ext (show r.1 =
              1 by omega)]; simpa [hr01.symm] using congrFun h 1⟩
      rw [if_pos hrest, if_congr h1 rfl rfl, if_congr h2 rfl rfl, one_mul]
    · have h1 : p.2 ≠ p.1 ∘ (1 : Equiv.Perm (Fin t)) := fun h => hrest (by rw [h]; simp)
      have h2 : p.2 ≠ p.1 ∘ Equiv.swap r0 r1 := fun h => hrest fun r hr => by
        rw [h]; dsimp
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [r0, Fin.ext_iff]; omega)
          (by simp [r1, Fin.ext_iff]; omega)]
      rw [if_neg hrest, if_neg h1, if_neg h2]; ring
  -- Nonvanishing of `η` at `pw.1 = (0, m, 0, …)`, `pw.2 = (1, 1 + m, 0, …)` (uses `m ≥ 2`!)
  have hη_ne : η ≠ 0 := fun h0 => by
    let a0 : Fin d := ⟨0, by omega⟩
    let am : Fin d := ⟨m, by omega⟩
    let b0 : Fin d := ⟨1, by omega⟩
    let bm : Fin d := ⟨1 + m, by omega⟩
    let pw : TensorIdx d t :=
      (fun r => if r.1 = 1 then am else a0,
       fun r => if r.1 = 0 then b0 else if r.1 = 1 then bm else a0)
    have hξw : ξ.ofLp pw = 1 := by
      have hr : ∀ r : Fin t, 2 ≤ r.1 → pw.1 r = pw.2 r := fun r h => by
        simp [pw, show r.1 ≠ 0 by omega, show r.1 ≠ 1 by omega]
      simp only [ξ, if_pos hr, one_mul]
      simp [pw, r0, r1, J, symplecticForm, a0, am, b0, bm]
    have huw : u.ofLp pw = 0 := by
      have h1 : pw.2 ≠ pw.1 ∘ (1 : Equiv.Perm (Fin t)) := fun h => by
        have := congrArg Fin.val (congrFun h r0); simp [pw, r0, a0, b0] at this
      have h2 : pw.2 ≠ pw.1 ∘ Equiv.swap r0 r1 := fun h => by
        have := congrArg Fin.val (congrFun h r0); simp [pw, r0, r1, am, b0] at this; omega
      have h1' : pw.2 ≠ pw.1 := h1
      simp [u, walledPermVec, h1', h2]
    have := congrArg (fun w : TensorSpace d t => w.ofLp pw) h0
    simp [η, hξw, huw] at this
  have hge : 1 ≤ ‖M - P‖ := by
    have hPη : P η = 0 := by simp [η, hPξ, hu_fix]
    have := (M - P).le_opNorm η
    rw [sub_apply, hMη, hPη, sub_zero] at this
    exact le_of_mul_le_mul_right (by simpa using this) (norm_pos_iff.mpr hη_ne)
  exact le_antisymm hle hge

/-- Universal real-orthogonal level-`2` frame-potential barrier `3 ≤ framePotential 2 U` (`d ≥ 2`),
via the `3`-dimensional Brauer algebra `B_2(d)` fixed subspace. -/
private theorem realOrthogonal_framePotential_two_ge_three {d K : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ)
    (horth : ∀ a : Fin K, IsRealOrthogonalMatrix (U a).1)
    (hbessel : ∀ (f : Fin 3 → TensorSpace d 2), Orthonormal ℂ f →
      (∀ i : Fin 3, momentOp 2 U (f i) = f i) → (3 : ℝ) ≤ framePotential 2 U) :
    3 ≤ framePotential 2 U := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let W1 := walledPermVec d 2 1
  let Ws := walledPermVec d 2 (Equiv.swap 0 1)
  let Wo : TensorSpace d 2 := WithLp.toLp 2 fun q =>
    if q.1 0 = q.1 1 ∧ q.2 0 = q.2 1 then (1 : ℂ) else 0
  let heI : (Fin 2 → Fin d) ≃ (Fin d × Fin d) :=
    { toFun := fun I => (I 0, I 1), invFun := fun q i => if i = 0 then q.1 else q.2,
      left_inv := fun I => by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ => rfl }
  have h11 : (inner ℂ W1 W1) = (d : ℂ) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [W1, dotProduct, walledPermVec, Pi.star_apply, (apply_ite star), Fintype.sum_prod_type,
      Fintype.card_fin, sq]
  have hss : (inner ℂ Ws Ws) = (d : ℂ) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [Ws, dotProduct, walledPermVec, Pi.star_apply, (apply_ite star), Fintype.sum_prod_type,
      Fintype.card_fin, sq]
  have hoo : (inner ℂ Wo Wo) = (d : ℂ) ^ 2 := by
    simp only [Wo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      (apply_ite star), star_one, star_zero, Fintype.sum_prod_type]
    have hfold : ∀ I J : Fin 2 → Fin d,
        (if I 0 = I 1 ∧ J 0 = J 1 then (1 : ℂ) else 0) *
          (if I 0 = I 1 ∧ J 0 = J 1 then (1 : ℂ) else 0) =
        if I 0 = I 1 ∧ J 0 = J 1 then 1 else 0 := fun I J => by split_ifs <;> simp
    simp_rw [hfold]
    have hc : (∑ I : Fin 2 → Fin d, if I 0 = I 1 then (1 : ℂ) else 0) = (d : ℂ) := by
      rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]; simp [heI, Finset.sum_ite_eq]
    have hJsum : ∀ I : Fin 2 → Fin d,
        (∑ J : Fin 2 → Fin d, if I 0 = I 1 ∧ J 0 = J 1 then (1 : ℂ) else 0) =
        if I 0 = I 1 then (d : ℂ) else 0 := fun I => by
      by_cases h : I 0 = I 1 <;> simp [h, hc]
    refine (Finset.sum_congr rfl fun I _ => hJsum I).trans ?_
    rw [sq, ← hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun I _ => by by_cases h : I 0 = I 1 <;> simp [h, hc]
  have h1s : (inner ℂ W1 Ws) = (d : ℂ) := by
    simp only [W1, Ws, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
      Pi.star_apply, Equiv.Perm.coe_one, Function.comp_id, ite_mul, one_mul, zero_mul,
      Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
    have hiff : ∀ a b : Fin d,
        (heI.symm (a, b) = heI.symm (a, b) ∘ Equiv.swap 0 1) ↔ a = b := fun a b =>
      ⟨fun h => by simpa [heI] using congrFun h 0,
       fun h => by subst h; ext i; fin_cases i <;> rfl⟩
    have hiff' : ∀ a b : Fin d,
        (heI.symm (a, b) ∘ Equiv.swap 0 1 = heI.symm (a, b)) ↔ a = b := fun a b =>
      eq_comm.trans (hiff a b)
    simp [hiff', Finset.sum_ite_eq]
  have h1o : (inner ℂ W1 Wo) = (d : ℂ) := by
    simp only [W1, Wo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
      Pi.star_apply, Equiv.Perm.coe_one, Function.comp_id, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]; simp [heI, Finset.sum_ite_eq]
  have hso : (inner ℂ Ws Wo) = (d : ℂ) := by
    simp only [Ws, Wo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
      Pi.star_apply, (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
      Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
    have ha : ∀ a b : Fin d, (a = b ∧ b = a) ↔ a = b := fun _ _ => ⟨And.left, fun h => ⟨h, h.symm⟩⟩
    simp [heI, ha, Finset.sum_ite_eq]
  let g0 : TensorSpace d 2 := W1
  let g1 : TensorSpace d 2 := (d : ℂ) • Ws - W1
  let g2 : TensorSpace d 2 := ((d : ℂ) + 1) • Wo - (W1 + Ws)
  have hs1 : (inner ℂ Ws W1) = (d : ℂ) := by rw [← inner_conj_symm, h1s]; simp
  have ho1 : (inner ℂ Wo W1) = (d : ℂ) := by rw [← inner_conj_symm, h1o]; simp
  have hos : (inner ℂ Wo Ws) = (d : ℂ) := by rw [← inner_conj_symm, hso]; simp
  have hg11 : (inner ℂ g1 g1) = (d : ℂ) ^ 2 * ((d : ℂ) ^ 2 - 1) := by
    simp only [g1, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      h11, hss, h1s, hs1, map_natCast]; ring
  have hg22 : (inner ℂ g2 g2) = (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) - 1) * ((d : ℂ) + 2) := by
    simp only [g2, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, h11, hss, hoo, h1s, hs1, h1o, ho1, hso, hos,
      map_add, map_natCast, map_one]; ring
  have hnorm0 : 0 < ‖g0‖ := norm_pos_iff.mpr fun h => by
    change W1 = 0 at h; rw [h, inner_zero_left] at h11
    have : (d : ℝ) ^ 2 = 0 := by exact_mod_cast h11.symm
    nlinarith
  have hnorm1 : 0 < ‖g1‖ := norm_pos_iff.mpr fun h => by
    rw [h, inner_zero_left] at hg11
    have : (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) = 0 := by exact_mod_cast hg11.symm
    have hpos : 0 < (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) := mul_pos (by nlinarith) (by nlinarith)
    linarith
  have hnorm2 : 0 < ‖g2‖ := norm_pos_iff.mpr fun h => by
    rw [h, inner_zero_left] at hg22
    have : (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) - 1) * ((d : ℝ) + 2) = 0 := by
      exact_mod_cast hg22.symm
    have hpos : 0 < (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) - 1) * ((d : ℝ) + 2) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    linarith
  have ho01 : (inner ℂ g0 g1) = 0 := by
    simp only [g0, g1, inner_sub_right, inner_smul_right, h11, h1s]; ring
  have ho02 : (inner ℂ g0 g2) = 0 := by
    simp only [g0, g2, inner_sub_right, inner_add_right, inner_smul_right, h11, h1s, h1o]; ring
  have ho12 : (inner ℂ g1 g2) = 0 := by
    simp only [g1, g2, inner_sub_left, inner_sub_right, inner_add_right, inner_smul_left,
      inner_smul_right, h11, hss, h1s, hs1, h1o, hso, map_natCast]; ring
  let f : Fin 3 → TensorSpace d 2 := ![((‖g0‖ : ℂ)⁻¹) • g0, ((‖g1‖ : ℂ)⁻¹) • g1,
    ((‖g2‖ : ℂ)⁻¹) • g2]
  have horth_f : Orthonormal ℂ f := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [f, norm_smul, inv_mul_cancel₀ hnorm0.ne',
        inv_mul_cancel₀ hnorm1.ne', inv_mul_cancel₀ hnorm2.ne']
    · fin_cases i <;> fin_cases j <;>
        simp_all [f, inner_smul_left, inner_smul_right, inner_eq_zero_symm.mp ho01,
          inner_eq_zero_symm.mp ho02, inner_eq_zero_symm.mp ho12]
  have hKR : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMW1 : momentOp 2 U W1 = W1 := by
    simp only [momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, W1,
      tensorPowerOp_walledPermVec _ 1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR, one_smul]
  have hMWs : momentOp 2 U Ws = Ws := by
    simp only [momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, Ws,
      tensorPowerOp_walledPermVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR, one_smul]
  have hMWo : momentOp 2 U Wo = Wo := by
    have hO : ∀ a : Fin K, tensorPowerOp 2 (U a).1 Wo = Wo := fun a => by
      rcases horth a with ⟨hr, hOOt⟩
      have hrow : ∀ i₁ i₂ : Fin d, ∑ c : Fin d, (U a).1 i₁ c * (U a).1 i₂ c =
          if i₁ = i₂ then 1 else 0 := fun i₁ i₂ => by
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hOOt i₁) i₂
      ext p
      simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, tensorPowerMatrix,
        Matrix.of_apply, Wo, Fin.prod_univ_two, hr, mul_ite, mul_one, mul_zero,
        Fintype.sum_prod_type]
      have hsumI : ∀ i₁ i₂ : Fin d,
          (∑ I : Fin 2 → Fin d, if I 0 = I 1 then (U a).1 i₁ (I 0) * (U a).1 i₂ (I 1) else 0) =
          if i₁ = i₂ then 1 else 0 := fun i₁ i₂ => by
        rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
        simp [heI, Finset.sum_ite_eq, hrow]
      have hfac : (∑ I : Fin 2 → Fin d, ∑ J : Fin 2 → Fin d,
          if I 0 = I 1 ∧ J 0 = J 1 then
            (U a).1 (p.1 0) (I 0) * (U a).1 (p.1 1) (I 1) *
              ((U a).1 (p.2 0) (J 0) * (U a).1 (p.2 1) (J 1)) else 0) =
          (∑ I : Fin 2 → Fin d, if I 0 = I 1 then
            (U a).1 (p.1 0) (I 0) * (U a).1 (p.1 1) (I 1) else 0) *
          (∑ J : Fin 2 → Fin d, if J 0 = J 1 then
            (U a).1 (p.2 0) (J 0) * (U a).1 (p.2 1) (J 1) else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hI : I 0 = I 1
        · simp only [hI, true_and, ↓reduceIte, Finset.mul_sum, mul_ite, mul_zero]
        · simp only [hI, false_and, ↓reduceIte, Finset.sum_const_zero, zero_mul]
      rw [hfac, hsumI, hsumI]
      by_cases h1 : p.1 0 = p.1 1 <;> by_cases h2 : p.2 0 = p.2 1 <;> simp [h1, h2]
    simp only [momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, hO, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hKR, one_smul]
  refine hbessel f horth_f fun i => ?_
  fin_cases i <;> simp [f, g0, g1, g2, hMW1, hMWs, hMWo]

private lemma stdPerm_two_fixed {d K : ℕ} (hd1 : 1 ≤ d) (hK : 1 ≤ K)
    (σ : Fin K → Equiv.Perm (Fin (d + 1))) :
    let U : Fin K → Matrix.unitaryGroup (Fin d) ℂ := fun a => stdPermUnitary d (σ a)
    let Wo : TensorSpace d 2 := WithLp.toLp 2 fun p =>
      if p.1 0 = p.1 1 ∧ p.2 0 = p.2 1 then 1 else 0
    let Δ4 : TensorSpace d 2 := WithLp.toLp 2 fun p =>
      ((∑ x : Fin (d + 1), householderBasis d (p.1 0) x * householderBasis d (p.1 1) x *
        householderBasis d (p.2 0) x * householderBasis d (p.2 1) x : ℝ) : ℂ)
    momentOp 2 U Wo = Wo ∧ momentOp 2 U Δ4 = Δ4 := by
  intro U Wo Δ4
  let heI : (Fin 2 → Fin d) ≃ Fin d × Fin d :=
    { toFun := fun I => (I 0, I 1)
      invFun := fun ab i => if i = 0 then ab.1 else ab.2
      left_inv := fun I => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hKR : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨?_, ?_⟩
  · have h1 : ∀ a : Fin K, tensorPowerOp 2 (U a).1 Wo = Wo := fun a => by
      have ⟨hr, hOOt⟩ : IsRealOrthogonalMatrix (U a).1 := by
        simpa only [U, stdPermUnitary_val hd1] using (isRealOrthogonal_stdPerm hd1 _).1
      have hrow : ∀ i₁ i₂, ∑ c, (U a).1 i₁ c * (U a).1 i₂ c = if i₁ = i₂ then 1 else 0 :=
        fun i₁ i₂ => by
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hOOt i₁) i₂
      ext p
      simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, tensorPowerMatrix, Matrix.of_apply,
        Wo, Fin.prod_univ_two, hr, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
      have hs' : ∀ i₁ i₂, (∑ I : Fin 2 → Fin d,
          if I 0 = I 1 then (U a).1 i₁ (I 0) * (U a).1 i₂ (I 1) else 0) =
          if i₁ = i₂ then 1 else 0 := fun i₁ i₂ => by
        rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]; simp [heI, hrow]
      have hpr : ∑ I : Fin 2 → Fin d, ∑ J : Fin 2 → Fin d,
          (if I 0 = I 1 ∧ J 0 = J 1 then (U a).1 (p.1 0) (I 0) * (U a).1 (p.1 1) (I 1) *
            ((U a).1 (p.2 0) (J 0) * (U a).1 (p.2 1) (J 1)) else 0) =
          (∑ I : Fin 2 → Fin d,
            if I 0 = I 1 then (U a).1 (p.1 0) (I 0) * (U a).1 (p.1 1) (I 1) else 0) *
          (∑ J : Fin 2 → Fin d,
            if J 0 = J 1 then (U a).1 (p.2 0) (J 0) * (U a).1 (p.2 1) (J 1) else 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp_all
      rw [hpr, hs', hs']; split_ifs <;> simp_all
    simp [momentOp, h1, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR]
  · have hact : ∀ (τ : Equiv.Perm (Fin (d + 1))) (a : Fin d) (x : Fin (d + 1)),
        ∑ b : Fin d, stdPermReal d τ a b * householderBasis d b x =
        householderBasis d a (τ x) := fun τ a x => by
      simp only [stdPermReal, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hsub : ∀ y : Fin (d + 1),
          ∑ b : Fin d, householderBasis d a (τ y) * householderBasis d b y *
            householderBasis d b x =
          householderBasis d a (τ y) *
            ((if y = x then (1 : ℝ) else 0) - 1 / ((d : ℝ) + 1)) := fun y => by
        simp_rw [mul_assoc]; rw [← Finset.mul_sum, householderBasis_resolution hd1 y x, one_div]
      simp_rw [hsub, mul_sub]
      simp only [Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hz : ∑ y : Fin (d + 1), householderBasis d a (τ y) * (1 / ((d : ℝ) + 1)) = 0 := by
        rw [← Finset.sum_mul, Equiv.sum_comp τ, householderBasis_sum_zero hd1, zero_mul]
      rw [hz, sub_zero]
    have h1 : ∀ a : Fin K, tensorPowerOp 2 (U a).1 Δ4 = Δ4 := fun a => by
      ext p
      have hr : ∀ q : TensorIdx d 2,
          (tensorPowerOp 2 (stdPermMatrix d (σ a)) Δ4).ofLp q = Δ4.ofLp q := fun q => by
        simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, tensorPowerMatrix, Matrix.of_apply,
          Δ4, Fin.prod_univ_two, stdPermMatrix, Matrix.map_apply,
          Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Complex.star_def,
          Complex.conj_ofReal]
        norm_cast
        rw [Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _, Finset.sum_comm]
        have hstep : ∀ x : Fin (d + 1),
            ∑ r : TensorIdx d 2,
              stdPermReal d (σ a) (q.1 0) (r.1 0) * stdPermReal d (σ a) (q.1 1) (r.1 1) *
                (stdPermReal d (σ a) (q.2 0) (r.2 0) * stdPermReal d (σ a) (q.2 1) (r.2 1)) *
                (householderBasis d (r.1 0) x * householderBasis d (r.1 1) x *
                  householderBasis d (r.2 0) x * householderBasis d (r.2 1) x) =
            householderBasis d (q.1 0) (σ a x) * householderBasis d (q.1 1) (σ a x) *
              householderBasis d (q.2 0) (σ a x) * householderBasis d (q.2 1) (σ a x) :=
          fun x => by
            rw [← hact (σ a) (q.1 0) x, ← hact (σ a) (q.1 1) x, ← hact (σ a) (q.2 0) x,
              ← hact (σ a) (q.2 1) x, Fintype.sum_prod_type,
              ← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
            refine (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]).trans ?_
            have hf4 : ∀ g0 g1 g2 g3 : Fin d → ℝ,
                (∑ i, g0 i) * (∑ j, g1 j) * (∑ k, g2 k) * (∑ l, g3 l) =
                ∑ i, ∑ j, ∑ k, ∑ l, g0 i * g1 j * g2 k * g3 l := fun g0 g1 g2 g3 => by
              rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum (a := g0 i), Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum (a := g0 i * g1 j), Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
            rw [hf4]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            simp only [heI, Equiv.coe_fn_symm_mk, ↓reduceIte, one_ne_zero]; ring
        simp_rw [hstep]
        exact Equiv.sum_comp (σ a) fun y => householderBasis d (q.1 0) y *
          householderBasis d (q.1 1) y * householderBasis d (q.2 0) y *
          householderBasis d (q.2 1) y
      simpa only [U, stdPermUnitary_val hd1] using hr p
    simp [momentOp, h1, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR]

private theorem stdPerm_framePotential_two_ge_four {d K : ℕ} (hd : 3 ≤ d) (hK : 1 ≤ K)
    (σ : Fin K → Equiv.Perm (Fin (d + 1)))
    (hbessel : ∀ (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) (f : Fin 4 → TensorSpace d 2),
      Orthonormal ℂ f → (∀ i : Fin 4, momentOp 2 U (f i) = f i) →
      (4 : ℝ) ≤ framePotential 2 U) :
    4 ≤ framePotential 2 (fun a => stdPermUnitary d (σ a)) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set U : Fin K → Matrix.unitaryGroup (Fin d) ℂ := fun a => stdPermUnitary d (σ a)
  let W1 := walledPermVec d 2 1
  let Ws := walledPermVec d 2 (Equiv.swap 0 1)
  let Wo : TensorSpace d 2 := WithLp.toLp 2 fun q =>
    if q.1 0 = q.1 1 ∧ q.2 0 = q.2 1 then (1 : ℂ) else 0
  -- Fourth singleton tensor `Δ4(I, J) = ∑_{x ∈ Fin (d+1)} v_{I 0}(x) v_{I 1}(x) v_{J 0}(x) v_{J
  -- 1}(x)`
  let Δ4 : TensorSpace d 2 := WithLp.toLp 2 fun q =>
    ((∑ x : Fin (d + 1), householderBasis d (q.1 0) x * householderBasis d (q.1 1) x *
      householderBasis d (q.2 0) x * householderBasis d (q.2 1) x : ℝ) : ℂ)
  let heI : (Fin 2 → Fin d) ≃ (Fin d × Fin d) :=
    { toFun := fun I => (I 0, I 1), invFun := fun q i => if i = 0 then q.1 else q.2,
      left_inv := fun I => by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ => rfl }
  have hres_diag : ∀ x : Fin (d + 1),
      ∑ a : Fin d, householderBasis d a x * householderBasis d a x =
        (d : ℝ) / ((d : ℝ) + 1) := fun x => by
    rw [householderBasis_resolution hd1 x x, if_pos rfl]
    field_simp [show ((d : ℝ) + 1) ≠ 0 by positivity]; ring
  have hWπΔ : ∀ π : Equiv.Perm (Fin 2), (inner ℂ (walledPermVec d 2 π) Δ4) =
      ∑ I : Fin 2 → Fin d, ((∑ x : Fin (d + 1), householderBasis d (I 0) x *
        householderBasis d (I 1) x * householderBasis d (I (π 0)) x *
        householderBasis d (I (π 1)) x : ℝ) : ℂ) := fun π => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Δ4, dotProduct, walledPermVec, Pi.star_apply, WithLp.ofLp_toLp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.sum_eq_single (I ∘ π) (fun J _ hJ => by simp [hJ])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [Function.comp_apply]
  have hW1Δ : (inner ℂ W1 Δ4) = ((d : ℂ) ^ 2) / ((d : ℂ) + 1) := by
    change (inner ℂ (walledPermVec d 2 1) Δ4) = _
    rw [hWπΔ 1]; simp only [Equiv.Perm.coe_one, id_eq]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
    have hr : ∑ a : Fin d, ∑ b : Fin d, ∑ x : Fin (d + 1),
        householderBasis d a x * householderBasis d b x *
          householderBasis d a x * householderBasis d b x = (d : ℝ) ^ 2 / ((d : ℝ) + 1) := by
      calc _ = ∑ x : Fin (d + 1),
            (∑ a : Fin d, householderBasis d a x * householderBasis d a x) *
            (∑ b : Fin d, householderBasis d b x * householderBasis d b x) := by
            rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin d))
              (t := Finset.univ (α := Fin (d + 1)))]
            refine Finset.sum_congr rfl fun x _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = ((d : ℝ) + 1) * ((d : ℝ) / ((d : ℝ) + 1)) ^ 2 := by simp [hres_diag, sq]
        _ = (d : ℝ) ^ 2 / ((d : ℝ) + 1) := by
            field_simp [show ((d : ℝ) + 1) ≠ 0 by positivity]
    have hce : (∑ a : Fin d, ∑ b : Fin d,
        ((∑ x : Fin (d + 1), householderBasis d (heI.symm (a, b) 0) x *
          householderBasis d (heI.symm (a, b) 1) x *
          householderBasis d (heI.symm (a, b) 0) x *
          householderBasis d (heI.symm (a, b) 1) x : ℝ) : ℂ)) =
        ((∑ a : Fin d, ∑ b : Fin d, ∑ x : Fin (d + 1),
          householderBasis d a x * householderBasis d b x *
          householderBasis d a x * householderBasis d b x : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hce, hr]; push_cast; rfl
  have hWsΔ : (inner ℂ Ws Δ4) = ((d : ℂ) ^ 2) / ((d : ℂ) + 1) := by
    rw [← hW1Δ]
    change (inner ℂ (walledPermVec d 2 (Equiv.swap 0 1)) Δ4) = (inner ℂ (walledPermVec d 2 1) Δ4)
    rw [hWπΔ (Equiv.swap 0 1), hWπΔ 1]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    push_cast; exact Finset.sum_congr rfl fun x _ => by ring
  have hWoΔ : (inner ℂ Wo Δ4) = ((d : ℂ) ^ 2) / ((d : ℂ) + 1) := by
    rw [← hW1Δ]
    change (inner ℂ Wo Δ4) = (inner ℂ (walledPermVec d 2 1) Δ4)
    rw [hWπΔ 1, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Wo, Δ4, dotProduct, Pi.star_apply, Equiv.Perm.coe_one, id_eq, (apply_ite star),
      star_one, star_zero, mul_ite, mul_one, mul_zero, Fintype.sum_prod_type]
    symm; rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]; symm
    calc _ = ∑ I : Fin 2 → Fin d, if I 0 = I 1 then ∑ J : Fin 2 → Fin d, if J 0 = J 1 then
          ((∑ x, householderBasis d (I 0) x * householderBasis d (I 1) x *
            householderBasis d (J 0) x * householderBasis d (J 1) x : ℝ) : ℂ) else 0 else 0 :=
          Finset.sum_congr rfl fun I _ => by by_cases hI : I 0 = I 1 <;> simp [hI]
      _ = ∑ a : Fin d, ∑ b : Fin d,
          ((∑ x, householderBasis d a x * householderBasis d a x *
            householderBasis d b x * householderBasis d b x : ℝ) : ℂ) := by
          rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
          simp only [heI, Equiv.coe_fn_symm_mk, ↓reduceIte, one_ne_zero,
            Finset.sum_ite_eq, Finset.mem_univ]
          refine Finset.sum_congr rfl fun a _ => by
            rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
            simp [heI, Finset.sum_ite_eq]
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          simp only [heI, Equiv.coe_fn_symm_mk, ↓reduceIte, one_ne_zero]
          congr 1; exact Finset.sum_congr rfl fun x _ => by ring
  have hΔΔ : (inner ℂ Δ4 Δ4) = (d : ℂ) * ((d : ℂ) ^ 2 - (d : ℂ) + 1) / ((d : ℂ) + 1) ^ 2 := by
    have hr : ∑ q : TensorIdx d 2,
        (∑ x : Fin (d + 1), householderBasis d (q.1 0) x * householderBasis d (q.1 1) x *
          householderBasis d (q.2 0) x * householderBasis d (q.2 1) x) ^ 2 =
        (d : ℝ) * ((d : ℝ) ^ 2 - (d : ℝ) + 1) / ((d : ℝ) + 1) ^ 2 := by
      calc _ = ∑ x : Fin (d + 1), ∑ y : Fin (d + 1),
            (∑ a : Fin d, householderBasis d a x * householderBasis d a y) ^ 4 := by
            simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => by
                have hsqI : (∑ I : Fin 2 → Fin d,
                    householderBasis d (I 0) x * householderBasis d (I 1) x *
                      (householderBasis d (I 0) y * householderBasis d (I 1) y)) =
                    (∑ a : Fin d, householderBasis d a x * householderBasis d a y) ^ 2 := by
                  rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type, sq, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by
                      simp only [heI, Equiv.coe_fn_symm_mk, ↓reduceIte, one_ne_zero]; ring
                rw [Fintype.sum_prod_type, show (∑ a : Fin d,
                    householderBasis d a x * householderBasis d a y) ^ 4 =
                  (∑ a : Fin d, householderBasis d a x * householderBasis d a y) ^ 2 *
                  (∑ a : Fin d, householderBasis d a x * householderBasis d a y) ^ 2 by ring,
                  ← hsqI, Finset.sum_mul]
                refine Finset.sum_congr rfl fun I _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by ring
        _ = ∑ x : Fin (d + 1), (((d : ℝ) / ((d : ℝ) + 1)) ^ 4 +
            (d : ℝ) * (-((d : ℝ) + 1)⁻¹) ^ 4) :=
            Finset.sum_congr rfl fun x _ => by
              simp_rw [householderBasis_resolution hd1 x]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
              have hoff : ∀ y ∈ Finset.univ.erase x,
                  ((if x = y then (1 : ℝ) else 0) - ((d : ℝ) + 1)⁻¹) ^ 4 =
                  (-((d : ℝ) + 1)⁻¹) ^ 4 := fun y hy => by
                rw [if_neg (Finset.ne_of_mem_erase hy).symm, zero_sub]
              rw [Finset.sum_congr rfl hoff, Finset.sum_const,
                Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin,
                Nat.add_sub_cancel, nsmul_eq_mul, if_pos rfl]
              congr 2; field_simp [show ((d : ℝ) + 1) ≠ 0 by positivity]; ring
        _ = (d : ℝ) * ((d : ℝ) ^ 2 - (d : ℝ) + 1) / ((d : ℝ) + 1) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
            field_simp [show ((d : ℝ) + 1) ≠ 0 by positivity]; ring
    have hcast : (inner ℂ Δ4 Δ4) = ((∑ q : TensorIdx d 2,
        (∑ x : Fin (d + 1), householderBasis d (q.1 0) x * householderBasis d (q.1 1) x *
          householderBasis d (q.2 0) x * householderBasis d (q.2 1) x) ^ 2 : ℝ) : ℂ) := by
      simp only [Δ4, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Complex.star_def, Complex.conj_ofReal]
      push_cast; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hcast, hr]; push_cast; rfl
  have h11 : (inner ℂ W1 W1) = (d : ℂ) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [W1, dotProduct, walledPermVec,
      (apply_ite star), Fintype.sum_prod_type, Fintype.card_fin, sq]
  have hss : (inner ℂ Ws Ws) = (d : ℂ) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Ws, dotProduct, walledPermVec,
      (apply_ite star), Fintype.sum_prod_type, Fintype.card_fin, sq]
  have hoo : (inner ℂ Wo Wo) = (d : ℂ) ^ 2 := by
    simp only [Wo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      (apply_ite star), star_one, star_zero, Fintype.sum_prod_type]
    have hfold : ∀ I J : Fin 2 → Fin d,
        (if I 0 = I 1 ∧ J 0 = J 1 then (1 : ℂ) else 0) *
          (if I 0 = I 1 ∧ J 0 = J 1 then (1 : ℂ) else 0) =
        if I 0 = I 1 ∧ J 0 = J 1 then 1 else 0 := fun I J => by split_ifs <;> simp
    simp_rw [hfold]
    have hc : (∑ I : Fin 2 → Fin d, if I 0 = I 1 then (1 : ℂ) else 0) = (d : ℂ) := by
      rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]; simp [heI, Finset.sum_ite_eq]
    have hJs : ∀ I : Fin 2 → Fin d,
        (∑ J : Fin 2 → Fin d, if I 0 = I 1 ∧ J 0 = J 1 then (1 : ℂ) else 0) =
        if I 0 = I 1 then (d : ℂ) else 0 := fun I => by by_cases h : I 0 = I 1 <;> simp [h, hc]
    refine (Finset.sum_congr rfl fun I _ => hJs I).trans ?_
    rw [sq, ← hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun I _ => by by_cases h : I 0 = I 1 <;> simp [h, hc]
  have h1s : (inner ℂ W1 Ws) = (d : ℂ) := by
    simp only [W1, Ws, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
      Pi.star_apply, (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
      Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
    have hiff : ∀ a b : Fin d,
        (heI.symm (a, b) = heI.symm (a, b) ∘ Equiv.swap 0 1) ↔ a = b := fun a b =>
      ⟨fun h => by simpa [heI] using congrFun h 0,
       fun h => by subst h; ext i; fin_cases i <;> rfl⟩
    simp [Equiv.Perm.coe_one, hiff, Finset.sum_ite_eq]
  have h1o : (inner ℂ W1 Wo) = (d : ℂ) := by
    simp only [W1, Wo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
      Pi.star_apply, Equiv.Perm.coe_one, Function.comp_id, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]; simp [heI, Finset.sum_ite_eq]
  have hso : (inner ℂ Ws Wo) = (d : ℂ) := by
    simp only [Ws, Wo, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
      Pi.star_apply, (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
      Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
    have ha : ∀ a b : Fin d, (a = b ∧ b = a) ↔ a = b := fun _ _ => ⟨And.left, fun h => ⟨h, h.symm⟩⟩
    simp [heI, ha, Finset.sum_ite_eq]
  have hs1 : (inner ℂ Ws W1) = (d : ℂ) := by rw [← inner_conj_symm, h1s]; simp
  have ho1 : (inner ℂ Wo W1) = (d : ℂ) := by rw [← inner_conj_symm, h1o]; simp
  have hos : (inner ℂ Wo Ws) = (d : ℂ) := by rw [← inner_conj_symm, hso]; simp
  have hdp1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show d + 1 ≠ 0 by omega)
  have hdp2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (show d + 2 ≠ 0 by omega)
  have hΔ1 : (inner ℂ Δ4 W1) = (d : ℂ) ^ 2 / ((d : ℂ) + 1) := by
    rw [← inner_conj_symm, hW1Δ]; simp
  have hΔs : (inner ℂ Δ4 Ws) = (d : ℂ) ^ 2 / ((d : ℂ) + 1) := by
    rw [← inner_conj_symm, hWsΔ]; simp
  have hΔo : (inner ℂ Δ4 Wo) = (d : ℂ) ^ 2 / ((d : ℂ) + 1) := by
    rw [← inner_conj_symm, hWoΔ]; simp
  -- 4 pairwise-orthogonal nonzero fixed vectors `g0, g1, g2, g3` (with exact
  -- `‖Δ4 - P_2^{O(d)} Δ4‖² = d(d - 1)(d - 2) / ((d + 1)(d + 2)) > 0` for `d ≥ 3`!)
  let g0 : TensorSpace d 2 := W1
  let g1 : TensorSpace d 2 := (d : ℂ) • Ws - W1
  let g2 : TensorSpace d 2 := ((d : ℂ) + 1) • Wo - W1 - Ws
  let g3 : TensorSpace d 2 :=
    Δ4 - ((d : ℂ) / (((d : ℂ) + 1) * ((d : ℂ) + 2))) • (W1 + Ws + Wo)
  have hg33 : (inner ℂ g3 g3) =
      (d : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) - 2) / (((d : ℂ) + 1) * ((d : ℂ) + 2)) := by
    simp only [g3, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hΔΔ, hW1Δ, hWsΔ, hWoΔ, hΔ1, hΔs, hΔo,
      h11, hss, hoo, h1s, hs1, h1o, ho1, hso, hos, map_div₀, map_mul, map_add, map_natCast,
      map_one, map_ofNat]
    field_simp [hdp1, hdp2]; ring
  have hn0 : 0 < ‖g0‖ := norm_pos_iff.mpr fun h => by
    change (inner ℂ g0 g0) = _ at h11; rw [h, inner_zero_left] at h11
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)) h11.symm
  have hn1 : 0 < ‖g1‖ := norm_pos_iff.mpr fun h => by
    have : (inner ℂ g1 g1) = (d : ℂ) ^ 2 * ((d : ℂ) ^ 2 - 1) := by
      simp only [g1, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        h11, hss, h1s, hs1, map_natCast]; ring
    rw [h, inner_zero_left] at this
    have h0 : (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) = 0 := by exact_mod_cast this.symm
    linarith [mul_pos (show (0 : ℝ) < (d : ℝ) ^ 2 by nlinarith)
      (show (0 : ℝ) < (d : ℝ) ^ 2 - 1 by nlinarith)]
  have hn2 : 0 < ‖g2‖ := norm_pos_iff.mpr fun h => by
    have : (inner ℂ g2 g2) = (d : ℂ) * ((d : ℂ) + 1) * ((d : ℂ) - 1) * ((d : ℂ) + 2) := by
      simp only [g2, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        h11, hss, hoo, h1s, hs1, h1o, ho1, hso, hos, map_add, map_natCast, map_one]; ring
    rw [h, inner_zero_left] at this
    have h0 : (d : ℝ) * ((d : ℝ) + 1) * ((d : ℝ) - 1) * ((d : ℝ) + 2) = 0 := by
      exact_mod_cast this.symm
    linarith [mul_pos (mul_pos (mul_pos (show (0 : ℝ) < d by linarith)
      (show (0 : ℝ) < d + 1 by linarith)) (show (0 : ℝ) < d - 1 by linarith))
      (show (0 : ℝ) < d + 2 by linarith)]
  have hn3 : 0 < ‖g3‖ := norm_pos_iff.mpr fun h => by
    rw [h, inner_zero_left] at hg33
    have hcast : (d : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) - 2) / (((d : ℂ) + 1) * ((d : ℂ) + 2)) =
        (((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) /
          (((d : ℝ) + 1) * ((d : ℝ) + 2)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast] at hg33
    have hr0 : (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) /
        (((d : ℝ) + 1) * ((d : ℝ) + 2)) = 0 := Complex.ofReal_eq_zero.mp hg33.symm
    have hpos : 0 < (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) /
        (((d : ℝ) + 1) * ((d : ℝ) + 2)) :=
      div_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)
    linarith
  have hW1_g3 : (inner ℂ W1 g3) = 0 := by
    simp only [g3, inner_sub_right, inner_smul_right, inner_add_right, hW1Δ, h11, h1s, h1o]
    field_simp [hdp1, hdp2]; ring
  have hWs_g3 : (inner ℂ Ws g3) = 0 := by
    simp only [g3, inner_sub_right, inner_smul_right, inner_add_right, hWsΔ, hs1, hss, hso]
    field_simp [hdp1, hdp2]; ring
  have hWo_g3 : (inner ℂ Wo g3) = 0 := by
    simp only [g3, inner_sub_right, inner_smul_right, inner_add_right, hWoΔ, ho1, hos, hoo]
    field_simp [hdp1, hdp2]; ring
  have ho01 : (inner ℂ g0 g1) = 0 := by
    simp only [g0, g1, inner_sub_right, inner_smul_right, h11, h1s]; ring
  have ho02 : (inner ℂ g0 g2) = 0 := by
    simp only [g0, g2, inner_sub_right, inner_smul_right, h11, h1s, h1o]; ring
  have ho12 : (inner ℂ g1 g2) = 0 := by
    simp only [g1, g2, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h11,
      hss, h1s, hs1, h1o, hso, map_natCast]; ring
  have ho13 : (inner ℂ g1 g3) = 0 := by
    simp only [g1, inner_sub_left, inner_smul_left, hW1_g3, hWs_g3, mul_zero, sub_zero]
  have ho23 : (inner ℂ g2 g3) = 0 := by
    simp only [g2, inner_sub_left, inner_smul_left, hW1_g3, hWs_g3, hWo_g3, mul_zero,
      sub_zero]
  let gv : Fin 4 → TensorSpace d 2 := fun i =>
    if i.1 = 0 then g0 else if i.1 = 1 then g1 else if i.1 = 2 then g2 else g3
  let f : Fin 4 → TensorSpace d 2 := fun i => ((‖gv i‖ : ℂ)⁻¹) • gv i
  have hgv_orth : ∀ i j : Fin 4, i.1 < j.1 → (inner ℂ (gv i) (gv j)) = 0 := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hlt
    change i < j at hlt
    rcases i with _ | _ | _ | i'
    · rcases j with _ | _ | _ | _ | j'
      · omega
      · exact ho01
      · exact ho02
      · exact hW1_g3
      · omega
    · rcases j with _ | _ | _ | _ | j'
      · omega
      · omega
      · exact ho12
      · exact ho13
      · omega
    · have hj3 : j = 3 := by omega
      subst hj3; exact ho23
    · omega
  have horth_f : Orthonormal ℂ f := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hni : ‖gv i‖ ≠ 0 := by
        rcases i with ⟨_ | _ | _ | _ | i', hi⟩
        · exact hn0.ne'
        · exact hn1.ne'
        · exact hn2.ne'
        · exact hn3.ne'
        · omega
      simp [f, norm_smul, inv_mul_cancel₀ hni]
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      have hij0 : (inner ℂ (gv i) (gv j)) = 0 :=
        (lt_or_gt_of_ne hne).elim (hgv_orth i j)
          (fun h => inner_eq_zero_symm.mp (hgv_orth j i h))
      simp [f, inner_smul_left, inner_smul_right, hij0]
  have hKR : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hMW1 : momentOp 2 U W1 = W1 := by
    simp only [momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, W1,
      tensorPowerOp_walledPermVec _ 1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR, one_smul]
  have hMWs : momentOp 2 U Ws = Ws := by
    simp only [momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, Ws,
      tensorPowerOp_walledPermVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR, one_smul]
  have hMWo : momentOp 2 U Wo = Wo := (stdPerm_two_fixed hd1 hK σ).1
  have hMΔ : momentOp 2 U Δ4 = Δ4 := (stdPerm_two_fixed hd1 hK σ).2
  refine hbessel U f horth_f fun i => ?_
  have hMgv : momentOp 2 U (gv i) = gv i := by
    rcases i with ⟨_ | _ | _ | _ | i', hi⟩
    · simp [gv, g0, hMW1]
    · simp [gv, g1, hMW1, hMWs]
    · simp [gv, g2, hMW1, hMWs, hMWo]
    · simp [gv, g3, hMW1, hMWs, hMWo, hMΔ]
    · omega
  simp [f, hMgv]

private lemma mat2_inv_of_det_ne_zero (p : ℕ) [Fact p.Prime]
    (a : {g : Matrix (Fin 2) (Fin 2) (ZMod p) // g.det ≠ 0}) :
    ∃ b : {g : Matrix (Fin 2) (Fin 2) (ZMod p) // g.det ≠ 0},
      b.1 * a.1 = 1 ∧ a.1 * b.1 = 1 := by
  let m : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    (a.1.det)⁻¹ • Matrix.of fun i j =>
      if i = 0 then (if j = 0 then a.1 1 1 else -a.1 0 1)
      else (if j = 0 then -a.1 1 0 else a.1 0 0)
  have hd2 : a.1.det = a.1 0 0 * a.1 1 1 - a.1 0 1 * a.1 1 0 := Matrix.det_fin_two a.1
  have hl : m * a.1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [m, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one,
        ↓reduceIte, smul_eq_mul] <;>
      field_simp [a.2] <;> rw [hd2] <;> ring
  have hr : a.1 * m = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [m, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one,
        ↓reduceIte, smul_eq_mul] <;>
      field_simp [a.2] <;> rw [hd2] <;> ring
  have hmd : m.det ≠ 0 :=
    left_ne_zero_of_mul_eq_one (by simpa [Matrix.det_mul] using congrArg Matrix.det hl)
  exact ⟨⟨m, hmd⟩, hl, hr⟩

private lemma steinberg_framePotential_two (p : ℕ) [Fact p.Prime] :
    let G := {g : Matrix (Fin 2) (Fin 2) (ZMod p) // g.det ≠ 0}
    let e := (Fintype.equivFin G).symm
    framePotential 2 (fun a => steinbergUnitary p (e a).1) = (p : ℝ) + 1 := by
  classical
  have hp_prime : p.Prime := Fact.out
  let G := {g : Matrix (Fin 2) (Fin 2) (ZMod p) // g.det ≠ 0}
  let e := (Fintype.equivFin G).symm
  let U : Fin (Fintype.card G) → Matrix.unitaryGroup (Fin p) ℂ :=
    fun a => steinbergUnitary p (e a).1
  have hK_pos : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨⟨1, by simp⟩⟩
  rcases (orthogonal_brauer_pseudodesign).2.1 p with ⟨K', rfl, e', _, hgap1, _, _⟩
  rcases frame_potential_and_sharp_pairwise_threshold (le_refl 1) hp_prime.one_le hK_pos
    (fun a => steinbergUnitary p (e' a).1) with ⟨_, _, heq1, _⟩
  have hfp1' : framePotential 1 (fun a => steinbergUnitary p (e' a).1) = 1 := by
    have hdes : IsExactUnitaryDesign 1 (fun a => steinbergUnitary p (e' a).1) :=
      sub_eq_zero.mp (norm_eq_zero.mp hgap1)
    simpa using heq1.mpr hdes
  have hdiff_g : ∀ g : G,
      ‖(steinbergUnitary p g.1).1.trace‖ ^ 4 - ‖(steinbergUnitary p g.1).1.trace‖ ^ 2 =
      if IsScalarMat2 p g.1 then (p : ℝ) ^ 4 - (p : ℝ) ^ 2 else 0 := fun g => by
    by_cases hsc : IsScalarMat2 p g.1
    · rw [if_pos hsc, (steinbergUnitary_eq_one_iff_scalar p g.2).mpr hsc]; simp
    · rw [if_neg hsc]
      rcases steinbergUnitary_trace_nonscalar p g.2 hsc with h | h | h <;> simp [h]
  have hcard_sc : (Finset.univ.filter fun g : G => IsScalarMat2 p g.1).card = p - 1 := by
    rw [← Fintype.card_subtype]
    let scMap : (ZMod p)ˣ → {g : G // IsScalarMat2 p g.1} := fun c =>
      ⟨⟨(c : ZMod p) • 1, by simp [c.ne_zero]⟩, ⟨(c : ZMod p), rfl⟩⟩
    have hbij : Function.Bijective scMap := by
      refine ⟨fun c₁ c₂ h => Units.ext ?_, fun ⟨g, s, hs⟩ => ?_⟩
      · have h00 := congrFun (congrFun (congrArg (fun x => x.1.1) h) 0) 0
        simpa only [scMap, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
          mul_one] using h00
      · have hs0 : s ≠ 0 := fun h0 => g.2 (by rw [hs, h0]; simp)
        exact ⟨Units.mk0 s hs0, Subtype.ext (Subtype.ext hs.symm)⟩
    exact (Fintype.card_congr (Equiv.ofBijective scMap hbij)).symm.trans
      (by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime])
  have hcard_G : Fintype.card G = (p - 1) * p * (p ^ 2 - 1) := by
    let R1 := {v : Fin 2 → ZMod p // v ≠ 0}
    have hR1 : Fintype.card R1 = p ^ 2 - 1 := by
      have hc0 := Fintype.card_subtype_compl (fun v : Fin 2 → ZMod p => v = 0)
      change Fintype.card {v : Fin 2 → ZMod p // ¬ v = 0} = _
      rw [hc0]; simp [ZMod.card]
    have hfib : ∀ v : R1,
        Fintype.card {w : Fin 2 → ZMod p // v.1 0 * w 1 - v.1 1 * w 0 ≠ 0} = p ^ 2 - p :=
      fun v => by
        have hcol : ∀ w : Fin 2 → ZMod p,
            v.1 0 * w 1 - v.1 1 * w 0 = 0 ↔ ∃ c : ZMod p, w = c • v.1 := fun w => by
          refine ⟨fun h => ?_, fun ⟨c, hc⟩ => by subst hc; simp; ring⟩
          by_cases hv0 : v.1 0 = 0
          · have hv1 : v.1 1 ≠ 0 := fun h1 => v.2 (by ext i; fin_cases i <;> assumption)
            have hw0 : w 0 = 0 := by
              rw [hv0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
              exact h.resolve_left hv1
            refine ⟨w 1 * (v.1 1)⁻¹, ?_⟩
            ext i; fin_cases i
            · simp [hw0, hv0]
            · simp [mul_assoc, inv_mul_cancel₀ hv1]
          · refine ⟨w 0 * (v.1 0)⁻¹, ?_⟩
            ext i; fin_cases i
            · simp [mul_assoc, inv_mul_cancel₀ hv0]
            · change w 1 = w 0 * (v.1 0)⁻¹ * v.1 1; apply mul_left_cancel₀ hv0
              rw [← mul_assoc, ← mul_assoc, mul_comm (v.1 0) (w 0), mul_assoc (w 0),
                mul_inv_cancel₀ hv0, mul_one, mul_comm (w 0)]
              linear_combination h
        have hs : Fintype.card {w : Fin 2 → ZMod p // v.1 0 * w 1 - v.1 1 * w 0 = 0} = p :=
          (Fintype.card_congr
            { toFun := fun c : ZMod p => ⟨c • v.1, (hcol _).mpr ⟨c, rfl⟩⟩
              invFun := fun w => ((hcol w.1).mp w.2).choose
              left_inv := fun c => by
                have h' := ((hcol (c • v.1)).mp ((hcol _).mpr ⟨c, rfl⟩)).choose_spec
                by_cases hv0 : v.1 0 = 0
                · have hv1 : v.1 1 ≠ 0 := fun h1 => v.2 (by ext i; fin_cases i <;> assumption)
                  exact mul_right_cancel₀ hv1 (by simpa using (congrFun h' 1).symm)
                · exact mul_right_cancel₀ hv0 (by simpa using (congrFun h' 0).symm)
              right_inv := fun ⟨w, hw⟩ => Subtype.ext ((hcol w).mp hw).choose_spec.symm
            }).symm.trans (ZMod.card p)
        have hc := Fintype.card_subtype_compl
          (fun w : Fin 2 → ZMod p => v.1 0 * w 1 - v.1 1 * w 0 = 0)
        change Fintype.card {w : Fin 2 → ZMod p // ¬ (v.1 0 * w 1 - v.1 1 * w 0 = 0)} = _
        rw [hc, hs]; simp [ZMod.card]
    let eG : G ≃ Σ v : R1, {w : Fin 2 → ZMod p // v.1 0 * w 1 - v.1 1 * w 0 ≠ 0} :=
      { toFun := fun g =>
          ⟨⟨fun j => g.1 0 j, fun h0 => g.2 (by
            rw [Matrix.det_fin_two, congrFun h0 0, congrFun h0 1]; simp)⟩,
           ⟨fun j => g.1 1 j, by simpa [Matrix.det_fin_two] using g.2⟩⟩
        invFun := fun ⟨v, w⟩ =>
          ⟨Matrix.of fun i j => if i = 0 then v.1 j else w.1 j,
           by simpa [Matrix.det_fin_two] using w.2⟩
        left_inv := fun ⟨_, _⟩ => by apply Subtype.ext; ext i j; fin_cases i <;> rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by ext j <;> rfl }
    rw [Fintype.card_congr eG, Fintype.card_sigma]; simp_rw [hfib]
    simp only [Finset.sum_const, Finset.card_univ, hR1, smul_eq_mul]
    have hpsq : p ^ 2 - p = (p - 1) * p := by
      have hp1 : 1 ≤ p := hp_prime.one_le
      have hpp : p ≤ p ^ 2 := by nlinarith
      zify [hp1, hpp]; ring
    rw [hpsq]; ring
  have hdiff_sum : ∑ g : G,
      (‖(steinbergUnitary p g.1).1.trace‖ ^ 4 - ‖(steinbergUnitary p g.1).1.trace‖ ^ 2) =
      (Fintype.card G : ℝ) * (p : ℝ) := by
    simp_rw [hdiff_g, ← Finset.sum_filter, Finset.sum_const, hcard_sc, nsmul_eq_mul, hcard_G]
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hp1 : 1 ≤ p ^ 2 := by nlinarith
    push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub hp1]; ring
  have hfp1 : framePotential 1 U = 1 := by
    let F : G → G → ℝ := fun x y =>
      ‖(star (steinbergUnitary p x.1).1 * (steinbergUnitary p y.1).1).trace‖ ^ (2 * 1)
    have hF : ∀ f : Fin (Fintype.card G) ≃ G,
        (∑ a : Fin (Fintype.card G), ∑ b : Fin (Fintype.card G), F (f a) (f b)) =
        ∑ x : G, ∑ y : G, F x y := fun f => by
      refine (Equiv.sum_comp f fun x => ∑ b, F x (f b)).trans
        (Finset.sum_congr rfl fun x _ => Equiv.sum_comp f (F x))
    have hseq : (∑ a, ∑ b, F (e a) (e b)) = ∑ a, ∑ b, F (e' a) (e' b) :=
      (hF e).trans (hF e').symm
    rw [← hfp1']
    exact congrArg (((Fintype.card G : ℝ) ^ 2)⁻¹ * ·) hseq
  suffices hsub : framePotential 2 U - framePotential 1 U = (p : ℝ) by linarith
  have hrow : ∀ a : Fin (Fintype.card G),
      ∑ b : Fin (Fintype.card G),
        (‖(star (U a).1 * (U b).1).trace‖ ^ 4 - ‖(star (U a).1 * (U b).1).trace‖ ^ 2) =
      (Fintype.card G : ℝ) * (p : ℝ) := fun a => by
    rcases mat2_inv_of_det_ne_zero p (e a) with ⟨bi, hl, hr⟩
    rw [← Equiv.sum_comp e.symm]
    have hmul_a : ∀ g : G, star (U a).1 * (U (e.symm g)).1 =
        (steinbergUnitary p (bi.1 * g.1)).1 := fun g => by
      simp only [U, Equiv.apply_symm_apply, steinbergUnitary_star p hl,
        steinbergUnitary_mul p bi.2 g.2]
    simp_rw [hmul_a]
    let lmul : G ≃ G :=
      { toFun := fun g => ⟨bi.1 * g.1, by rw [Matrix.det_mul]; exact mul_ne_zero bi.2 g.2⟩
        invFun := fun g => ⟨(e a).1 * g.1, by rw [Matrix.det_mul]; exact mul_ne_zero (e a).2 g.2⟩
        left_inv := fun g => Subtype.ext (by dsimp only; rw [← mul_assoc, hr, one_mul])
        right_inv := fun g => Subtype.ext (by dsimp only; rw [← mul_assoc, hl, one_mul]) }
    exact (Equiv.sum_comp lmul fun g : G =>
      ‖(steinbergUnitary p g.1).1.trace‖ ^ 4 - ‖(steinbergUnitary p g.1).1.trace‖ ^ 2).trans
      hdiff_sum
  have hGR : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hK_pos
  have hsub1 : framePotential 2 U - framePotential 1 U =
      ((Fintype.card G : ℝ) ^ 2)⁻¹ * ∑ a : Fin (Fintype.card G), ∑ b : Fin (Fintype.card G),
        (‖(star (U a).1 * (U b).1).trace‖ ^ 4 - ‖(star (U a).1 * (U b).1).trace‖ ^ 2) := by
    unfold framePotential
    simp only [show 2 * 2 = 4 from rfl, show 2 * 1 = 2 from rfl,
      ← mul_sub, ← Finset.sum_sub_distrib]
  rw [hsub1]; simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hGR.ne']

/-- **Theorem 4 (Compact symplectic pseudodesigns, Brauer/partition-algebra frame-potential
barriers, exact `PGL₂(𝔽_p)` and `S_{p+1}` second frame potentials, and Dyson transpose-trace
classification).**
1. **Symplectic Brauer pseudodesigns (`USp(2p) ⊂ U(2p)`)**: For every `K ≥ 1`, `t ≥ 1`, and prime
   `p > 2K (1 + 8K)^{2t}`, `V = symplecticSteinbergEnsemble p K` is an injective `K`-element subset
   of `USp(2p) ⊂ U(2p)` of dimension `d = 2p` satisfying `w_t(I, J) = 1` on `freeAltLocus K t`,
   `‖w_t(I, J)‖ ≤ 2 / d` for every `(I, J) ∉ freeAltLocus K t`, exact failure
   `‖momentOp t V - haarMomentOp (2 * p) t‖ = 1` for every `t ≥ 2`, and strict non-orthogonality
   `‖transposeSelfTrace (V 0).1‖² = 49 / 625 < 1` (whereas `transposeSelfTrace O = 1` for every
   real orthogonal `O ∈ O(d)` and `transposeSelfTrace (i • O) = -1` for purely imaginary `i O`).
2. **Universal Brauer second-frame-potential barriers**: `framePotential 2 U ≥ 3` for every
   nonempty real orthogonal family `U : Fin K → O(d)` (`d ≥ 2`) and `framePotential 2 V ≥ 3` for
   every nonempty compact symplectic family `V : Fin K → USp(2m)` (`m ≥ 2`), strictly above the
   Haar value `2! = 2`.
3. **Fourth singleton partition-algebra invariant and exact group frame potentials**: For every
   `d ≥ 3` and every nonempty subset `U` of `stdPermUnitary d (S_{d+1})` (in particular every
   Steinberg subset for any odd prime `p ≥ 3`), `framePotential 2 U ≥ 4 > 3 > 2`; on the full
   symmetric group `S_{d+1}` (`d ≥ 3`), `framePotential 2 (stdPermUnitary d) = 4` identically; and
   for every prime `p`, the full `PGL₂(𝔽_p)` Steinberg ensemble has exact second frame potential
   `framePotential 2 (ρ_p(PGL₂(𝔽_p))) = p + 1` (equaling `3` at `p = 2`, `4` at `p = 3` where
   `PGL₂(𝔽_3) ≅ S_4`, and strictly exceeding `4` for every prime `p ≥ 5`). -/
theorem symplectic_pseudodesign_and_frame_potentials :
    (∀ (K t p : ℕ) [Fact p.Prime], 1 ≤ K → 1 ≤ t → 2 * K * (1 + 8 * K) ^ (2 * t) < p →
      let V := symplecticSteinbergEnsemble p K
      Function.Injective V ∧
      (∀ a : Fin K, IsCompactSymplecticMatrix (V a).1) ∧
      (∀ I J : Fin t → Fin K, (I, J) ∈ freeAltLocus K t → wordTrace t V I J = 1) ∧
      (∀ I J : Fin t → Fin K, (I, J) ∉ freeAltLocus K t →
        ‖wordTrace t V I J‖ ≤ 2 / (2 * (p : ℝ))) ∧
      (2 ≤ t → ‖momentOp t V - haarMomentOp (2 * p) t‖ = 1) ∧
      (∀ hK0 : 0 < K, ‖transposeSelfTrace (V ⟨0, hK0⟩).1‖ ^ 2 = 49 / 625)) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ O : Matrix (Fin d) (Fin d) ℂ,
      IsRealOrthogonalMatrix O →
        transposeSelfTrace O = 1 ∧ transposeSelfTrace (Complex.I • O) = -1) ∧
    (∀ {d K : ℕ}, 2 ≤ d → 1 ≤ K → ∀ U : Fin K → Matrix.unitaryGroup (Fin d) ℂ,
      (∀ a : Fin K, IsRealOrthogonalMatrix (U a).1) → 3 ≤ framePotential 2 U) ∧
    (∀ {m K : ℕ}, 2 ≤ m → 1 ≤ K → ∀ V : Fin K → Matrix.unitaryGroup (Fin (2 * m)) ℂ,
      (∀ a : Fin K, IsCompactSymplecticMatrix (V a).1) → 3 ≤ framePotential 2 V) ∧
    (∀ {d K : ℕ}, 3 ≤ d → 1 ≤ K → ∀ σ : Fin K → Equiv.Perm (Fin (d + 1)),
      4 ≤ framePotential 2 (fun a => stdPermUnitary d (σ a))) ∧
    (∀ (d : ℕ), 3 ≤ d →
      let e := (Fintype.equivFin (Equiv.Perm (Fin (d + 1)))).symm
      framePotential 2 (fun a => stdPermUnitary d (e a)) = 4) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      let G := {g : Matrix (Fin 2) (Fin 2) (ZMod p) // g.det ≠ 0}
      let e := (Fintype.equivFin G).symm
      framePotential 2 (fun a => steinbergUnitary p (e a).1) = (p : ℝ) + 1) := by
  -- Helper: if `M` fixes an orthonormal family `f : Fin r → TensorSpace d 2`, then
  -- `r ≤ framePotential 2 U` (Bessel inequality + `‖M‖_HS² = framePotential 2 U`)
  have hbessel_fp : ∀ {d K r : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K)
      (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ)
      (f : Fin r → TensorSpace d 2), Orthonormal ℂ f →
      (∀ i : Fin r, momentOp 2 U (f i) = f i) → (r : ℝ) ≤ framePotential 2 U := by
    intro d K r hd hK U f horth_f hfix_f
    set M := momentOp 2 U
    -- `framePotential 2 U = ∑ q, ‖M (std_basis q)‖²` and for each `q`,
    -- `∑ i, ‖⟪f i, M (std_basis q)⟫‖² ≤ ‖M (std_basis q)‖²`, while
    -- `∑ q, ‖⟪M* (f i), std_basis q⟫‖² = ‖M* (f i)‖² = ‖f i‖² = 1` (since `M` is contraction and
    -- `⟪f i, M* (f i)⟫ = 1`!)
    have hM_sa_fix : ∀ i : Fin r, 1 ≤ ‖M.adjoint (f i)‖ ^ 2 := fun i => by
      have hip : (inner ℂ (f i) (M.adjoint (f i))) = 1 := by
        rw [ContinuousLinearMap.adjoint_inner_right, hfix_f i,
          inner_self_eq_norm_sq_to_K, horth_f.1 i]; simp
      have hcs := @norm_inner_le_norm ℂ _ _ _ _ (f i) (M.adjoint (f i))
      rw [hip, norm_one, horth_f.1 i, one_mul] at hcs
      nlinarith
    let eb : TensorIdx d 2 → TensorSpace d 2 := fun q => EuclideanSpace.single q 1
    have hparseval : ∀ w : TensorSpace d 2, ∑ q : TensorIdx d 2,
      ‖(inner ℂ w (eb q))‖ ^ 2 = ‖w‖ ^ 2 :=
      fun w => by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun q _ => by
          simp [eb, EuclideanSpace.inner_single_right]
    calc (r : ℝ) = ∑ _i : Fin r, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin r, ‖M.adjoint (f i)‖ ^ 2 := Finset.sum_le_sum fun i _ => hM_sa_fix i
      _ = ∑ i : Fin r, ∑ q : TensorIdx d 2, ‖(inner ℂ (M.adjoint (f i)) (eb q))‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => (hparseval _).symm
      _ = ∑ q : TensorIdx d 2, ∑ i : Fin r, ‖(inner ℂ (f i) (M (eb q)))‖ ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun i _ => by rw [ContinuousLinearMap.adjoint_inner_left]
      _ ≤ ∑ q : TensorIdx d 2, ‖M (eb q)‖ ^ 2 :=
          Finset.sum_le_sum fun q _ => horth_f.sum_inner_products_le (M (eb q))
      _ = hsNormSq M := by
          simp only [hsNormSq, eb, EuclideanSpace.norm_sq_eq]
      _ = framePotential 2 U := by
          have h1 := (frame_potential_and_sharp_pairwise_threshold (by omega : 1 ≤ 2) hd hK U).1
          have hP2 : hsNormSq (haarMomentOp d 2) = 2 := by
            simpa using (schur_weyl_haar_fixed_space hd).2.2.2
          rcases haarMomentOp_isOrthogonalProjection d 2 with ⟨hsa2, hpid2, _, _, hmom2⟩
          have hpy : hsNormSq M = hsNormSq (M - haarMomentOp d 2) + hsNormSq (haarMomentOp d 2) :=
            by
            simp only [hsNormSq, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            set eq := EuclideanSpace.single q (1 : ℂ)
            have ho : (inner ℂ ((M - haarMomentOp d 2) eq) (haarMomentOp d 2 eq)) = 0 := by
              have hPa : (haarMomentOp d 2).adjoint = haarMomentOp d 2 := by
                rw [← ContinuousLinearMap.star_eq_adjoint, hsa2]
              rw [sub_apply, inner_sub_left,
                ← ContinuousLinearMap.adjoint_inner_right M,
                ← ContinuousLinearMap.adjoint_inner_right (haarMomentOp d 2),
                hPa, ← clm_mul_apply, ← clm_mul_apply, hpid2]
              have hMst : M.adjoint * haarMomentOp d 2 = haarMomentOp d 2 := by
                rw [← ContinuousLinearMap.star_eq_adjoint]
                have := congrArg star (hmom2 hK U).2.1
                rwa [star_mul, hsa2] at this
              rw [hMst, sub_self]
            have hsp : M eq = (M - haarMomentOp d 2) eq + haarMomentOp d 2 eq := by
              simp [sub_apply]
            conv_lhs => rw [hsp]
            have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
            linarith
          rw [hpy, h1, hP2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K t p hp_fact hK ht hp
    have hp_prime : p.Prime := Fact.out
    have hp2 : 2 ≤ p := hp_prime.two_le
    rcases (orthogonal_brauer_pseudodesign).1 K t p hK ht hp with
      ⟨hinjU, horthU, _, honU, hoffU, _⟩
    set U := sanovSteinbergEnsemble p K
    set V := symplecticSteinbergEnsemble p K
    have hkron_prod : ∀ I J : Fin t → Fin K,
        (List.ofFn fun r : Fin t => star (V (I r)).1 * (V (J r)).1).prod =
        kroneckerTwo
          ((List.ofFn fun r : Fin t =>
            star (su2SympGen (I r).1) * su2SympGen (J r).1).prod)
          ((List.ofFn fun r : Fin t => star (U (I r)).1 * (U (J r)).1).prod) := fun I J => by
      have hkaux : ∀ (m : ℕ) (I' J' : Fin m → Fin K),
          (List.ofFn fun r : Fin m => star (V (I' r)).1 * (V (J' r)).1).prod =
          kroneckerTwo
            ((List.ofFn fun r : Fin m =>
              star (su2SympGen (I' r).1) * su2SympGen (J' r).1).prod)
            ((List.ofFn fun r : Fin m => star (U (I' r)).1 * (U (J' r)).1).prod) := by
        intro m; induction m with
        | zero => intro _ _; simp [kroneckerTwo_one hp_prime.pos]
        | succ s ihs =>
          intro I' J'
          rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
            List.ofFn_succ, List.prod_cons,
            ihs (fun r : Fin s => I' r.succ) (fun r : Fin s => J' r.succ)]
          simp only [V, symplecticSteinbergEnsemble_val, kroneckerTwo_star]
          rw [← kroneckerTwo_mul hp_prime.pos, ← kroneckerTwo_mul hp_prime.pos]
      exact hkaux t I J
    have hinjV : Function.Injective V := fun a b hab => by
      by_contra hne
      have h1 : star (V a).1 * (V b).1 = 1 := by
        rw [hab]; exact Matrix.mem_unitaryGroup_iff'.mp (V b).2
      simp only [V, symplecticSteinbergEnsemble_val, kroneckerTwo_star,
        kroneckerTwo_mul hp_prime.pos] at h1
      set Q := star (su2SympGen a.1) * su2SympGen b.1
      set A := star (U a).1 * (U b).1
      have hQ00 : Q 0 0 ≠ 0 ∨ Q 0 1 ≠ 0 := by
        have hQu : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
          Submonoid.mul_mem _ (Unitary.star_mem (su2SympGen_mem_SU2 a.1).1)
            (su2SympGen_mem_SU2 b.1).1
        by_contra hall
        rw [not_or, not_not, not_not] at hall
        have h00u := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hQu) 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_two, hall.1, hall.2] at h00u
      rcases hQ00 with h00 | h01
      · -- Block `(0, 0)` of `kroneckerTwo Q A = 1` gives `Q 0 0 • A = 1`, so `A` is scalar
        have hA : ∀ i j : Fin p, Q 0 0 * A i j = if i = j then 1 else 0 := fun i j => by
          have := congrFun (congrFun h1 ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
          simpa [V, symplecticSteinbergEnsemble_val, kroneckerTwo_star,
            kroneckerTwo_mul hp_prime.pos,
            kroneckerTwo, hp_prime.pos, i.2, j.2, Nat.mod_eq_of_lt i.2,
            Nat.mod_eq_of_lt j.2, Matrix.one_apply, Fin.ext_iff] using this
        have htrA : ‖A.trace‖ = (p : ℝ) := by
          have hc : ‖Q 0 0‖ = 1 := by
            have h01' : Q 0 1 = 0 := by
              have := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨p, by omega⟩
              simp only [kroneckerTwo, Matrix.of_apply, hp_prime.pos, ↓reduceDIte,
                Nat.mod_eq_of_lt hp_prime.pos, Nat.mod_self, show ¬ (p < p) by omega,
                Matrix.one_apply, Fin.ext_iff, show ¬ (0 = p) by omega, ↓reduceIte] at this
              have hA00 : A ⟨0, hp_prime.pos⟩ ⟨0, hp_prime.pos⟩ ≠ 0 :=
                right_ne_zero_of_mul_eq_one (by simpa using hA ⟨0, hp_prime.pos⟩ ⟨0, hp_prime.pos⟩)
              exact (mul_eq_zero.mp this).resolve_right hA00
            have hQu : Q ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
              Submonoid.mul_mem _ (Unitary.star_mem (su2SympGen_mem_SU2 a.1).1)
                (su2SympGen_mem_SU2 b.1).1
            have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hQu) 0) 0
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h01', star_zero,
              mul_zero, add_zero, Matrix.one_apply_eq] at this
            apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
            rw [one_pow]; have h1 := RCLike.mul_conj (Q 0 0)
            rw [← RCLike.star_def, this] at h1
            exact Complex.ofReal_injective (by simpa using h1.symm)
          have hsum : Q 0 0 * A.trace = (p : ℂ) := by
            simp [Matrix.trace, Matrix.diag, Finset.mul_sum, hA]
          have := congrArg norm hsum
          rwa [norm_mul, hc, one_mul, Complex.norm_natCast] at this
        -- Contradicts `‖wordTrace 1 U (const a) (const b)‖ ≤ 1 / p`!
        have hw_ne : ((fun _ : Fin t => a), (fun r : Fin t => if r.1 = 0 then b else a)) ∉
            freeAltLocus K t := by
          simp only [freeAltLocus, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases t with _ | s; · omega
          have htail : ∀ m : ℕ, freeReduce (altWord m (fun _ => a) (fun _ => a)) = [] := by
            intro m; induction m with
            | zero => rfl
            | succ s' ih =>
              have hcons : altWord (s' + 1) (fun _ => a) (fun _ => a) =
                  (a, false) :: (a, true) :: altWord s' (fun _ => a) (fun _ => a) := by
                simp [altWord, List.ofFn_succ]
              rw [hcons, freeReduce, List.foldr_cons, List.foldr_cons]
              change freeStep (a, false) (freeStep (a, true) (freeReduce _)) = []
              rw [ih]; simp [freeStep]
          have hhead : altWord (s + 1) (fun _ => a) (fun r => if r.1 = 0 then b else a) =
              (a, false) :: (b, true) :: altWord s (fun _ => a) (fun _ => a) := by
            simp [altWord, List.ofFn_succ]
          rw [hhead, freeReduce, List.foldr_cons, List.foldr_cons]
          change freeStep (a, false) (freeStep (b, true) (freeReduce _)) ≠ []
          rw [htail s]; simp [freeStep, hne]
        have hbd := hoffU (fun _ => a) (fun r => if r.1 = 0 then b else a) hw_ne
        have hprodU : (List.ofFn fun r : Fin t =>
            star (U a).1 * (U (if r.1 = 0 then b else a)).1).prod = A := by
          rcases t with _ | s; · omega
          have hones : (List.ofFn fun _ : Fin s => star (U a).1 * (U a).1).prod = 1 := by
            simp [Matrix.mem_unitaryGroup_iff'.mp (U a).2]
          simp [List.ofFn_succ, A]
        simp only [wordTrace, hprodU, normalizedTrace, norm_mul, norm_inv,
          Complex.norm_natCast, htrA] at hbd
        have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        rw [inv_mul_cancel₀ (by positivity)] at hbd
        have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      · -- Block `(0, 1)` of `kroneckerTwo Q A = 1` gives `Q 0 1 * A i j = 0`, so `A = 0`,
        -- impossible!
        have := congrFun (congrFun h1 ⟨0, by omega⟩) ⟨p, by omega⟩
        simp only [kroneckerTwo, Matrix.of_apply, hp_prime.pos, ↓reduceDIte,
          Nat.mod_eq_of_lt hp_prime.pos, Nat.mod_self, show ¬ (p < p) by omega,
          Matrix.one_apply, Fin.ext_iff, show ¬ (0 = p) by omega, ↓reduceIte] at this
        have hA0 : A = 0 := by
          ext i j
          have hij := congrFun (congrFun h1 ⟨i.1, by omega⟩) ⟨p + j.1, by omega⟩
          simp only [kroneckerTwo, Matrix.of_apply, hp_prime.pos, ↓reduceDIte, i.2,
            show ¬ (p + j.1 < p) by omega, ↓reduceIte, Nat.mod_eq_of_lt i.2, Nat.add_mod_left,
            Nat.mod_eq_of_lt j.2, Matrix.one_apply, Fin.ext_iff,
            show ¬ (i.1 = p + j.1) by omega] at hij
          exact (mul_eq_zero.mp hij).resolve_left h01
        have hAu : A ∈ Matrix.unitaryGroup (Fin p) ℂ :=
          Submonoid.mul_mem _ (Unitary.star_mem (U a).2) (U b).2
        have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hAu) ⟨0, hp_prime.pos⟩)
          ⟨0, hp_prime.pos⟩
        simp [hA0] at this
    have hsymp : ∀ a : Fin K, IsCompactSymplecticMatrix (V a).1 := fun a =>
      by change IsCompactSymplecticMatrix (symplecticSteinbergEnsemble p K a).1
         rw [symplecticSteinbergEnsemble_val]
         exact kroneckerTwo_symplectic hp_prime.pos (su2SympGen_mem_SU2 a.1).1
           (su2SympGen_mem_SU2 a.1).2 (U a).2 (horthU a)
    -- Any reduced-trivial word over `SU(2)` evaluates to `1`
    have honV : ∀ I J : Fin t → Fin K, (I, J) ∈ freeAltLocus K t → wordTrace t V I J = 1 :=
      fun I J hmem => by
        simp only [freeAltLocus, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        let qLet : Fin K × Bool → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
          if x.2 then su2SympGen x.1.1 else star (su2SympGen x.1.1)
        have hstep_q : ∀ (x : Fin K × Bool) (ys : List (Fin K × Bool)),
            ((freeStep x ys).map qLet).prod = qLet x * (ys.map qLet).prod := fun x ys => by
          cases ys with
          | nil => simp [freeStep]
          | cons y ys =>
            simp only [freeStep]; split_ifs with hc
            · rcases x with ⟨ax, bx⟩; rcases y with ⟨ay, by_⟩
              rcases hc with ⟨h1eq, h2eq⟩; dsimp only at h1eq h2eq; subst h1eq; subst h2eq
              have hcanc : qLet (ax, !by_) * qLet (ax, by_) = 1 := by
                have h1 := Matrix.mem_unitaryGroup_iff'.mp (su2SympGen_mem_SU2 ax.1).1
                have h2 := Matrix.mem_unitaryGroup_iff.mp (su2SympGen_mem_SU2 ax.1).1
                cases by_ <;> simp [qLet, h1, h2]
              simp [← mul_assoc, hcanc]
            · simp
        have hred_q : ∀ w : List (Fin K × Bool),
            ((freeReduce w).map qLet).prod = (w.map qLet).prod := fun w => by
          induction w with
          | nil => rfl
          | cons x xs ih =>
            simp only [freeReduce, List.foldr_cons] at ih ⊢; rw [hstep_q, ih]; rfl
        have halt_q : (List.ofFn fun r : Fin t =>
            star (su2SympGen (I r).1) * su2SympGen (J r).1).prod =
            ((altWord t I J).map qLet).prod := by
          clear hmem
          have hqaux : ∀ (m : ℕ) (I' J' : Fin m → Fin K),
              (List.ofFn fun r : Fin m =>
                star (su2SympGen (I' r).1) * su2SympGen (J' r).1).prod =
              ((altWord m I' J').map qLet).prod := by
            intro m; induction m with
            | zero => intro _ _; simp [altWord]
            | succ s ihs =>
              intro I' J'
              simp [List.ofFn_succ, altWord, qLet,
                ihs (fun r : Fin s => I' r.succ) (fun r : Fin s => J' r.succ), mul_assoc]
          exact hqaux t I J
        have hQ1 : (List.ofFn fun r : Fin t =>
            star (su2SympGen (I r).1) * su2SympGen (J r).1).prod = 1 := by
          rw [halt_q, ← hred_q, hmem]; rfl
        have htrU := honU I J (by simp [freeAltLocus, hmem])
        simp only [wordTrace, hkron_prod, hQ1, normalizedTrace,
          kroneckerTwo_trace hp_prime.pos] at htrU ⊢
        have h20 : (2 : ℂ) ≠ 0 := two_ne_zero
        have : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp
        rw [this, Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev, mul_assoc,
          inv_mul_cancel_left₀ h20]; exact htrU
    have hoffV : ∀ I J : Fin t → Fin K, (I, J) ∉ freeAltLocus K t →
        ‖wordTrace t V I J‖ ≤ 2 / (2 * (p : ℝ)) := fun I J hmem => by
      have hQu : (List.ofFn fun r : Fin t =>
          star (su2SympGen (I r).1) * su2SympGen (J r).1).prod ∈
          Matrix.unitaryGroup (Fin 2) ℂ :=
        Submonoid.list_prod_mem _ fun M hM => by
          rcases List.mem_ofFn.mp hM with ⟨r, rfl⟩
          exact Submonoid.mul_mem _ (Unitary.star_mem (su2SympGen_mem_SU2 _).1)
            (su2SympGen_mem_SU2 _).1
      have hQ_tr : ‖(List.ofFn fun r : Fin t =>
          star (su2SympGen (I r).1) * su2SympGen (J r).1).prod.trace‖ ≤ 2 := by
        set Q := (List.ofFn fun r : Fin t =>
          star (su2SympGen (I r).1) * su2SympGen (J r).1).prod
        have hent : ∀ i : Fin 2, ‖Q i i‖ ≤ 1 := fun i => by
          have hrow1 := congrArg Complex.re
            (congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hQu) i) i)
          have hrc : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
            rw [Complex.star_def, RCLike.mul_conj]; simp [sq]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.add_re,
            hrc, Matrix.one_apply_eq, Complex.one_re] at hrow1
          have hle1 : ‖Q i i‖ ^ 2 ≤ 1 ^ 2 := by
            fin_cases i
            · change ‖Q 0 0‖ ^ 2 + ‖Q 0 1‖ ^ 2 = 1 at hrow1
              change ‖Q 0 0‖ ^ 2 ≤ 1 ^ 2; linarith [sq_nonneg ‖Q 0 1‖]
            · change ‖Q 1 0‖ ^ 2 + ‖Q 1 1‖ ^ 2 = 1 at hrow1
              change ‖Q 1 1‖ ^ 2 ≤ 1 ^ 2; linarith [sq_nonneg ‖Q 1 0‖]
          exact le_of_sq_le_sq hle1 zero_le_one
        rw [Matrix.trace_fin_two]
        exact (norm_add_le _ _).trans (by linarith [hent 0, hent 1])
      have hUbd := hoffU I J hmem
      simp only [wordTrace, hkron_prod, normalizedTrace, kroneckerTwo_trace hp_prime.pos,
        Nat.cast_mul, Nat.cast_ofNat, norm_mul, norm_inv, Complex.norm_ofNat,
        Complex.norm_natCast] at hUbd ⊢
      have : (2 * (p : ℝ))⁻¹ * (‖(List.ofFn fun r : Fin t =>
            star (su2SympGen (I r).1) * su2SympGen (J r).1).prod.trace‖ *
          ‖(List.ofFn fun r : Fin t => star (U (I r)).1 * (U (J r)).1).prod.trace‖) =
          (2⁻¹ * ‖(List.ofFn fun r : Fin t =>
            star (su2SympGen (I r).1) * su2SympGen (J r).1).prod.trace‖) *
          ((p : ℝ)⁻¹ * ‖(List.ofFn fun r : Fin t =>
            star (U (I r)).1 * (U (J r)).1).prod.trace‖) := by ring
      rw [this]
      calc _ ≤ 1 * (1 / (p : ℝ)) :=
            mul_le_mul (by linarith) hUbd (by positivity) zero_le_one
        _ = 2 / (2 * (p : ℝ)) := by field_simp
    have htrans0 : ∀ hK0 : 0 < K,
        ‖transposeSelfTrace (V ⟨0, hK0⟩).1‖ ^ 2 = 49 / 625 := fun hK0 => by
      have hOO : (U ⟨0, hK0⟩).1.transpose * (U ⟨0, hK0⟩).1 = 1 := by
        have hst : (U ⟨0, hK0⟩).1.transpose = star (U ⟨0, hK0⟩).1 := by
          ext i j; simp [Matrix.star_apply, (horthU ⟨0, hK0⟩).1]
        rw [hst]; exact Matrix.mem_unitaryGroup_iff'.mp (U ⟨0, hK0⟩).2
      have hQ0 : (su2GenA.transpose * su2GenA).trace = -(14 : ℂ) / 25 := by
        rw [Matrix.trace_fin_two]
        simp [su2GenA, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff]; norm_num
      have hval : transposeSelfTrace (V ⟨0, hK0⟩).1 = -(7 : ℂ) / 25 := by
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        simp only [transposeSelfTrace, V, symplecticSteinbergEnsemble_val, su2SympGen, U,
          kroneckerTwo_transpose, kroneckerTwo_mul hp_prime.pos, hOO, normalizedTrace,
          kroneckerTwo_trace hp_prime.pos, hQ0, Matrix.trace_one, Fintype.card_fin, Nat.cast_mul,
          Nat.cast_ofNat]
        field_simp [hp0]; ring
      rw [hval]; norm_num
    exact ⟨hinjV, hsymp, honV, hoffV,
      fun ht2 => compactSymplectic_momentOp_gap_eq_one hp2 hK ht2 V hsymp, htrans0⟩
  · -- Dyson transpose-trace diagnostic on `O` (`+1`) and `i • O` (`-1`)
    intro d hd O ⟨hreal, hOOt⟩
    have hOtO : O.transpose * O = 1 :=
      mul_eq_one_comm.mpr hOOt
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨by simp [transposeSelfTrace, normalizedTrace, hOtO, inv_mul_cancel₀ hd0], ?_⟩
    simp only [transposeSelfTrace, normalizedTrace, Matrix.transpose_smul, smul_mul_smul_comm,
      Complex.I_mul_I, hOtO, neg_one_smul, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin,
      mul_neg, inv_mul_cancel₀ hd0]
  · intro d K hd hK U horth
    exact realOrthogonal_framePotential_two_ge_three hd hK U horth (hbessel_fp hd hK U)
  · -- Universal compact-symplectic barrier `3 ≤ framePotential 2 V` (`m ≥ 2`, `d = 2m ≥ 4`)
    intro m K hm hK V hsymp
    let d := 2 * m
    have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 4 ≤ d by omega)
    let J := symplecticForm m
    let W1 := walledPermVec d 2 1
    let Ws := walledPermVec d 2 (Equiv.swap 0 1)
    let Wsp : TensorSpace d 2 := WithLp.toLp 2 fun q => J (q.1 0) (q.1 1) * J (q.2 0) (q.2 1)
    let heI : (Fin 2 → Fin d) ≃ (Fin d × Fin d) :=
      { toFun := fun I => (I 0, I 1), invFun := fun q i => if i = 0 then q.1 else q.2,
        left_inv := fun I => by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ => rfl }
    have hJ_real : ∀ i j : Fin d, star (J i j) = J i j := fun i j => by
      simp only [J, symplecticForm, Matrix.of_apply]; split_ifs <;> simp
    have hJ_skew : ∀ i j : Fin d, J j i = -J i j := fun i j => by
      simp only [J, symplecticForm, Matrix.of_apply]
      by_cases h1 : i.1 + m = j.1
      · simp [h1, show ¬ (j.1 + m = i.1) by omega]
      · by_cases h2 : j.1 + m = i.1 <;> simp [h1, h2]
    have hJ_norm : ∑ i : Fin d, ∑ j : Fin d, J i j * J i j = (d : ℂ) := by
      have hrow : ∀ i : Fin d, ∑ j : Fin d, J i j * J i j = 1 := fun i => by
        by_cases hi : i.1 < m
        · rw [Finset.sum_eq_single ⟨i.1 + m, by omega⟩
            (fun j _ hne => by
              have h1 : ¬ (i.1 + m = j.1) := fun h => hne (Fin.ext h.symm)
              have h2 : ¬ (j.1 + m = i.1) := by omega
              simp [J, symplecticForm, h1, h2])
            (fun h => absurd (Finset.mem_univ _) h)]; simp [J, symplecticForm]
        · rw [Finset.sum_eq_single ⟨i.1 - m, by omega⟩
            (fun j _ hne => by
              have h1 : ¬ (i.1 + m = j.1) := by omega
              have h2 : ¬ (j.1 + m = i.1) := fun h =>
                hne (Fin.ext (show j.1 = i.1 - m by omega))
              simp [J, symplecticForm, h1, h2])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [J, symplecticForm, show ¬ (i.1 + m = i.1 - m) by omega,
            show i.1 - m + m = i.1 by omega]
      simp [hrow]
    have h11 : (inner ℂ W1 W1) = (d : ℂ) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [W1, dotProduct, walledPermVec,
        (apply_ite star), Fintype.sum_prod_type, Fintype.card_fin, sq]
    have hss : (inner ℂ Ws Ws) = (d : ℂ) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Ws, dotProduct, walledPermVec,
        (apply_ite star), Fintype.sum_prod_type, Fintype.card_fin, sq]
    have hpp : (inner ℂ Wsp Wsp) = (d : ℂ) ^ 2 := by
      simp only [Wsp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        Fintype.sum_prod_type]
      have hI : ∑ I : Fin 2 → Fin d, J (I 0) (I 1) * J (I 0) (I 1) = (d : ℂ) := by
        rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
        simpa [heI] using hJ_norm
      have : ∑ I : Fin 2 → Fin d, ∑ J' : Fin 2 → Fin d,
          J (I 0) (I 1) * J (J' 0) (J' 1) * (J (I 0) (I 1) * J (J' 0) (J' 1)) =
          (∑ I : Fin 2 → Fin d, J (I 0) (I 1) * J (I 0) (I 1)) *
          (∑ J' : Fin 2 → Fin d, J (J' 0) (J' 1) * J (J' 0) (J' 1)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      refine (Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J' _ => ?_).trans
        (this.trans (by rw [hI, ← sq]))
      rw [star_mul, hJ_real, hJ_real]; ring
    have h1s : (inner ℂ W1 Ws) = (d : ℂ) := by
      simp only [W1, Ws, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
        Pi.star_apply, (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
        Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
      have hiff : ∀ a b : Fin d,
          (heI.symm (a, b) = heI.symm (a, b) ∘ Equiv.swap 0 1) ↔ a = b := fun a b =>
        ⟨fun h => by simpa [heI] using congrFun h 0,
         fun h => by subst h; ext i; fin_cases i <;> rfl⟩
      simp [Equiv.Perm.coe_one, hiff, Finset.sum_ite_eq]
    have h1p : (inner ℂ W1 Wsp) = (d : ℂ) := by
      simp only [W1, Wsp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
        Pi.star_apply, Equiv.Perm.coe_one, Function.comp_id, Fintype.sum_prod_type]
      rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
      simpa [heI] using hJ_norm
    have hsp : (inner ℂ Ws Wsp) = -(d : ℂ) := by
      simp only [Ws, Wsp, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, walledPermVec,
        Pi.star_apply, (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
        Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
      have hpt : ∀ a b : Fin d,
          J (heI.symm (a, b) 0) (heI.symm (a, b) 1) *
            J (heI.symm (a, b) 1) (heI.symm (a, b) 0) = -(J a b * J a b) := fun a b => by
        change J a b * J b a = _; rw [hJ_skew a b, mul_neg]
      simp_rw [hpt, Finset.sum_neg_distrib]; rw [hJ_norm]
    let g0 : TensorSpace d 2 := W1
    let g1 : TensorSpace d 2 := (d : ℂ) • Ws - W1
    let g2 : TensorSpace d 2 := ((d : ℂ) - 1) • Wsp - W1 + Ws
    have hs1 : (inner ℂ Ws W1) = (d : ℂ) := by rw [← inner_conj_symm, h1s]; simp
    have hp1 : (inner ℂ Wsp W1) = (d : ℂ) := by rw [← inner_conj_symm, h1p]; simp
    have hps : (inner ℂ Wsp Ws) = -(d : ℂ) := by rw [← inner_conj_symm, hsp]; simp
    have hn0 : 0 < ‖g0‖ := norm_pos_iff.mpr fun h => by
      change (inner ℂ g0 g0) = _ at h11; rw [h, inner_zero_left] at h11
      exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)) h11.symm
    have hn1 : 0 < ‖g1‖ := norm_pos_iff.mpr fun h => by
      have : (inner ℂ g1 g1) = (d : ℂ) ^ 2 * ((d : ℂ) ^ 2 - 1) := by
        simp only [g1, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          h11, hss, h1s, hs1, map_natCast]; ring
      rw [h, inner_zero_left] at this
      have h0 : (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) = 0 := by exact_mod_cast this.symm
      linarith [mul_pos (show (0 : ℝ) < (d : ℝ) ^ 2 by nlinarith)
        (show (0 : ℝ) < (d : ℝ) ^ 2 - 1 by nlinarith)]
    have hn2 : 0 < ‖g2‖ := norm_pos_iff.mpr fun h => by
      have : (inner ℂ g2 g2) = (d : ℂ) * ((d : ℂ) - 1) * ((d : ℂ) + 1) * ((d : ℂ) - 2) := by
        simp only [g2, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, h11, hss, hpp, h1s, hs1, h1p, hp1, hsp, hps,
          map_sub, map_natCast, map_one]; ring
      rw [h, inner_zero_left] at this
      have h0 : (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 1) * ((d : ℝ) - 2) = 0 := by
        exact_mod_cast this.symm
      linarith [mul_pos (mul_pos (mul_pos (show (0 : ℝ) < d by linarith)
        (show (0 : ℝ) < d - 1 by linarith)) (show (0 : ℝ) < d + 1 by linarith))
        (show (0 : ℝ) < d - 2 by linarith)]
    have ho01 : (inner ℂ g0 g1) = 0 := by
      simp only [g0, g1, inner_sub_right, inner_smul_right, h11, h1s]; ring
    have ho02 : (inner ℂ g0 g2) = 0 := by
      simp only [g0, g2, inner_add_right, inner_sub_right, inner_smul_right, h11, h1s, h1p]; ring
    have ho12 : (inner ℂ g1 g2) = 0 := by
      simp only [g1, g2, inner_add_right, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, h11, hss, h1s, hs1, h1p, hsp, map_natCast]; ring
    let f : Fin 3 → TensorSpace d 2 := ![((‖g0‖ : ℂ)⁻¹) • g0, ((‖g1‖ : ℂ)⁻¹) • g1,
      ((‖g2‖ : ℂ)⁻¹) • g2]
    have horth_f : Orthonormal ℂ f := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i <;> simp [f, norm_smul, inv_mul_cancel₀ hn0.ne', inv_mul_cancel₀ hn1.ne',
          inv_mul_cancel₀ hn2.ne']
      · have ho10 : (inner ℂ g1 g0) = 0 := inner_eq_zero_symm.mp ho01
        have ho20 : (inner ℂ g2 g0) = 0 := inner_eq_zero_symm.mp ho02
        have ho21 : (inner ℂ g2 g1) = 0 := inner_eq_zero_symm.mp ho12
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · simp [f, inner_smul_left, inner_smul_right, ho01]
        · simp [f, inner_smul_left, inner_smul_right, ho02]
        · simp [f, inner_smul_left, inner_smul_right, ho10]
        · exact (hij rfl).elim
        · simp [f, inner_smul_left, inner_smul_right, ho12]
        · simp [f, inner_smul_left, inner_smul_right, ho20]
        · simp [f, inner_smul_left, inner_smul_right, ho21]
        · exact (hij rfl).elim
    have hKR : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMW1 : momentOp 2 V W1 = W1 := by
      have ht1 : ∀ c, tensorPowerOp 2 (V c).1 W1 = W1 := fun c =>
        tensorPowerOp_walledPermVec (V c) 1
      simp only [momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, ht1,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR, one_smul]
    have hMWs : momentOp 2 V Ws = Ws := by
      have hts : ∀ c, tensorPowerOp 2 (V c).1 Ws = Ws := fun c =>
        tensorPowerOp_walledPermVec (V c) (Equiv.swap 0 1)
      simp only [momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, hts,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR, one_smul]
    have hMWp : momentOp 2 V Wsp = Wsp := by
      have h1 : ∀ a : Fin K, tensorPowerOp 2 (V a).1 Wsp = Wsp := fun a => by
        ext p
        simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, tensorPowerMatrix,
          Matrix.of_apply, Wsp, Fin.prod_univ_two, Fintype.sum_prod_type]
        have hfac : ∀ i₁ i₂ : Fin d,
            ∑ I : Fin 2 → Fin d, (V a).1 i₁ (I 0) * (V a).1 i₂ (I 1) * J (I 0) (I 1) = J i₁ i₂ :=
          fun i₁ i₂ => by
            have hVJ : ((V a).1 * J * (V a).1.transpose) i₁ i₂ = J i₁ i₂ :=
              congrFun (congrFun (hsymp a).2 i₁) i₂
            rw [← hVJ, ← Equiv.sum_comp heI.symm, Fintype.sum_prod_type]
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, heI,
              Equiv.coe_fn_symm_mk, ↓reduceIte, show ¬ ((1 : Fin 2) = 0) by simp]
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
        have hfac_st : ∀ j₁ j₂ : Fin d,
            ∑ I : Fin 2 → Fin d, star ((V a).1 j₁ (I 0)) * star ((V a).1 j₂ (I 1)) *
              J (I 0) (I 1) = J j₁ j₂ := fun j₁ j₂ => by
          have := congrArg star (hfac j₁ j₂)
          simpa [map_sum, hJ_real, mul_assoc] using this
        have : ∑ I : Fin 2 → Fin d, ∑ J' : Fin 2 → Fin d,
            (V a).1 (p.1 0) (I 0) * (V a).1 (p.1 1) (I 1) *
              (star ((V a).1 (p.2 0) (J' 0)) * star ((V a).1 (p.2 1) (J' 1))) *
              (J (I 0) (I 1) * J (J' 0) (J' 1)) =
            (∑ I : Fin 2 → Fin d, (V a).1 (p.1 0) (I 0) * (V a).1 (p.1 1) (I 1) * J (I 0) (I 1)) *
            (∑ J' : Fin 2 → Fin d, star ((V a).1 (p.2 0) (J' 0)) * star ((V a).1 (p.2 1) (J' 1)) *
              J (J' 0) (J' 1)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hfac, hfac_st]
      simp [momentOp, h1, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR]
    refine hbessel_fp (by omega) hK V f horth_f fun i => ?_
    fin_cases i <;> simp [f, g0, g1, g2, hMW1, hMWs, hMWp]
  · intro d K hd hK σ
    exact stdPerm_framePotential_two_ge_four hd hK σ (fun U => hbessel_fp (by omega) hK U)
  · -- Exact `framePotential 2 (stdPermUnitary d (S_{d+1})) = 4` for every `d ≥ 3` via the
    -- first four falling factorial moments `∑_σ fix(σ)_{(r)} = (d + 1)!` (`1 ≤ r ≤ 4 ≤ d + 1`):
    -- `(x - 1)^4 = x(x-1)(x-2)(x-3) + 2 x(x-1)(x-2) + x(x-1) - x + 1 → 1 + 2 + 1 - 1 + 1 = 4`!
    intro d hd
    set n := d + 1
    have hn4 : 4 ≤ n := by omega
    have hd1 : 1 ≤ d := by omega
    let S := Equiv.Perm (Fin n)
    let e := (Fintype.equivFin S).symm
    let fixS : S → ℕ := fun σ => (Finset.univ.filter fun x : Fin n => σ x = x).card
    -- Universal falling-factorial moment on `Perm (Fin n)`: for `r ≤ n`,
    -- `∑ σ : S, ∏ j : Fin r, (fixS σ - j) = |S|`!
    have hfalling : ∀ r : ℕ, r ≤ n →
        ∑ σ : S, (∏ j ∈ Finset.range r, (fixS σ - j)) = Fintype.card S := fun r hrn => by
      let Inj := {f : Fin r → Fin n // Function.Injective f}
      have hcnt_σ : ∀ σ : S,
          (Finset.univ.filter fun f : Inj => ∀ j : Fin r, σ (f.1 j) = f.1 j).card =
          ∏ j ∈ Finset.range r, (fixS σ - j) := fun σ => by
        let Fix := {x : Fin n // σ x = x}
        have hF : Fintype.card Fix = fixS σ := Fintype.card_subtype _
        have heq : (Finset.univ.filter fun f : Inj => ∀ j : Fin r, σ (f.1 j) = f.1 j).card =
            Fintype.card (Fin r ↪ Fix) := by
          rw [← Fintype.card_subtype]
          refine Fintype.card_congr
            { toFun := fun ⟨⟨f, hf⟩, hfix⟩ =>
                ⟨fun j => ⟨f j, hfix j⟩,
                 fun j₁ j₂ h => hf (congrArg Subtype.val h)⟩
              invFun := fun g =>
                ⟨⟨fun j => (g j).1, fun j₁ j₂ h => g.injective (Subtype.ext h)⟩,
                 fun j => (g j).2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq, Fintype.card_embedding_eq, Fintype.card_fin, hF,
          Nat.descFactorial_eq_prod_range]
      have hstab : ∀ f : Inj,
          (Finset.univ.filter fun σ : S => ∀ j : Fin r, σ (f.1 j) = f.1 j).card =
            Nat.factorial (n - r) := fun f => by
        let Rest := {x : Fin n // x ∉ Finset.univ.image f.1}
        have hR : Fintype.card Rest = n - r := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
            Finset.card_image_of_injective _ f.2, Finset.card_univ, Fintype.card_fin]
        rw [← Fintype.card_subtype, ← hR, ← Fintype.card_perm]
        refine Fintype.card_congr
          { toFun := fun ⟨σ, hfx⟩ =>
              { toFun := fun ⟨x, hx⟩ => ⟨σ x, fun hm => hx (by
                  rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
                  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
                    σ.injective ((hfx j).trans hj)⟩)⟩
                invFun := fun ⟨x, hx⟩ => ⟨σ.symm x, fun hm => hx (by
                  rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
                  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by
                    rw [← hfx j, hj, Equiv.apply_symm_apply]⟩)⟩
                left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
                right_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_symm_apply x) }
            invFun := fun τ =>
              ⟨{ toFun := fun x =>
                   if hx : x ∈ Finset.univ.image f.1 then x else (τ ⟨x, hx⟩).1
                 invFun := fun x =>
                   if hx : x ∈ Finset.univ.image f.1 then x else (τ.symm ⟨x, hx⟩).1
                 left_inv := fun x => by
                   dsimp only
                   by_cases hx : x ∈ Finset.univ.image f.1
                   · rw [dif_pos hx, dif_pos hx]
                   · rw [dif_neg hx, dif_neg (τ ⟨x, hx⟩).2]
                     exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
                 right_inv := fun x => by
                   dsimp only
                   by_cases hx : x ∈ Finset.univ.image f.1
                   · rw [dif_pos hx, dif_pos hx]
                   · rw [dif_neg hx, dif_neg (τ.symm ⟨x, hx⟩).2]
                     exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩) },
               fun j => dif_pos (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩
            left_inv := fun ⟨σ, hfx⟩ => by
              apply Subtype.ext; apply Equiv.ext; intro x
              change (if hx : x ∈ Finset.univ.image f.1 then x else σ x) = σ x
              split_ifs with hx
              · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact (hfx j).symm
              · rfl
            right_inv := fun τ => by
              apply Equiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext
              change (if h : x ∈ Finset.univ.image f.1 then x else (τ ⟨x, h⟩).1) =
                (τ ⟨x, hx⟩).1
              exact dif_neg hx }
      have hcard_Inj : Fintype.card Inj = Nat.descFactorial n r := by
        have : Fintype.card Inj = Fintype.card (Fin r ↪ Fin n) :=
          Fintype.card_congr
            { toFun := fun ⟨f, hf⟩ => ⟨f, hf⟩, invFun := fun g => ⟨g, g.2⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [this, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
      simp_rw [← hcnt_σ, Finset.card_filter]; rw [Finset.sum_comm]
      simp only [← Finset.card_filter, hstab, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        hcard_Inj]
      have hdf : ∀ k, k ≤ n → n.descFactorial k * (n - k).factorial = n.factorial := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hstep : (n - k) * (n - (k + 1)).factorial = (n - k).factorial := by
            cases hm : n - k with
            | zero => omega
            | succ m => rw [show n - (k + 1) = m by omega, Nat.factorial_succ]
          rw [Nat.descFactorial_succ, mul_comm (n - k), mul_assoc, hstep]
          exact ih (by omega)
      exact (hdf r hrn).trans (by simp [S, Fintype.card_perm])
    have hpoly : ∀ k : ℕ, ((k : ℝ) - 1) ^ 4 =
        ((∏ j ∈ Finset.range 4, (k - j) : ℕ) : ℝ) +
        2 * ((∏ j ∈ Finset.range 3, (k - j) : ℕ) : ℝ) +
        ((∏ j ∈ Finset.range 2, (k - j) : ℕ) : ℝ) -
        ((∏ j ∈ Finset.range 1, (k - j) : ℕ) : ℝ) + 1 := fun k => by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
      rcases k with _ | _ | _ | k'
      · norm_num
      · norm_num
      · norm_num
      · simp only [show k' + 3 - 1 = k' + 2 by omega, show k' + 3 - 2 = k' + 1 by omega,
          show k' + 3 - 3 = k' by omega]; push_cast; ring
    have hsum4 : ∑ σ : S, ((fixS σ : ℝ) - 1) ^ 4 = 4 * (Fintype.card S : ℝ) := by
      simp_rw [hpoly]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hf1 : ∑ σ : S, ((∏ j ∈ Finset.range 1, (fixS σ - j) : ℕ) : ℝ) = Fintype.card S := by
        exact_mod_cast hfalling 1 (by omega)
      have hf2 : ∑ σ : S, ((∏ j ∈ Finset.range 2, (fixS σ - j) : ℕ) : ℝ) = Fintype.card S := by
        exact_mod_cast hfalling 2 (by omega)
      have hf3 : ∑ σ : S, ((∏ j ∈ Finset.range 3, (fixS σ - j) : ℕ) : ℝ) = Fintype.card S := by
        exact_mod_cast hfalling 3 (by omega)
      have hf4 : ∑ σ : S, ((∏ j ∈ Finset.range 4, (fixS σ - j) : ℕ) : ℝ) = Fintype.card S := by
        exact_mod_cast hfalling 4 hn4
      simp only [hf1, hf2, hf3, hf4, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring
    have htr4 : ∀ a b : Fin (Fintype.card S),
        ‖(star (stdPermUnitary d (e a)).1 * (stdPermUnitary d (e b)).1).trace‖ ^ (2 * 2) =
        ((fixS ((e a)⁻¹ * e b) : ℝ) - 1) ^ 4 := fun a b => by
      have hst : star (stdPermMatrix d (e a)) = stdPermMatrix d (e a)⁻¹ := by
        ext i j
        simp only [Matrix.star_apply, stdPermMatrix, Matrix.map_apply,
          Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Complex.star_def,
          Complex.conj_ofReal]
        exact congrArg ((↑) : ℝ → ℂ) (congrFun (congrFun (stdPermReal_transpose d (e a)) i) j)
      have hprod : star (stdPermUnitary d (e a)).1 * (stdPermUnitary d (e b)).1 =
          stdPermMatrix d ((e a)⁻¹ * e b) := by
        rw [stdPermUnitary_val hd1, stdPermUnitary_val hd1, hst, stdPermMatrix, stdPermMatrix,
          ← Matrix.map_mul, stdPermReal_mul hd1]
        rfl
      have htr : (stdPermMatrix d ((e a)⁻¹ * e b)).trace =
          (((fixS ((e a)⁻¹ * e b) : ℝ) - 1 : ℝ) : ℂ) := by
        rw [← stdPermReal_trace hd1]; simp [stdPermMatrix, Matrix.trace, Matrix.diag]
      rw [hprod, htr, Complex.norm_real, Real.norm_eq_abs, show 2 * 2 = 4 from rfl,
        show |((fixS ((e a)⁻¹ * e b) : ℝ) - 1)| ^ 4 =
          (|((fixS ((e a)⁻¹ * e b) : ℝ) - 1)| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hrow : ∀ a : Fin (Fintype.card S),
        ∑ b : Fin (Fintype.card S),
          ‖(star (stdPermUnitary d (e a)).1 * (stdPermUnitary d (e b)).1).trace‖ ^ (2 * 2) =
        4 * (Fintype.card S : ℝ) := fun a => by
      simp_rw [htr4]
      rw [← Equiv.sum_comp e.symm]
      simp_rw [Equiv.apply_symm_apply]
      exact (Equiv.sum_comp (Equiv.mulLeft (e a)⁻¹) fun σ : S => ((fixS σ : ℝ) - 1) ^ 4).trans hsum4
    have hSR : (0 : ℝ) < (Fintype.card S : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨1⟩)
    have hfp_eq : framePotential 2 (fun a => stdPermUnitary d (e a)) =
        ((Fintype.card S : ℝ) ^ 2)⁻¹ * ∑ a : Fin (Fintype.card S),
          (4 * (Fintype.card S : ℝ)) := by
      unfold framePotential; congr 1; exact Finset.sum_congr rfl fun a _ => hrow a
    dsimp only
    rw [hfp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hSR.ne']
  · exact fun p _ => steinberg_framePotential_two p

/-! ### Section 6: Complete two-regime asymptotic disproof of MathOverflow 506322 -/

/-- **Theorem 5 (Complete negative resolution of MathOverflow 506322 in both the fixed-`t`
growing-`K` regime and the fixed-`K` logarithmic-`t` regime, across both Brauer classes).**
1. **Regime I (every fixed `t ≥ 1`, every polynomial growth cap `α > 0`)**: There exists a
   moderate-growth schedule `K : ℕ → ℕ` with `K(d) → ∞`, `2 ≤ K(d)` and `K(d) ≤ d^α` eventually
   (specifically `K(d) = ⌊(d / 2)^{1 / min(1/α, 2t + 1)} / 9⌋`, growing as `Θ(d^{min(α,
   1/(2t+1))})`)
   together with an explicit constant `C_0 = max(catalanNum t, 2)` (independent of `d`) such that
   for infinitely many dimensions `d` (arbitrarily large), there is an injective family
   `U : Fin (K d) → U(d)` satisfying `IsStratifiedHaarLike t C_0 U` (in fact with `O(1 / d)`
   off-locus word traces, quadratically sharper than `O(d^{-1/2})`) and exact failure
   `‖momentOp t U - haarMomentOp d t‖ = 1` (both via real orthogonal Sanov-Steinberg ensembles for
   `t ≥ 2` in odd prime `d = p` AND compact symplectic ensembles in even `d = 2p`, and via the
   unreduced `ℙ¹(𝔽_p)` permutation action for `t = 1` in `d = p + 1`).
2. **Regime II (every fixed `K ≥ 2`, every logarithmic coefficient `0 < c < (2 log(1 + 8K))⁻¹`)**:
   Setting `t(d) = ⌊c log d⌋` and `C(t) = max((freeAltLocus K t).card / K^t, 2)` (so `C(t) > 0`
   for all `t`, `C(t) ≤ max(catalanNum t, 2)`, and `C(t) / K^t → 0` as `t → ∞` — including the
   critical rank `K = 2` where `C(t) / 2^t = choose(2t, t) / 4^t ≤ 1 / √(2t + 1) → 0` and all
   `K ≥ 3` where `C(t) / K^t ≤ (4(K - 1) / K²)^t → 0` exponentially), for every `D₀` there exist
   both an odd prime `d = p ≥ D₀` (real orthogonal witness) and an even `d = 2p ≥ D₀` (compact
   symplectic witness) with `t(d) ≥ 2` carrying an injective `K`-element subset `U : Fin K → U(d)`
   satisfying `IsStratifiedHaarLike (t d) (C (t d)) U` (with `‖w_{t(d)}‖ ≤ 2 / d` off `B_{t(d)}(K)`)
   yet `‖momentOp (t d) U - haarMomentOp d (t d)‖ = 1`. -/
theorem mathoverflow_506322 :
    (∀ (t : ℕ) (α : ℝ), 1 ≤ t ∧ 0 < α →
      ∃ (K : ℕ → ℕ) (C : ℝ),
        0 < C ∧
        Filter.Tendsto K Filter.atTop Filter.atTop ∧
        (∀ᶠ d in Filter.atTop, 2 ≤ K d ∧ (K d : ℝ) ≤ (d : ℝ) ^ α) ∧
        ∀ D₀ : ℕ, ∃ d : ℕ, D₀ ≤ d ∧ 2 ≤ d ∧
          ∃ U : Fin (K d) → Matrix.unitaryGroup (Fin d) ℂ,
            Function.Injective U ∧
            IsStratifiedHaarLike t C U ∧
            ‖momentOp t U - haarMomentOp d t‖ = 1) ∧
    (∀ (K : ℕ), 2 ≤ K →
      let c_max : ℝ := (2 * Real.log (1 + 8 * (K : ℝ)))⁻¹
      0 < c_max ∧
      ∀ c : ℝ, 0 < c → c < c_max →
        ∃ C : ℕ → ℝ,
          (∀ t : ℕ, 0 < C t) ∧
          Filter.Tendsto (fun t : ℕ => C t / (K : ℝ) ^ t) Filter.atTop (nhds 0) ∧
          ∀ D₀ : ℕ,
            (∃ p : ℕ, p.Prime ∧ D₀ ≤ p ∧ 2 ≤ Nat.floor (c * Real.log (p : ℝ)) ∧
              ∃ U : Fin K → Matrix.unitaryGroup (Fin p) ℂ,
                Function.Injective U ∧
                (∀ a : Fin K, IsRealOrthogonalMatrix (U a).1) ∧
                IsStratifiedHaarLike (Nat.floor (c * Real.log (p : ℝ)))
                  (C (Nat.floor (c * Real.log (p : ℝ)))) U ∧
                ‖momentOp (Nat.floor (c * Real.log (p : ℝ))) U -
                  haarMomentOp p (Nat.floor (c * Real.log (p : ℝ)))‖ = 1) ∧
            (∃ p : ℕ, p.Prime ∧ D₀ ≤ 2 * p ∧ 2 ≤ Nat.floor (c * Real.log ((2 * p : ℕ) : ℝ)) ∧
              ∃ V : Fin K → Matrix.unitaryGroup (Fin (2 * p)) ℂ,
                Function.Injective V ∧
                (∀ a : Fin K, IsCompactSymplecticMatrix (V a).1) ∧
                IsStratifiedHaarLike (Nat.floor (c * Real.log ((2 * p : ℕ) : ℝ)))
                  (C (Nat.floor (c * Real.log ((2 * p : ℕ) : ℝ)))) V ∧
                ‖momentOp (Nat.floor (c * Real.log ((2 * p : ℕ) : ℝ))) V -
                  haarMomentOp (2 * p) (Nat.floor (c * Real.log ((2 * p : ℕ) : ℝ)))‖ = 1)) := by
  constructor
  · -- Regime I: fixed `t ≥ 1`, any `α > 0`, explicit schedule `K(d) = max 2 ⌊(1/9) (d/3)^β⌋`
    rintro t α ⟨ht, hα⟩
    -- Choose integer exponent `β = min(α, 1 / (2t + 1)) > 0`
    let β : ℝ := min α ((2 * (t : ℝ) + 1)⁻¹)
    have hβ_pos : 0 < β := lt_min hα (inv_pos.mpr (by positivity))
    have hβ_le_α : β ≤ α := min_le_left _ _
    have hβ_le_inv : β ≤ (2 * (t : ℝ) + 1)⁻¹ := min_le_right _ _
    let K : ℕ → ℕ := fun d => max 2 (Nat.floor (((d : ℝ) ^ β) / 9))
    have hK_tend : Filter.Tendsto K Filter.atTop Filter.atTop := by
      have hrpow : Filter.Tendsto (fun d : ℕ => ((d : ℝ) ^ β) / 9) Filter.atTop Filter.atTop :=
        ((tendsto_rpow_atTop hβ_pos).comp (Nat.mono_cast.tendsto_atTop_atTop
          exists_nat_ge)).atTop_div_const (by norm_num)
      exact Filter.tendsto_atTop_mono (fun _ =>
        le_max_right _ _) (tendsto_nat_floor_atTop.comp hrpow)
    have hK_ev : ∀ᶠ d in Filter.atTop, 2 ≤ K d ∧ (K d : ℝ) ≤ (d : ℝ) ^ α := by
      have hge18 : ∀ᶠ d : ℕ in Filter.atTop, (18 : ℝ) ≤ (d : ℝ) ^ β :=
        ((tendsto_rpow_atTop hβ_pos).comp (Nat.mono_cast.tendsto_atTop_atTop
          exists_nat_ge)).eventually_ge_atTop 18
      filter_upwards [hge18, Filter.eventually_ge_atTop 2] with d hd18 hd2
      refine ⟨le_max_left _ _, ?_⟩
      have hfl2 : 2 ≤ Nat.floor (((d : ℝ) ^ β) / 9) :=
        Nat.le_floor (by linarith)
      have hKe : K d = Nat.floor (((d : ℝ) ^ β) / 9) := max_eq_right hfl2
      rw [hKe]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      calc (Nat.floor (((d : ℝ) ^ β) / 9) : ℝ)
          ≤ ((d : ℝ) ^ β) / 9 := Nat.floor_le (by positivity)
        _ ≤ (d : ℝ) ^ β := by linarith [show (0 : ℝ) ≤ (d : ℝ) ^ β by positivity]
        _ ≤ (d : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hd1 hβ_le_α
    -- Also `2 * K d * (1 + 8 * K d)^(2t) < d` for all sufficiently large `d`!
    have hK_sanov_ev : ∀ᶠ d : ℕ in Filter.atTop,
        2 ≤ K d ∧ 2 * K d * (1 + 8 * K d) ^ (2 * t) < d := by
      have hge18 : ∀ᶠ d : ℕ in Filter.atTop, (18 : ℝ) ≤ (d : ℝ) ^ β :=
        ((tendsto_rpow_atTop hβ_pos).comp (Nat.mono_cast.tendsto_atTop_atTop
          exists_nat_ge)).eventually_ge_atTop 18
      filter_upwards [hge18, Filter.eventually_ge_atTop 2] with d hd18 hd2
      have hfl2 : 2 ≤ Nat.floor (((d : ℝ) ^ β) / 9) := Nat.le_floor (by linarith)
      have hKe : K d = Nat.floor (((d : ℝ) ^ β) / 9) := max_eq_right hfl2
      refine ⟨le_max_left _ _, ?_⟩
      have hKle : (K d : ℝ) ≤ ((d : ℝ) ^ β) / 9 := by
        rw [hKe]; exact Nat.floor_le (by positivity)
      have hKR2 : (2 : ℝ) ≤ (K d : ℝ) := by exact_mod_cast (show 2 ≤ K d from le_max_left _ _)
      have h9K : 1 + 8 * (K d : ℝ) ≤ 9 * (K d : ℝ) := by linarith
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      have hltR : (2 : ℝ) * (K d : ℝ) * (1 + 8 * (K d : ℝ)) ^ (2 * t) < (d : ℝ) := by
        calc (2 : ℝ) * (K d : ℝ) * (1 + 8 * (K d : ℝ)) ^ (2 * t)
            ≤ 2 * (((d : ℝ) ^ β) / 9) * ((d : ℝ) ^ β) ^ (2 * t) := by
              refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
              exact pow_le_pow_left₀ (by positivity) (by linarith) (2 * t)
          _ = (2 / 9) * ((d : ℝ) ^ β) ^ (2 * t + 1) := by rw [pow_succ']; ring
          _ = (2 / 9) * (d : ℝ) ^ (β * (2 * (t : ℝ) + 1)) := by
              rw [← Real.rpow_natCast ((d : ℝ) ^ β), ← Real.rpow_mul (by positivity)]
              push_cast; rfl
          _ ≤ (2 / 9) * (d : ℝ) ^ (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 ?_)
                (by norm_num)
              exact (mul_le_mul_of_nonneg_right hβ_le_inv (by positivity)).trans_eq
                (inv_mul_cancel₀ (by positivity))
          _ < (d : ℝ) := by rw [Real.rpow_one]; linarith
      exact_mod_cast hltR
    by_cases ht1 : t = 1
    · -- `t = 1`: unreduced `ℙ¹(𝔽_p)` permutation action of the first `K(p + 1)` Sanov generators!
      subst ht1
      refine ⟨K, 2, by norm_num, hK_tend, hK_ev, fun D₀ => ?_⟩
      rcases Filter.eventually_atTop.mp hK_sanov_ev with ⟨N₁, hN₁⟩
      rcases Nat.exists_infinite_primes (max (max D₀ N₁) 5) with ⟨p, hp_ge, hp_prime⟩
      let _ : Fact p.Prime := ⟨hp_prime⟩
      set d := p + 1
      rcases hN₁ d (by omega) with ⟨hK2, hKlt⟩
      have hKlt_p : 2 * K d * (1 + 8 * K d) ^ 2 < p := by
        have : 2 * K d * (1 + 8 * K d) ^ 2 + 1 < d := by
          -- Actually even if `= p`, `p` is prime ≥ 5 while `2 * K d * (1 + 8 * K d)^2` is even!
          have heven : 2 ∣ 2 * K d * (1 + 8 * K d) ^ 2 := ⟨K d * (1 + 8 * K d) ^ 2, by ring⟩
          have hne_p : 2 * K d * (1 + 8 * K d) ^ 2 ≠ p := fun heq => by
            rw [heq] at heven
            have h2p := (hp_prime.dvd_iff_eq (by norm_num)).mp heven
            have hKd2 : 2 ≤ K d := le_max_left 2 _
            have hge4 : 4 ≤ 2 * K d * (1 + 8 * K d) ^ 2 := by nlinarith
            omega
          have hmul1 : 2 * 1 = 2 := rfl
          simp only [hmul1] at *
          omega
        omega
      let permMat : Equiv.Perm (Fin d) → Matrix.unitaryGroup (Fin d) ℂ := fun σ =>
        ⟨Matrix.of fun i j => if σ j = i then 1 else 0, by
          rw [Matrix.mem_unitaryGroup_iff']
          ext i j; simp [Matrix.mul_apply, Matrix.one_apply, eq_comm]⟩
      let U : Fin (K d) → Matrix.unitaryGroup (Fin d) ℂ := fun a =>
        permMat (mobiusPerm p (modpMat2 p (sanovGen a.1)))
      have hnonsc : ∀ a b : Fin (K d), a ≠ b →
          (modpMat2 p (sanovGenInv a.1) * modpMat2 p (sanovGen b.1)).det ≠ 0 ∧
          ¬ IsScalarMat2 p (modpMat2 p (sanovGenInv a.1) * modpMat2 p (sanovGen b.1)) ∧
          (mobiusPerm p (modpMat2 p (sanovGen a.1)))⁻¹ *
            mobiusPerm p (modpMat2 p (sanovGen b.1)) =
          mobiusPerm p (modpMat2 p (sanovGenInv a.1) * modpMat2 p (sanovGen b.1)) :=
        fun a b hab => by
          have hda : (modpMat2 p (sanovGen a.1)).det ≠ 0 := by
            rw [modpMat2_eq_mapMatrix, ← (Int.castRingHom (ZMod p)).map_det, sanovGen_det, map_one]
            exact one_ne_zero
          have hdb : (modpMat2 p (sanovGen b.1)).det ≠ 0 := by
            rw [modpMat2_eq_mapMatrix, ← (Int.castRingHom (ZMod p)).map_det, sanovGen_det, map_one]
            exact one_ne_zero
          have hdai : (modpMat2 p (sanovGenInv a.1)).det ≠ 0 := by
            rw [modpMat2_eq_mapMatrix, ← (Int.castRingHom (ZMod p)).map_det, sanovGenInv_det,
              map_one]; exact one_ne_zero
          let w : List (Fin (K d) × Bool) := [(a, false), (b, true)]
          have hwm : modpMat2 p (sanovWord w) =
              modpMat2 p (sanovGenInv a.1) * modpMat2 p (sanovGen b.1) := by
            simp [w, sanovWord, sanovLetter, modpMat2_mul]
          refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hdai hdb, fun hsc => ?_, ?_⟩
          · have hr := (sanovWord_modp_isScalar_iff (by omega) w (by simpa [w] using hKlt_p)).mp
              (hwm.symm ▸ hsc)
            simp [w, freeReduce, freeStep, hab] at hr
          · rw [mobiusPerm_mul p hdai hdb]
            congr 1; refine (eq_inv_of_mul_eq_one_left ?_).symm
            rw [← mobiusPerm_mul p hdai hda, show modpMat2 p (sanovGenInv a.1) *
              modpMat2 p (sanovGen a.1) = 1 by rw [← modpMat2_mul, sanovGenInv_mul, modpMat2_one]]
            ext i; rw [mobiusPerm_apply_of_det (by simp : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)).det
              ≠ 0), mobiusFun_one, Equiv.apply_symm_apply]; rfl
      have hinj : Function.Injective U := fun a b hab => by
        by_contra hne
        rcases hnonsc a b hne with ⟨hd', hnsc, hσ⟩
        have hperm_eq : mobiusPerm p (modpMat2 p (sanovGen a.1)) =
            mobiusPerm p (modpMat2 p (sanovGen b.1)) := by
          ext i
          have := congrFun (congrFun (congrArg Subtype.val hab)
            (mobiusPerm p (modpMat2 p (sanovGen a.1)) i)) i
          simp only [U, permMat, Matrix.of_apply, ↓reduceIte] at this
          split_ifs at this with h
          · exact congrArg Fin.val h.symm
          · exact (one_ne_zero this).elim
        rw [hperm_eq, inv_mul_cancel] at hσ
        have hle := mobiusFun_fixed_card_le_two p hd' hnsc
        have hall : ∀ x : Option (ZMod p),
            mobiusFun p (modpMat2 p (sanovGenInv a.1) * modpMat2 p (sanovGen b.1)) x = x :=
          fun x => by
            have := congrFun (congrArg DFunLike.coe hσ.symm) (projLineEquiv p x)
            rw [mobiusPerm_apply_of_det hd', Equiv.symm_apply_apply] at this
            exact (projLineEquiv p).injective this
        have hc : (Finset.univ.filter fun x : Option (ZMod p) =>
            mobiusFun p (modpMat2 p (sanovGenInv a.1) * modpMat2 p (sanovGen b.1)) x = x).card =
            p + 1 := by simp [hall, Fintype.card_option, ZMod.card]
        omega
      refine ⟨d, by omega, by omega, U, hinj, ?_, ?_⟩
      · let B : Finset ((Fin 1 → Fin (K d)) × (Fin 1 → Fin (K d))) :=
          Finset.univ.filter fun q => q.1 0 = q.2 0
        have hBc : B.card = K d := by
          rw [← Fintype.card_subtype]
          refine (Fintype.card_congr
            { toFun := fun a : Fin (K d) => ⟨(fun _ => a, fun _ => a), by simp⟩
              invFun := fun q => q.1.1 0
              left_inv := fun _ => rfl
              right_inv := fun ⟨⟨I, J⟩, hq⟩ => by
                have he : I 0 = J 0 := by simpa [B] using hq
                apply Subtype.ext; refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
                · rw [Subsingleton.elim i 0]
                · rw [Subsingleton.elim i 0]; exact he
            }).symm.trans (Fintype.card_fin _)
        refine ⟨B, by rw [hBc, pow_one]; linarith [show (0 : ℝ) ≤ K d by positivity], ?_⟩
        intro ⟨I, J⟩ hnot
        have hne : I 0 ≠ J 0 := fun h => hnot (by simp [B, h])
        rcases hnonsc (I 0) (J 0) hne with ⟨hd', hnsc, hσ⟩
        have hmul : star (U (I 0)).1 * (U (J 0)).1 =
            (permMat (mobiusPerm p
              (modpMat2 p (sanovGenInv (I 0).1) * modpMat2 p (sanovGen (J 0).1)))).1 := by
          rw [← hσ]; ext i j
          simp only [U, permMat, Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply,
            (apply_ite star), star_one, star_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.Perm.inv_def,
            Equiv.Perm.mul_apply]
          by_cases h : mobiusPerm p (modpMat2 p (sanovGen (I 0).1)) i =
              mobiusPerm p (modpMat2 p (sanovGen (J 0).1)) j
          · have hs : (mobiusPerm p (modpMat2 p (sanovGen (I 0).1))).symm
                (mobiusPerm p (modpMat2 p (sanovGen (J 0).1)) j) = i := by
              rw [← h, Equiv.symm_apply_apply]
            simp [h, hs]
          · have hs : ¬ ((mobiusPerm p (modpMat2 p (sanovGen (I 0).1))).symm
                (mobiusPerm p (modpMat2 p (sanovGen (J 0).1)) j) = i) := fun e =>
              h (by rw [← e, Equiv.apply_symm_apply])
            simp [h, hs]
        have htr : (permMat (mobiusPerm p
            (modpMat2 p (sanovGenInv (I 0).1) * modpMat2 p (sanovGen (J 0).1)))).1.trace =
            ((Finset.univ.filter fun x : Option (ZMod p) =>
              mobiusFun p (modpMat2 p (sanovGenInv (I 0).1) *
                modpMat2 p (sanovGen (J 0).1)) x = x).card : ℂ) := by
          simp only [permMat, Matrix.trace, Matrix.diag, Matrix.of_apply, Finset.sum_boole]
          congr 1; rw [← Fintype.card_subtype, ← Fintype.card_subtype]
          refine Fintype.card_congr (Equiv.subtypeEquiv (projLineEquiv p).symm fun i => ?_)
          rw [mobiusPerm_apply_of_det hd']
          exact ⟨fun h => by simpa using congrArg (projLineEquiv p).symm h,
            fun h => by simpa using congrArg (projLineEquiv p) h⟩
        have hle2 : ((Finset.univ.filter fun x : Option (ZMod p) =>
            mobiusFun p (modpMat2 p (sanovGenInv (I 0).1) *
              modpMat2 p (sanovGen (J 0).1)) x = x).card : ℝ) ≤ 2 := by
          exact_mod_cast mobiusFun_fixed_card_le_two p hd' hnsc
        have hbd : ‖wordTrace 1 U I J‖ ≤ 2 / (d : ℝ) := by
          simp only [wordTrace, List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.prod_cons,
            List.prod_nil, mul_one, hmul, normalizedTrace, htr, norm_mul, norm_inv,
            Complex.norm_natCast]
          rw [div_eq_mul_inv, mul_comm 2]
          exact mul_le_mul_of_nonneg_left hle2 (inv_nonneg.mpr (Nat.cast_nonneg d))
        have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
        exact hbd.trans (div_le_div_of_nonneg_left (by norm_num)
          (Real.sqrt_pos.mpr (by positivity))
          (by rw [Real.sqrt_le_left (by positivity)]; nlinarith))
      · -- `U` fixes `ones - walledPermVec d 1 1`, so `‖momentOp 1 U - haarMomentOp d 1‖ = 1`!
        set M := momentOp 1 U
        set P := haarMomentOp d 1
        rcases haarMomentOp_isOrthogonalProjection d 1 with ⟨hsa, hpid, _, hfix, _⟩
        have hKR : (K d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hTP : ∀ a, tensorPowerOp 1 (U a).1 * P = P := fun a => by
          exact ((haarMomentOp_isOrthogonalProjection d 1).2.2.1 (U a)).1
        have hMP : M * P = P := by
          exact ((haarMomentOp_isOrthogonalProjection d 1).2.2.2.2 (by omega) U).1
        have hle : ‖M - P‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            have hKpos : (0 : ℝ) < (K d : ℝ) := by positivity
            have hM1 : ‖M‖ ≤ 1 := by
              simp only [M, momentOp]; rw [norm_smul, norm_inv, Complex.norm_natCast]
              refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
              exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
                ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
                  rw [tensorPowerOp_norm_eq 1 (U a), one_mul])
                (by positivity)).trans (by simp [inv_mul_cancel₀ hKpos.ne'])
            have h1mP : ‖v - P v‖ ≤ ‖v‖ := by
              have ho : (inner ℂ (P v) (v - P v)) = 0 := by
                rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left,
                  ← ContinuousLinearMap.star_eq_adjoint, hsa, ← clm_mul_apply, hpid, sub_self]
              have hp' := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P v) (v - P v) ho
              rw [show P v + (v - P v) = v by abel] at hp'
              exact le_of_sq_le_sq (by linarith [sq_nonneg ‖P v‖]) (norm_nonneg v)
            rw [show (M - P) v = M (v - P v) by
              rw [sub_apply, map_sub, ← clm_mul_apply, hMP],
              one_mul]
            exact ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_right hM1 (norm_nonneg _))).trans
              (by rw [one_mul]; exact h1mP)
        let ones : TensorSpace d 1 := WithLp.toLp 2 fun _ => (1 : ℂ)
        let η : TensorSpace d 1 := ones - walledPermVec d 1 1
        have hMo : M ones = ones := by
          have h1 : ∀ a, tensorPowerOp 1 (U a).1 ones = ones := fun a => by
            ext q; simp only [tensorPowerOp, LinearMap.coe_toContinuousLinearMap',
              Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
              dotProduct, tensorPowerMatrix, Matrix.of_apply, ones, mul_one, Fin.prod_univ_one,
              Fintype.sum_prod_type, U, permMat, (apply_ite star), star_one, star_zero]
            have hr : ∀ (σ : Equiv.Perm (Fin d)) (i : Fin d),
                ∑ j : Fin 1 → Fin d, (if σ (j 0) = i then (1 : ℂ) else 0) = 1 := fun σ i => by
              let e1 : Fin d ≃ (Fin 1 → Fin d) :=
                { toFun := fun c _ => c, invFun := fun f => f 0,
                  left_inv := fun _ => rfl,
                  right_inv := fun f => funext fun k => by rw [Subsingleton.elim k 0] }
              rw [← Equiv.sum_comp e1]
              simp [e1, ← Equiv.eq_symm_apply]
            let σa := mobiusPerm p (modpMat2 p (sanovGen ↑a))
            refine (Finset.sum_congr rfl
              (g := fun x : Fin 1 → Fin d => if σa (x 0) = q.1 0 then (1 : ℂ) else 0)
              fun x _ => ?_).trans (hr σa (q.1 0))
            by_cases hx : σa (x 0) = q.1 0
            · simp only [σa, hx, ↓reduceIte, one_mul]; exact hr σa (q.2 0)
            · simp only [σa, hx, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          simp only [M, momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply, h1,
            Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hKR, one_smul]
        have hPo : P ones = walledPermVec d 1 1 := by
          have hm : P ones ∈ LinearMap.range P.toLinearMap := ⟨ones, rfl⟩
          rw [(schur_weyl_haar_fixed_space (by omega : 1 ≤ d)).1,
            Submodule.mem_span_range_iff_exists_fun] at hm
          rcases hm with ⟨c, hc⟩
          rw [show (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} by
            ext π; simp [Subsingleton.elim π 1], Finset.sum_singleton] at hc
          have hip : (inner ℂ (walledPermVec d 1 1) (P ones)) = (d : ℂ) := by
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
              hsa,
              (hfix _).mpr (fun V => tensorPowerOp_walledPermVec V 1),
              EuclideanSpace.inner_eq_star_dotProduct]
            simp only [dotProduct, walledPermVec, ones, Pi.star_apply, Equiv.Perm.coe_one,
              Function.comp_id, Fintype.sum_prod_type]
            refine (Finset.sum_congr rfl (g := fun _ => (1 : ℂ)) fun x _ =>
              (Finset.sum_congr rfl (g := fun y => if y = x then (1 : ℂ) else 0) fun y _ => by
                by_cases h : y = x <;> simp [h]).trans (by simp)).trans
              (by simp)
          have hww : (inner ℂ (walledPermVec d 1 1) (walledPermVec d 1 1)) = (d : ℂ) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, walledPermVec, Pi.star_apply, (apply_ite star),
              Fintype.sum_prod_type, Fintype.card_fin]
          rw [← hc, inner_smul_right, hww] at hip
          have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp_prime.pos; omega)
          have hc1 : c 1 = 1 := mul_right_cancel₀ hd_ne (by simpa using hip)
          rw [← hc, hc1, one_smul]
        have hMW : M (walledPermVec d 1 1) = walledPermVec d 1 1 := by
          simp only [M, momentOp, smul_apply, FunLike.coe_sum, Finset.sum_apply,
            tensorPowerOp_walledPermVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hKR, one_smul]
        have hη_ne : η ≠ 0 := fun h0 => by
          have hd2' : 2 ≤ d := by have := hp_prime.two_le; omega
          let q : TensorIdx d 1 := (fun _ => ⟨0, by omega⟩, fun _ => ⟨1, by omega⟩)
          have hnq : q.2 ≠ q.1 ∘ (1 : Equiv.Perm (Fin 1)) := fun h => by
            have := congrArg Fin.val (congrFun h 0); simp [q] at this
          have := congrArg (fun w : TensorSpace d 1 => w.ofLp q) h0
          simp only [Equiv.Perm.coe_one, Function.comp_id] at hnq
          simp [η, ones, walledPermVec, hnq] at this
        have hge : 1 ≤ ‖M - P‖ := by
          have := (M - P).le_opNorm η
          rw [sub_apply, show M η = η by simp [η, hMo, hMW],
            show P η = 0 by
              have hw1 : P (walledPermVec d 1 1) = walledPermVec d 1 1 :=
                (hfix _).mpr fun V => tensorPowerOp_walledPermVec V 1
              simp [η, hPo, hw1],
            sub_zero] at this
          exact le_of_mul_le_mul_right (by simpa using this) (norm_pos_iff.mpr hη_ne)
        exact le_antisymm hle hge
    · -- `t ≥ 2`: direct real orthogonal Sanov-Steinberg ensemble `sanovSteinbergEnsemble p (K p)`!
      have ht2 : 2 ≤ t := by omega
      let C : ℝ := max (catalanNum t : ℝ) 1
      have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      refine ⟨K, C, hC_pos, hK_tend, hK_ev, fun D₀ => ?_⟩
      rcases Filter.eventually_atTop.mp hK_sanov_ev with ⟨N₁, hN₁⟩
      rcases Nat.exists_infinite_primes (max (max D₀ N₁) 3) with ⟨p, hp_ge, hp_prime⟩
      let _ : Fact p.Prime := ⟨hp_prime⟩
      rcases hN₁ p (by omega) with ⟨hK2, hKlt⟩
      rcases (orthogonal_brauer_pseudodesign).1 (K p) t p (by omega) ht hKlt with
        ⟨hinj, _, hcat, _, hoff, hgap⟩
      refine ⟨p, by omega, hp_prime.two_le, sanovSteinbergEnsemble p (K p), hinj, ?_, hgap ht2⟩
      refine ⟨freeAltLocus (K p) t, ?_, fun q hq => ?_⟩
      · calc ((freeAltLocus (K p) t).card : ℝ)
            ≤ (catalanNum t : ℝ) * (K p : ℝ) ^ t := by exact_mod_cast hcat
          _ ≤ C * (K p : ℝ) ^ t :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
        calc ‖wordTrace t (sanovSteinbergEnsemble p (K p)) q.1 q.2‖
            ≤ 1 / (p : ℝ) := hoff q.1 q.2 hq
          _ ≤ 1 / Real.sqrt (p : ℝ) :=
              div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by positivity))
                (by rw [Real.sqrt_le_left (by positivity)]; nlinarith)
          _ ≤ C / Real.sqrt (p : ℝ) :=
              div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
  · -- Regime II: fixed `K ≥ 2`, `0 < c < (2 log(1 + 8K))⁻¹`, both `O(p)` and `USp(2p)` witnesses!
    intro K hK
    have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    set L : ℝ := Real.log (1 + 8 * (K : ℝ))
    have hL_pos : 0 < L := Real.log_pos (by linarith)
    set c_max : ℝ := (2 * L)⁻¹
    refine ⟨inv_pos.mpr (by positivity), fun c hc_pos hc_lt => ?_⟩
    let C : ℕ → ℝ := fun t => max (((freeAltLocus K t).card : ℝ) / (K : ℝ) ^ t) 1
    have hC_pos : ∀ t : ℕ, 0 < C t := fun t => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hC_tend : Filter.Tendsto (fun t : ℕ => C t / (K : ℝ) ^ t) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto
          (fun t : ℕ => ((freeAltLocus K t).card : ℝ) / (K : ℝ) ^ (2 * t))
          Filter.atTop (nhds 0) :=
        sanov_free_group_and_catalan_locus.2.2.2.2.2.2.2.2 hK
      have h2 : Filter.Tendsto (fun t : ℕ => (1 : ℝ) / (K : ℝ) ^ t) Filter.atTop (nhds 0) := by
        simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < (K : ℝ) by linarith))
      refine squeeze_zero (fun t => div_nonneg (hC_pos t).le (by positivity)) (fun t => ?_)
        (by simpa using h1.add h2)
      simp only [C]
      rcases max_cases (((freeAltLocus K t).card : ℝ) / (K : ℝ) ^ t) 1 with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, div_div, ← pow_add, show t + t = 2 * t by omega]
        exact le_add_of_nonneg_right (by positivity)
      · rw [hm, one_div]
        linarith [show (0 : ℝ) ≤ ((freeAltLocus K t).card : ℝ) / (K : ℝ) ^ (2 * t) by positivity]
    have h2cL : 2 * c * L < 1 := by
      have := (lt_inv_comm₀ hc_pos (show (0 : ℝ) < 2 * L by positivity)).mp hc_lt
      have hmul := mul_lt_mul_of_pos_left hc_lt (show (0 : ℝ) < 2 * L by positivity)
      rw [mul_inv_cancel₀ (by positivity)] at hmul; linarith
    -- For every sufficiently large `x : ℝ`, `4 * K * (1 + 8K)^(2 * ⌊c log x⌋) < x`!
    have hev_sanov : ∀ᶠ n : ℕ in Filter.atTop,
        2 ≤ Nat.floor (c * Real.log ((2 * n : ℕ) : ℝ)) ∧
        2 ≤ Nat.floor (c * Real.log (n : ℝ)) ∧
        2 * K * (1 + 8 * K) ^ (2 * Nat.floor (c * Real.log ((2 * n : ℕ) : ℝ))) < n := by
      set δ : ℝ := 1 - 2 * c * L
      have hδ : 0 < δ := by linarith
      have hlog_tend : Filter.Tendsto (fun n : ℕ => c * Real.log (n : ℝ))
          Filter.atTop Filter.atTop :=
        (Real.tendsto_log_atTop.comp (Nat.mono_cast.tendsto_atTop_atTop
          exists_nat_ge)).const_mul_atTop hc_pos
      have hrpow_tend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hδ).comp (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge)
      set A : ℝ := 2 * (K : ℝ) * (2 : ℝ) ^ (2 * c * L)
      filter_upwards [hlog_tend.eventually_ge_atTop 2,
        hrpow_tend.eventually_gt_atTop A, Filter.eventually_ge_atTop 2] with n hlog2 hrp hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h2n_ge : (n : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by push_cast; linarith
      have ht_n : 2 ≤ Nat.floor (c * Real.log (n : ℝ)) := Nat.le_floor hlog2
      have ht_2n : 2 ≤ Nat.floor (c * Real.log ((2 * n : ℕ) : ℝ)) :=
        Nat.le_floor (hlog2.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log hn_pos h2n_ge) hc_pos.le))
      refine ⟨ht_2n, ht_n, ?_⟩
      set td := Nat.floor (c * Real.log ((2 * n : ℕ) : ℝ))
      have htd_le : (td : ℝ) ≤ c * Real.log (2 * (n : ℝ)) := by
        have h1le : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
        have hfl := Nat.floor_le (a := c * Real.log ((2 * n : ℕ) : ℝ))
          (mul_nonneg hc_pos.le (Real.log_nonneg h1le))
        have h2n : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
        exact h2n ▸ hfl
      have hpow_le : (1 + 8 * (K : ℝ)) ^ (2 * td) ≤ (2 * (n : ℝ)) ^ (2 * c * L) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (show (0 : ℝ) < 1 + 8 * (K : ℝ) by linarith),
          Real.rpow_def_of_pos (by positivity)]
        refine Real.exp_le_exp.mpr ?_
        change L * ((2 * td : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) * (2 * c * L)
        push_cast; nlinarith
      have hlt : 2 * (K : ℝ) * (1 + 8 * (K : ℝ)) ^ (2 * td) < (n : ℝ) := by
        calc 2 * (K : ℝ) * (1 + 8 * (K : ℝ)) ^ (2 * td)
            ≤ 2 * (K : ℝ) * (2 * (n : ℝ)) ^ (2 * c * L) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = A * (n : ℝ) ^ (2 * c * L) := by
              rw [Real.mul_rpow zero_le_two hn_pos.le]; simp only [A]; ring
          _ < (n : ℝ) ^ δ * (n : ℝ) ^ (2 * c * L) :=
              mul_lt_mul_of_pos_right hrp (Real.rpow_pos_of_pos hn_pos _)
          _ = (n : ℝ) := by
              rw [← Real.rpow_add hn_pos, show δ + 2 * c * L = 1 by simp [δ], Real.rpow_one]
      exact_mod_cast hlt
    refine ⟨C, hC_pos, hC_tend, fun D₀ => ?_⟩
    rcases Filter.eventually_atTop.mp hev_sanov with ⟨N₁, hN₁⟩
    rcases Nat.exists_infinite_primes (max (max D₀ N₁) 3) with ⟨p, hp_ge, hp_prime⟩
    let _ : Fact p.Prime := ⟨hp_prime⟩
    rcases hN₁ p (by omega) with ⟨ht_2p, ht_p, hsan_2p⟩
    have hsan_p : 2 * K * (1 + 8 * K) ^ (2 * Nat.floor (c * Real.log (p : ℝ))) < p := by
      have hle_t : Nat.floor (c * Real.log (p : ℝ)) ≤
          Nat.floor (c * Real.log ((2 * p : ℕ) : ℝ)) :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left
          (Real.log_le_log (Nat.cast_pos.mpr hp_prime.pos) (by push_cast; linarith)) hc_pos.le)
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (by omega))) hsan_2p
    constructor
    · set tp := Nat.floor (c * Real.log (p : ℝ))
      rcases (orthogonal_brauer_pseudodesign).1 K tp p (by omega) (by omega) hsan_p with
        ⟨hinj, horth, _, _, hoff, hgap⟩
      refine ⟨p, hp_prime, by omega, ht_p, sanovSteinbergEnsemble p K, hinj, horth, ?_, hgap ht_p⟩
      refine ⟨freeAltLocus K tp, ?_, fun q hq => ?_⟩
      · calc ((freeAltLocus K tp).card : ℝ)
            = (((freeAltLocus K tp).card : ℝ) / (K : ℝ) ^ tp) * (K : ℝ) ^ tp := by
              rw [div_mul_cancel₀ _ (by positivity)]
          _ ≤ C tp * (K : ℝ) ^ tp :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
        calc ‖wordTrace tp (sanovSteinbergEnsemble p K) q.1 q.2‖
            ≤ 1 / (p : ℝ) := hoff q.1 q.2 hq
          _ ≤ 1 / Real.sqrt (p : ℝ) :=
              div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by positivity))
                (by rw [Real.sqrt_le_left (by positivity)]; nlinarith)
          _ ≤ C tp / Real.sqrt (p : ℝ) :=
              div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    · set td := Nat.floor (c * Real.log ((2 * p : ℕ) : ℝ))
      rcases (symplectic_pseudodesign_and_frame_potentials).1 K td p (by omega) (by omega)
        hsan_2p with ⟨hinj, hsymp, _, hoff, hgap, _⟩
      refine ⟨p, hp_prime, by omega, ht_2p, symplecticSteinbergEnsemble p K, hinj, hsymp, ?_,
        hgap ht_2p⟩
      refine ⟨freeAltLocus K td, ?_, fun q hq => ?_⟩
      · calc ((freeAltLocus K td).card : ℝ)
            = (((freeAltLocus K td).card : ℝ) / (K : ℝ) ^ td) * (K : ℝ) ^ td := by
              rw [div_mul_cancel₀ _ (by positivity)]
          _ ≤ C td * (K : ℝ) ^ td :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
        have hsqrt : Real.sqrt ((2 * p : ℕ) : ℝ) ≤ (p : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]; push_cast; nlinarith
        calc ‖wordTrace td (symplecticSteinbergEnsemble p K) q.1 q.2‖
            ≤ 2 / (2 * (p : ℝ)) := hoff q.1 q.2 hq
          _ = 1 / (p : ℝ) := by field_simp
          _ ≤ 1 / Real.sqrt ((2 * p : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by
                omega))) hsqrt
          _ ≤ C td / Real.sqrt ((2 * p : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

end Mathoverflow506322

end
