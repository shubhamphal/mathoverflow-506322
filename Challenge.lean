module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

namespace Mathoverflow506322

abbrev TensorIdx (d t : ℕ) : Type :=
  (Fin t → Fin d) × (Fin t → Fin d)

abbrev TensorSpace (d t : ℕ) : Type :=
  EuclideanSpace ℂ (TensorIdx d t)

def tensorPowerMatrix {d : ℕ} (t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (TensorIdx d t) (TensorIdx d t) ℂ :=
  Matrix.of fun p q =>
    (∏ r : Fin t, U (p.1 r) (q.1 r)) * (∏ r : Fin t, star (U (p.2 r) (q.2 r)))

noncomputable def tensorPowerOp {d : ℕ} (t : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) :
    TensorSpace d t →L[ℂ] TensorSpace d t :=
  (Matrix.toEuclideanLin (tensorPowerMatrix t U)).toContinuousLinearMap

noncomputable def momentOp {d K : ℕ} (t : ℕ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) :
    TensorSpace d t →L[ℂ] TensorSpace d t :=
  ((K : ℂ)⁻¹) • ∑ a : Fin K, tensorPowerOp t (U a).1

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

def IsApproxUnitaryDesign {d K : ℕ} (t : ℕ) (ε : ℝ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ‖momentOp t U - haarMomentOp d t‖ ≤ ε

def IsExactUnitaryDesign {d K : ℕ} (t : ℕ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  momentOp t U = haarMomentOp d t

noncomputable def normalizedTrace {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ((d : ℂ)⁻¹) * X.trace

noncomputable def wordTrace {d K : ℕ} (t : ℕ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) (I J : Fin t → Fin K) : ℂ :=
  normalizedTrace ((List.ofFn fun r : Fin t => star (U (I r)).1 * (U (J r)).1).prod)

def IsStratifiedHaarLike {d K : ℕ} (t : ℕ) (C : ℝ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ B : Finset ((Fin t → Fin K) × (Fin t → Fin K)),
    (B.card : ℝ) ≤ C * (K : ℝ) ^ t ∧
    ∀ p : (Fin t → Fin K) × (Fin t → Fin K), p ∉ B →
      ‖wordTrace t U p.1 p.2‖ ≤ C / Real.sqrt (d : ℝ)

noncomputable def framePotential {d K : ℕ} (t : ℕ)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ) : ℝ :=
  ((K : ℝ) ^ 2)⁻¹ * ∑ i : Fin K, ∑ j : Fin K,
    ‖(star (U i).1 * (U j).1).trace‖ ^ (2 * t)

noncomputable def hsNormSq {d t : ℕ}
    (T : TensorSpace d t →L[ℂ] TensorSpace d t) : ℝ :=
  ∑ q : TensorIdx d t, ‖T (EuclideanSpace.single q 1)‖ ^ 2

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
  sorry

def walledPermVec (d t : ℕ) (π : Equiv.Perm (Fin t)) : TensorSpace d t :=
  WithLp.toLp 2 fun p => if p.2 = p.1 ∘ π then (1 : ℂ) else 0

theorem schur_weyl_haar_fixed_space {d t : ℕ} (hdt : t ≤ d) :
    let P := haarMomentOp d t
    LinearMap.range P.toLinearMap =
      Submodule.span ℂ (Set.range (walledPermVec d t)) ∧
    LinearIndependent ℂ (walledPermVec d t) ∧
    Module.finrank ℂ (LinearMap.range P.toLinearMap) = Nat.factorial t ∧
    hsNormSq P = (Nat.factorial t : ℝ) := by
  sorry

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
  sorry

def sanovGen (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1 + 4 * ((a : ℤ) + 1) else -8 * ((a : ℤ) + 1) ^ 2
    else
      if j = 0 then 2 else 1 - 4 * ((a : ℤ) + 1)

def sanovGenInv (a : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j =>
    if i = 0 then
      if j = 0 then 1 - 4 * ((a : ℤ) + 1) else 8 * ((a : ℤ) + 1) ^ 2
    else
      if j = 0 then -2 else 1 + 4 * ((a : ℤ) + 1)

def freeStep {K : ℕ} (x : Fin K × Bool) : List (Fin K × Bool) → List (Fin K × Bool)
  | [] => [x]
  | y :: ys => if x.1 = y.1 ∧ x.2 = !y.2 then ys else x :: y :: ys

def freeReduce {K : ℕ} (w : List (Fin K × Bool)) : List (Fin K × Bool) :=
  w.foldr freeStep []

def altWord {K : ℕ} (t : ℕ) (I J : Fin t → Fin K) : List (Fin K × Bool) :=
  (List.ofFn fun r : Fin t => [(I r, false), (J r, true)]).flatten

def freeAltLocus (K t : ℕ) : Finset ((Fin t → Fin K) × (Fin t → Fin K)) :=
  Finset.univ.filter fun p => freeReduce (altWord t p.1 p.2) = []

def catalanNum (t : ℕ) : ℕ :=
  Nat.choose (2 * t) t / (t + 1)

def sanovLetter {K : ℕ} (x : Fin K × Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  if x.2 then sanovGen x.1.1 else sanovGenInv x.1.1

def sanovWord {K : ℕ} (w : List (Fin K × Bool)) : Matrix (Fin 2) (Fin 2) ℤ :=
  (w.map sanovLetter).prod

def IsScalarMat2 (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∃ c : ZMod p, g = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))

def modpMat2 (p : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  A.map (Int.castRingHom (ZMod p))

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
  sorry

noncomputable def householderBasis (d : ℕ) (j : Fin d) (x : Fin (d + 1)) : ℝ :=
  let s : ℝ := Real.sqrt ((d : ℝ) + 1)
  if x.1 < d then
    (if x.1 = j.1 then 1 else 0) - (s * (s - 1))⁻¹
  else
    s⁻¹

noncomputable def stdPermReal (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j k => ∑ x : Fin (d + 1), householderBasis d j (σ x) * householderBasis d k x

noncomputable def stdPermMatrix (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    Matrix (Fin d) (Fin d) ℂ :=
  (stdPermReal d σ).map (algebraMap ℝ ℂ)

def IsRealOrthogonalMatrix {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin d, star (O i j) = O i j) ∧ O * O.transpose = 1

noncomputable def stdPermUnitary (d : ℕ) (σ : Equiv.Perm (Fin (d + 1))) :
    Matrix.unitaryGroup (Fin d) ℂ :=
  @dite _ (1 ≤ d ∧ stdPermMatrix d σ ∈ Matrix.unitaryGroup (Fin d) ℂ) (Classical.propDecidable _)
    (fun h => ⟨stdPermMatrix d σ, h.2⟩) (fun _ => 1)

noncomputable def mobiusFun (p : ℕ) (g : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Option (ZMod p) → Option (ZMod p)
  | none => if g 1 0 = 0 then none else some (g 0 0 * (g 1 0)⁻¹)
  | some z =>
      if g 1 0 * z + g 1 1 = 0 then none
      else some ((g 0 0 * z + g 0 1) * (g 1 0 * z + g 1 1)⁻¹)

noncomputable def projLineEquiv (p : ℕ) [Fact p.Prime] : Option (ZMod p) ≃ Fin (p + 1) :=
  (Equiv.optionCongr (ZMod.finEquiv p).symm.toEquiv).trans (finSuccEquivLast (n := p)).symm

noncomputable def mobiusPerm (p : ℕ) [Fact p.Prime] (g : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Equiv.Perm (Fin (p + 1)) :=
  @dite _ (Function.Bijective (mobiusFun p g)) (Classical.propDecidable _)
    (fun h => ((projLineEquiv p).symm.trans (Equiv.ofBijective (mobiusFun p g) h)).trans
      (projLineEquiv p))
    (fun _ => 1)

noncomputable def steinbergUnitary (p : ℕ) [Fact p.Prime]
    (g : Matrix (Fin 2) (Fin 2) (ZMod p)) : Matrix.unitaryGroup (Fin p) ℂ :=
  stdPermUnitary p (mobiusPerm p g)

noncomputable def sanovSteinbergEnsemble (p K : ℕ) [Fact p.Prime] :
    Fin K → Matrix.unitaryGroup (Fin p) ℂ :=
  fun a => steinbergUnitary p (modpMat2 p (sanovGen a.1))

theorem realOrthogonal_momentOp_gap_eq_one {d K t : ℕ} (hd : 2 ≤ d) (hK : 1 ≤ K) (ht : 2 ≤ t)
    (U : Fin K → Matrix.unitaryGroup (Fin d) ℂ)
    (horth : ∀ a : Fin K, IsRealOrthogonalMatrix (U a).1) :
    ‖momentOp t U - haarMomentOp d t‖ = 1 := by
  sorry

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
  sorry

def symplecticForm (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  Matrix.of fun i j =>
    if i.1 + m = j.1 then 1 else if j.1 + m = i.1 then -1 else 0

def IsCompactSymplecticMatrix {m : ℕ} (V : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) : Prop :=
  V ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ ∧
  V * symplecticForm m * V.transpose = symplecticForm m

def kroneckerTwo {d : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ :=
  Matrix.of fun i j =>
    if hd : 0 < d then
      Q (if i.1 < d then 0 else 1) (if j.1 < d then 0 else 1) *
        A ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ ⟨j.1 % d, Nat.mod_lt j.1 hd⟩
    else 0

noncomputable def su2GenA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (3 + 4 * Complex.I) / 5 else 0)
    else (if j = 0 then 0 else (3 - 4 * Complex.I) / 5)

noncomputable def su2GenB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then (3 : ℂ) / 5 else (4 : ℂ) / 5)
    else (if j = 0 then -(4 : ℂ) / 5 else (3 : ℂ) / 5)

noncomputable def su2SympGen : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => su2GenA
  | a + 1 => su2GenB ^ (a + 1) * su2GenA * su2GenB ^ (a + 1)

noncomputable def symplecticSteinbergEnsemble (p K : ℕ) [Fact p.Prime] :
    Fin K → Matrix.unitaryGroup (Fin (2 * p)) ℂ :=
  fun a =>
    @dite _ (kroneckerTwo (su2SympGen a.1) (sanovSteinbergEnsemble p K a).1 ∈
        Matrix.unitaryGroup (Fin (2 * p)) ℂ) (Classical.propDecidable _)
      (fun h => ⟨kroneckerTwo (su2SympGen a.1) (sanovSteinbergEnsemble p K a).1, h⟩)
      (fun _ => 1)

noncomputable def transposeSelfTrace {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  normalizedTrace (U.transpose * U)

theorem compactSymplectic_momentOp_gap_eq_one {m K t : ℕ} (hm : 2 ≤ m) (hK : 1 ≤ K) (ht : 2 ≤ t)
    (V : Fin K → Matrix.unitaryGroup (Fin (2 * m)) ℂ)
    (hsymp : ∀ a : Fin K, IsCompactSymplecticMatrix (V a).1) :
    ‖momentOp t V - haarMomentOp (2 * m) t‖ = 1 := by
  sorry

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
  sorry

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
  sorry

end Mathoverflow506322

end
