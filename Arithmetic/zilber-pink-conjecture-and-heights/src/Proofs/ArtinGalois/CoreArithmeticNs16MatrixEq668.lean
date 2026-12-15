import Mathlib
import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U.CoreArithmeticNs16
open PureShimura Matrix

section
variable {n : ℕ}

theorem matrix_eq_lem_668 (A : Matrix (Fin n) (Fin n) ℝ) (h : A ^ 3 = -A) : (A.rank : ℝ) = -(A ^ 2).trace := by
  set E : Matrix (Fin n) (Fin n) ℝ := -(A ^ 2) with hE
  have h_step_hyp_8266 : E * A = A := by
    rw [hE, neg_mul, ← pow_succ, h, neg_neg]
  have h_step_hyp_46682 : A * -A = E := by rw [hE, mul_neg, ← sq]
  have coreArithmeticDef_2274 : E * E = E := by
    calc E * E = -(A ^ 2) * E := rfl
      _ = -(A * (A * E)) := by rw [sq, neg_mul, mul_assoc]
      _ = -(A * A) := by
        rw [show A * E = -(A ^ 3) by rw [hE, mul_neg, ← pow_succ']]
        rw [h, neg_neg]
      _ = E := by rw [hE, sq]
  have hr : A.rank = E.rank := by
    apply le_antisymm
    · calc A.rank = (E * A).rank := by rw [h_step_hyp_8266]
        _ ≤ E.rank := Matrix.rank_mul_le_left _ _
    · calc E.rank = (A * -A).rank := by rw [h_step_hyp_46682]
        _ ≤ A.rank := Matrix.rank_mul_le_left _ _
  have hi : IsIdempotentElem E.mulVecLin := by
    show E.mulVecLin * E.mulVecLin = E.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, coreArithmeticDef_2274]
  have ht : LinearMap.trace ℝ _ E.mulVecLin = (E.rank : ℝ) := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  have polynomial_rings_eq_lem_2624 : LinearMap.trace ℝ _ E.mulVecLin = E.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [hr, ← ht, polynomial_rings_eq_lem_2624, hE, Matrix.trace_neg]

variable (L : MatrixMatrixSumStruct n)

theorem artin_galois_mem_of_cont_lem_4 : Continuous fun J : Fin n → ℝ => -((ad L ℝ J) ^ 2).trace := by
  unfold ad
  fun_prop

theorem artin_galois_mem_lem_216 {J J' : Fin n → ℝ} (h : J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J) : matrix_linear_prop_of_mvpoly_poly_lem_2 L J' = matrix_linear_prop_of_mvpoly_poly_lem_2 L J :=
  (connectedComponentIn_eq h).symm

theorem artin_galois_eq_lem_982 {J J' : Fin n → ℝ} (h : J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J) : matrixLinearDef_510 L J' = matrixLinearDef_510 L J := by
  have hs : IsPreconnected (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) := isPreconnected_connectedComponentIn
  have matrix_eq_zero_lem_168 : J ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨J', h⟩)
  have key : ∀ a ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∀ b ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, (ad L ℝ a).rank ≤ (ad L ℝ b).rank := by
    intro a ha b hb
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hf := (artin_galois_mem_of_cont_lem_4 L).continuousOn (s := matrix_linear_prop_of_mvpoly_poly_lem_2 L J)
    have core_arithmetic_eq_lem_15176 : ∀ p ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, -((ad L ℝ p) ^ 2).trace = ((ad L ℝ p).rank : ℝ) := fun p hp =>
      (matrix_eq_lem_668 _ (connectedComponentIn_subset _ _ hp).1).symm
    have hmem : ((ad L ℝ b).rank : ℝ) + 1 / 2 ∈ Set.Icc (-((ad L ℝ b) ^ 2).trace) (-((ad L ℝ a) ^ 2).trace) := by
      rw [core_arithmetic_eq_lem_15176 b hb, core_arithmetic_eq_lem_15176 a ha]
      constructor
      · linarith
      · have : ((ad L ℝ b).rank : ℝ) + 1 ≤ (ad L ℝ a).rank := by exact_mod_cast hlt
        linarith
    obtain ⟨p, hp, h_step_hyp_45388⟩ := hs.intermediate_value hb ha hf hmem
    dsimp only at h_step_hyp_45388
    rw [core_arithmetic_eq_lem_15176 p hp] at h_step_hyp_45388
    have h2 : ((2 * (ad L ℝ p).rank : ℕ) : ℝ) = ((2 * (ad L ℝ b).rank + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 := Nat.cast_injective h2
    omega
  unfold matrixLinearDef_510
  rw [le_antisymm (key J' h J matrix_eq_zero_lem_168) (key J matrix_eq_zero_lem_168 J' h)]

end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

def IsMatrixMemPred18 (AbelianHeightsNs490 : Set (Fin n → ℝ)) (d : ℕ) (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ AbelianHeightsNs490 ∧ (ad L ℝ J).map Complex.ofReal * Matrix.of B = Complex.I • Matrix.of B ∧ (Matrix.of B).rank = d

def IsMatrixDetNormExistsPred4 (AbelianHeightsNs490 : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOn ℂ f {B | ∃ J, IsMatrixMemPred18 L AbelianHeightsNs490 d J B} ∧
  (∀ J B, IsMatrixMemPred18 L AbelianHeightsNs490 d J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B) ∧
  (∀ γ ∈ Γ, ∀ J B, IsMatrixMemPred18 L AbelianHeightsNs490 d J B → f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B) ∧
  ∃ C : ℝ, ∀ J B, IsMatrixMemPred18 L AbelianHeightsNs490 d J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * matrix_linear_mem_lem_2370 L ℂ * Matrix.of B).det‖ ^ k ≤ C

theorem artin_galois_iff_lem_622 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : MatrixLinearNs718 L J₀ → ℂ} :
    IsForm L J₀ Γ k f ↔ IsMatrixDetNormExistsPred4 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (matrixLinearDef_510 L J₀) Γ k f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

def IsAbsIffPred32 (AbelianHeightsNs490 : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k, IsMatrixDetNormExistsPred4 L AbelianHeightsNs490 d Γ k f) ∧
    W = {J ∈ AbelianHeightsNs490 | ∀ f ∈ T, ∀ B, IsMatrixMemPred18 L AbelianHeightsNs490 d J B → f B = 0}

theorem artin_galois_iff_lem_640 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)} :
    Closed2 L J₀ Γ W ↔ IsAbsIffPred32 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (matrixLinearDef_510 L J₀) Γ W :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (artin_galois_iff_lem_622 L).1 hk⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (artin_galois_iff_lem_622 L).2 hk⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : matrix_linear_prop_of_mvpoly_poly_lem_2 L J' = matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (h2 : matrixLinearDef_510 L J' = matrixLinearDef_510 L J)
include h1 h2

theorem artin_galois_eq_lem_8240 : Closed2 L J' = Closed2 L J := by
  funext Γ W
  apply propext
  rw [artin_galois_iff_lem_640, artin_galois_iff_lem_640, h1, h2]

theorem artin_galois_eq_lem_7340 : Subvariety L J' = Subvariety L J := by
  funext Γ W
  unfold Subvariety
  rw [artin_galois_eq_lem_8240 h1 h2]

theorem artin_galois_eq_lem_3080 : chains_2 L J' = chains_2 L J := by
  funext Γ W
  unfold chains_2
  rw [artin_galois_eq_lem_7340 h1 h2]

theorem artin_galois_eq_lem_3468 : PureShimura.dim L J' = PureShimura.dim L J := by
  funext Γ W
  unfold PureShimura.dim
  rw [artin_galois_eq_lem_3080 h1 h2]

omit h2 in
theorem artin_galois_eq_lem_9002 : IsAbsExistsPred6 L J' = IsAbsExistsPred6 L J := by
  funext U
  unfold IsAbsExistsPred6
  rw [h1]

omit h2 in
theorem artin_galois_eq_lem_7182 : WittSubspaceNs904 L J' = WittSubspaceNs904 L J := by
  funext Γ S
  unfold WittSubspaceNs904
  rw [artin_galois_eq_lem_9002 h1]

theorem artin_galois_eq_lem_9538 : defect L J' = defect L J := by
  funext Γ W
  unfold defect
  rw [artin_galois_eq_lem_7182 h1, artin_galois_eq_lem_3468 h1 h2]

theorem artin_galois_eq_lem_4770 : Optimal L J' = Optimal L J := by
  funext Γ V W
  unfold Optimal
  rw [artin_galois_eq_lem_7340 h1 h2, artin_galois_eq_lem_9538 h1 h2]

omit h2 in
theorem mvpoly_poly_eq_lem_2572 : IsMatrixLinearEqPred634 L J' = IsMatrixLinearEqPred634 L J := by
  funext γ
  unfold IsMatrixLinearEqPred634
  rw [h1]

end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)
open MvPolynomial

def artinGaloisDef_870 (AbelianHeightsNs490 : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (W : Set (Fin n → ℝ)) :
    Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IsMatrixMemPred18 L AbelianHeightsNs490 d J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def IsArtinGaloisPropPred66 (AbelianHeightsNs490 : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ)) {r : ℕ}
    (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M R : ℕ) (ζ : ℂ) : Prop :=
  r ≤ R ∧
  (∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsMatrixDetNormExistsPred4 L AbelianHeightsNs490 d (lv M) k (θ i)) ∧
    ∀ j f, IsMatrixDetNormExistsPred4 L AbelianHeightsNs490 d (lv M) (k * j) f → ∀ x ∈ artinGaloisDef_870 L AbelianHeightsNs490 d θ AbelianHeightsNs490, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IsMatrixMemPred18 L AbelianHeightsNs490 d J B → f B * eval (θ · B) Q = eval (θ · B) P) ∧
  0 ∉ artinGaloisDef_870 L AbelianHeightsNs490 d θ AbelianHeightsNs490 ∧
  (∀ J ∈ AbelianHeightsNs490, ∀ J' ∈ AbelianHeightsNs490, artinGaloisDef_870 L AbelianHeightsNs490 d θ {J} = artinGaloisDef_870 L AbelianHeightsNs490 d θ {J'} → ∃ γ ∈ lv M, J' = arithmeticAction γ J) ∧
  (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PureShimuraBounds.MatrixLinearNs466 R P ∧ aeval (fun _ => ζ) P = 0) ∧
  ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, PureShimuraBounds.MatrixLinearNs466 R P) ∧ artinGaloisDef_870 L AbelianHeightsNs490 d θ AbelianHeightsNs490 =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

theorem artin_galois_iff_lem_412 {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → MatrixLinearNs718 L J₀ → ℂ} {M R : ℕ} {ζ : ℂ} :
    PureShimuraBounds.ArtinGaloisNs80 L J₀ θ M R ζ ↔ IsArtinGaloisPropPred66 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (matrixLinearDef_510 L J₀) (PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476 L J₀) θ M R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (artin_galois_iff_lem_622 L).1 (c i), fun j f hf => e j f ((artin_galois_iff_lem_622 L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
     ⟨a, ⟨k, b, c, fun i => (artin_galois_iff_lem_622 L).2 (e i), fun j f hf => g j f ((artin_galois_iff_lem_622 L).1 hf)⟩, p, q, s, t⟩⟩

def IsArtinGaloisPropPred12 (AbelianHeightsNs490 : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (K : Set ℂ) (δ : ℝ)
    (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ AbelianHeightsNs490 | ∀ P ∈ 𝒢, ∀ x ∈ artinGaloisDef_870 L AbelianHeightsNs490 d θ {J}, eval x P = 0}

def IsArtinGaloisPropPred42 (AbelianHeightsNs490 : Set (Fin n → ℝ)) (d : ℕ) (OptimalWithin SchemesCurvesNs522 : Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (PolynomialRingsNs272 : Set (Fin n → ℝ) → Prop) (IsArtinGaloisIffPred56 : ℝ → Set (Fin n → ℝ) → Prop) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ)
    (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | OptimalWithin V W}.Finite ∧ ({W | OptimalWithin V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, OptimalWithin V W → (∃ Z, IsArtinGaloisPropPred12 L AbelianHeightsNs490 d θ K ω Z ∧ SchemesCurvesNs522 W Z) ∧
      ∃ S, IsLeast {S | PolynomialRingsNs272 S ∧ W ⊆ S} S ∧ IsArtinGaloisIffPred56 ω' S

def IsArtinGaloisPropPred90 (AbelianHeightsNs490 : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ))
    (ConvexMeasureGenNs : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop)
    (OptimalWithin SchemesCurvesNs522 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (PolynomialRingsNs272 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop) (IsArtinGaloisIffPred56 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop)
    {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), lv M ≤ Γ → Γ ≤ lv 1 → ∀ V, ConvexMeasureGenNs Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), PureShimuraBounds.FinitelyGeneratedOfDegree D K ∧ ζ ∈ K ∧ IsArtinGaloisPropPred12 L AbelianHeightsNs490 d θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → PureShimuraBounds.FinitelyGeneratedOfDegree D K → ζ ∈ K → IsArtinGaloisPropPred12 L AbelianHeightsNs490 d θ K δ V →
      IsArtinGaloisPropPred42 L AbelianHeightsNs490 d (OptimalWithin Γ) (SchemesCurvesNs522 Γ) (PolynomialRingsNs272 Γ) (IsArtinGaloisIffPred56 Γ) θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

theorem artin_galois_iff_lem_464 {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → MatrixLinearNs718 L J₀ → ℂ} {M : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ} :
    PureShimuraBounds.ConvexMeasureNs48 L J₀ θ M ζ C κ ↔ IsArtinGaloisPropPred90 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (matrixLinearDef_510 L J₀) (PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476 L J₀) (Closed2 L J₀) (Optimal L J₀)
      (PureShimuraBounds.Comp2 L J₀) (WittSubspaceNs904 L J₀) (PureShimuraBounds.IsSubmoduleAbsExistsPred56 L J₀) θ M ζ C κ := Iff.rfl

theorem artin_galois_prop_lem_718 {AbelianHeightsNs490 h_step_hyp_350 : Set (Fin n → ℝ)} {d d' : ℕ} {lv matrixLinearDef_832 : ℕ → Subgroup (GL (Fin n) ℤ)}
    {ConvexMeasureGenNs h_step_hyp_24814 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {OptimalWithin h_step_hyp_1908 SchemesCurvesNs522 h_step_hyp_2800 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop}
    {PolynomialRingsNs272 h_step_hyp_12926 : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {IsArtinGaloisIffPred56 h_step_hyp_45292 : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop}
    (e1 : h_step_hyp_350 = AbelianHeightsNs490) (e2 : d' = d) (matrix_linear_eq_lem_9940 : matrixLinearDef_832 = lv) (matrix_linear_eq_lem_662 : h_step_hyp_24814 = ConvexMeasureGenNs) (matrix_linear_eq_lem_8308 : h_step_hyp_1908 = OptimalWithin) (core_arithmetic_eq_lem_18972 : h_step_hyp_2800 = SchemesCurvesNs522)
    (h_eq_hyp_5750 : h_step_hyp_12926 = PolynomialRingsNs272) (witt_subspace_eq_lem_2668 : h_step_hyp_45292 = IsArtinGaloisIffPred56) {r M R : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ}
    (θ' : Fin r → (Fin n → Fin d' → ℂ) → ℂ) (hm : IsArtinGaloisPropPred66 L h_step_hyp_350 d' matrixLinearDef_832 θ' M R ζ)
    (hb : IsArtinGaloisPropPred90 L h_step_hyp_350 d' matrixLinearDef_832 h_step_hyp_24814 h_step_hyp_1908 h_step_hyp_2800 h_step_hyp_12926 h_step_hyp_45292 θ' M ζ C κ) :
    ∃ θ : Fin r → (Fin n → Fin d → ℂ) → ℂ, IsArtinGaloisPropPred66 L AbelianHeightsNs490 d lv θ M R ζ ∧ IsArtinGaloisPropPred90 L AbelianHeightsNs490 d lv ConvexMeasureGenNs OptimalWithin SchemesCurvesNs522 PolynomialRingsNs272 IsArtinGaloisIffPred56 θ M ζ C κ := by
  subst e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 h_eq_hyp_5750 witt_subspace_eq_lem_2668
  exact ⟨θ', hm, hb⟩

def IsAbsIffPred4 (AbelianHeightsNs490 : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsMatrixDetNormExistsPred4 L AbelianHeightsNs490 d Γ k f) ∧
    V = {J ∈ AbelianHeightsNs490 | ∀ f ∈ T, ∀ B, IsMatrixMemPred18 L AbelianHeightsNs490 d J B → f B = 0}

theorem artin_galois_iff_lem_532 {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {δ : ℕ} {V : Set (Fin n → ℝ)} :
    PureShimuraBounds.CutOutInWeight L J₀ Γ δ V ↔ IsAbsIffPred4 L (matrix_linear_prop_of_mvpoly_poly_lem_2 L J₀) (matrixLinearDef_510 L J₀) Γ δ V :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (artin_galois_iff_lem_622 L).1 hk'⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (artin_galois_iff_lem_622 L).2 hk'⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : matrix_linear_prop_of_mvpoly_poly_lem_2 L J' = matrix_linear_prop_of_mvpoly_poly_lem_2 L J) (h2 : matrixLinearDef_510 L J' = matrixLinearDef_510 L J)
include h1 h2

theorem artin_galois_eq_lem_9472 : PureShimuraBounds.CutOutInWeight L J' = PureShimuraBounds.CutOutInWeight L J := by
  funext Γ δ V
  apply propext
  rw [artin_galois_iff_lem_532, artin_galois_iff_lem_532, h1, h2]

theorem artin_galois_eq_lem_5036 : PureShimuraBounds.Comp2 L J' = PureShimuraBounds.Comp2 L J := by
  funext Γ W Z
  unfold PureShimuraBounds.Comp2
  rw [artin_galois_eq_lem_7340 h1 h2]

omit h2 in
theorem artin_galois_eq_lem_9218 : PureShimuraBounds.IsSubmoduleAbsExistsPred56 L J' = PureShimuraBounds.IsSubmoduleAbsExistsPred56 L J := by
  funext Γ ω S
  unfold PureShimuraBounds.IsSubmoduleAbsExistsPred56
  rw [artin_galois_eq_lem_9002 h1]

omit h2 in
theorem artin_galois_eq_lem_1026 : PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476 L J' = PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476 L J := by
  funext M
  unfold PureShimuraBounds.core_arithmetic_eq_of_matrix_lem_476
  rw [mvpoly_poly_eq_lem_2572 h1]

end

theorem artin_galois_eq_lem_7068 : IsArtinGaloisExistsPred218 := by
  intro n L J matrix_eq_zero_lem_168 J' hJ'
  have h1 := artin_galois_mem_lem_216 L hJ'
  have h2 := artin_galois_eq_lem_982 L hJ'
  refine ⟨fun Γ s c => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold PureShimuraBounds.WittSubspaceNs16 at h ⊢
    rw [mvpoly_poly_eq_lem_2572 h1]
    exact h
  · unfold PureShimuraBounds.OptimalBound at h ⊢
    rw [artin_galois_eq_lem_8240 h1 h2, artin_galois_eq_lem_9472 h1 h2, artin_galois_eq_lem_4770 h1 h2, artin_galois_eq_lem_5036 h1 h2] at h
    exact h
  · intro M R r θ' ζ c k hm hb
    obtain ⟨θ, a, b⟩ := artin_galois_prop_lem_718 L h1 h2 (artin_galois_eq_lem_1026 h1) (artin_galois_eq_lem_8240 h1 h2) (artin_galois_eq_lem_4770 h1 h2)
      (artin_galois_eq_lem_5036 h1 h2) (artin_galois_eq_lem_7182 h1) (artin_galois_eq_lem_9218 h1) θ' ((artin_galois_iff_lem_412 L).1 hm) hb
    exact ⟨θ, (artin_galois_iff_lem_412 L).2 a, b⟩

end PureShimuraBounds.U.CoreArithmeticNs16
