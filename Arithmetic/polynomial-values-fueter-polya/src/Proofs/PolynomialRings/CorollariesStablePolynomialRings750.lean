module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart18
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart34

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine MvPolynomial

section Stable

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem polynomial_rings_prop_lem_750 {ι : Type} {v : ι → E}
    (core_arithmetic_eq_lem_15176 : AlgebraicIndependent K v) (n : ℕ) : AlgebraicIndependent K fun i ↦ v i + n := by
  let shift (m : K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval fun i ↦ X i + C m
  have hinv : Function.LeftInverse (shift (-n)) (shift n) := fun p ↦ by
    rw [← AlgHom.comp_apply, show (shift (-n)).comp (shift n) = AlgHom.id K _ from
      algHom_ext fun i ↦ by simp [shift]]
    rfl
  rw [algebraicIndependent_iff_injective_aeval] at core_arithmetic_eq_lem_15176 ⊢
  have : aeval (fun i ↦ v i + n) = (aeval v).comp (shift n) :=
    algHom_ext fun i ↦ by simp [shift]
  rw [this]
  exact core_arithmetic_eq_lem_15176.comp hinv.injective

private theorem polynomial_rings_mem_lem_72 [IsAlgClosed E] {B : Set E}
    (hB : IsTranscendenceBasis K ((↑) : B → E)) (n : ℕ) :
    ∃ f : E →ₐ[K] E, ∀ b ∈ B, f b = b + n := by
  have := hB.isAlgebraic_field
  let L := IntermediateField.adjoin K (Set.range ((↑) : B → E))
  let g : L →ₐ[K] E := (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial B K))
      (algebraicIndependent_iff_injective_aeval.1
        (polynomial_rings_prop_lem_750 hB.1 n))).comp hB.1.aevalEquivField.symm.toAlgHom
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (L := L) (M := E) (E := E) g
  refine ⟨f, fun b hb ↦ ?_⟩
  have hbL : (⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ : L) =
      hB.1.aevalEquivField
        (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K)) (X ⟨b, hb⟩)) :=
    Subtype.ext (by rw [hB.1.aevalEquivField_algebraMap_apply_coe, aeval_X])
  have hfb : f b = g ⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ := by
    rw [← hf]
    rfl
  rw [hfb, hbL]
  simp [g, IsFractionRing.lift_algebraMap]

private theorem polynomial_rings_prop_lem_228 [IsAlgClosed E] [CharZero E] {S : Set E}
    (hS : S.Finite) (h_step_hyp_23066 : ∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) {x : E} (hx : x ∈ S) :
    IsAlgebraic K x := by
  by_contra hxt
  have hind : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).2 hxt
  obtain ⟨B, hxB, hB⟩ := exists_isTranscendenceBasis_superset hind
  have hmem (n : ℕ) : x + n ∈ S := by
    obtain ⟨f, hf⟩ := polynomial_rings_mem_lem_72 hB n
    simpa [hf x (hxB rfl)] using h_step_hyp_23066 f x hx
  exact Set.infinite_of_injective_forall_mem (fun m n h ↦ by simpa using h) hmem hS

end Stable

section SchemesCurvesNs798

variable {R : Type} [CommRing R] {V : WeierstrassCurve R}

private noncomputable def matrixLinearDef_1008 : V.toAffine.Point → R
  | 0 => 0
  | .some x _ _ => x

private noncomputable def matrixLinearDef_378 : V.toAffine.Point → R
  | 0 => 0
  | .some _ y _ => y

end SchemesCurvesNs798

private theorem polynomial_rings_prop_of_abs_lem_36 {F : Type} [Field F] [Algebra F ℂ]
    (W : WeierstrassCurve F) {n : ℕ}
    (hT : {P : (W.baseChange ℂ).toAffine.Point | n • P = 0}.Finite) {x y : ℂ}
    (h : (W.baseChange ℂ).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h : (W.baseChange ℂ).toAffine.Point) = 0) :
    IsAlgebraic F x ∧ IsAlgebraic F y := by
  set T := {P : (W.baseChange ℂ).toAffine.Point | n • P = 0}
  have hS : (matrixLinearDef_1008 '' T ∪ matrixLinearDef_378 '' T).Finite := (hT.image _).union (hT.image _)
  have h_step_hyp_23066 : ∀ f : ℂ →ₐ[F] ℂ, ∀ z ∈ matrixLinearDef_1008 '' T ∪ matrixLinearDef_378 '' T,
      f z ∈ matrixLinearDef_1008 '' T ∪ matrixLinearDef_378 '' T := by
    intro f z hz
    have mvpoly_poly_coeff_eq_lem_106 (P : (W.baseChange ℂ).toAffine.Point) (hP : P ∈ T) :
        Point.map (W' := W) f P ∈ T := by
      change n • Point.map (W' := W) f P = 0
      rw [← map_nsmul, show n • P = 0 from hP, map_zero]
    rcases hz with ⟨P, h_step_hyp_50318, rfl⟩ | ⟨P, h_step_hyp_50318, rfl⟩
    · refine Or.inl ⟨_, mvpoly_poly_coeff_eq_lem_106 P h_step_hyp_50318, ?_⟩
      cases P with
      | zero => exact (map_zero f).symm
      | some => rfl
    · refine Or.inr ⟨_, mvpoly_poly_coeff_eq_lem_106 P h_step_hyp_50318, ?_⟩
      cases P with
      | zero => exact (map_zero f).symm
      | some => rfl
  have h_step_hyp_50318 : (Point.some x y h : (W.baseChange ℂ).toAffine.Point) ∈ T := hP
  exact ⟨polynomial_rings_prop_lem_228 hS h_step_hyp_23066 (Or.inl ⟨_, h_step_hyp_50318, rfl⟩),
    polynomial_rings_prop_lem_228 hS h_step_hyp_23066 (Or.inr ⟨_, h_step_hyp_50318, rfl⟩)⟩

theorem polynomial_rings_prop_lem_482 (hU : IsAbelianHeightsExistsPred252) (hF : IsAbelianHeightsExistsPred152) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {n : ℕ}
    (hn : 0 < n) {x y : ℂ} (h : (W.map σ).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h : (W.map σ).toAffine.Point) = 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  let _ : Algebra F ℂ := σ.toAlgebra
  obtain ⟨L, hL⟩ := hU (W.map σ) (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero σ).2 hΔ)
  have hT := abs_eq_zero_lem_276 hF hL hn
  obtain ⟨hx, hy⟩ := polynomial_rings_prop_of_abs_lem_36 (F := F) W hT h hP
  exact ⟨hx.restrictScalars ℚ, hy.restrictScalars ℚ⟩

end Corollaries
