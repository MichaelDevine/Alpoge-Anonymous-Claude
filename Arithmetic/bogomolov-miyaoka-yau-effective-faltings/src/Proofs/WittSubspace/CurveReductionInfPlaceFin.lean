module
public import Proofs.WittSubspace.CurveReductionWittSubspaceNs752
public import Proofs.ArtinGalois.CurveReductionArtinGalois2856
public import Proofs.ArtinGalois.CurveReductionArtinGalois2856Part2
public import Proofs.CoreArithmetic.CurveReductionCoeffMem72
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsNs822

@[expose] public section

noncomputable section

open NumberField Module
open Arithmetic2.WittSubspaceNs70 (discrLogAbsDef_6)

namespace Arithmetic2.CurveReduction

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {J : Ω → ℝ} {d : ℕ} {s : ArtinGaloisNs502}
  {ψ φ : Type} [Finite ψ] [Finite φ]

theorem CoreArithmeticNs970.inf_place_fin_place_exists_of_finrank_lem (h_step_hyp_56518 : IsMvpolyPolyInfPlaceExistsPred2) (hd : ∀ o, finrank ℚ (F o) = d) (matrix_eq_zero_lem_168 : ∀ o, 1 ≤ J o)
    (c : CoreArithmeticNs3926 s φ) (t : CoreArithmeticNs970 s φ (PolynomialRingsNs822 F J))
    (ht : ∀ o, (t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o)).ArtinGaloisNs2492 c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), discrLogAbsDef_6 (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o)).core_arithmetic_le_lem_12 c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o)).core_arithmetic_le_lem_12 c (a v), v z ≤ Real.exp (ρ * J o)) →
      infPlaceFinPlaceDef_2 ((t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o)).sumDef_10 c) a b < δ * J o := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, hlift⟩ := t.core_arithmetic_eq_lem_16360
  obtain ⟨t', h_step_hyp_8640⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := CoreArithmeticStruct208 IsConvexMeasureExistsPred82
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (PolynomialRingsNs822.value_2 o).comp (Subring.closure Z).subtype
  have h_eq_hyp_322 : ∀ o, t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o) = t'.schemesCurvesDef_528 (T o) := fun o => by
    rw [← h_step_hyp_8640, CoreArithmeticNs970.core_arithmetic_eq_lem_2474]
  have h_eq_hyp_6184 : t'.ArtinGaloisNs2492 c :=
    CoreArithmeticNs970.ArtinGaloisNs2492.core_arithmetic_prop_lem_704 (PolynomialRingsNs822.coeff_mem_lem_72.nat_deg_le_lem_158 _) fun o => by
      rw [← h_eq_hyp_322]
      exact ht o
  obtain ⟨ρ, hρ, h_le_hyp_10960⟩ := witt_subspace_exists_of_finrank_lem_4 h_step_hyp_56518 (t'.core_arithmetic_eq_lem_22520 c) h_eq_hyp_6184.core_arithmetic_eq_lem_24712
    h_eq_hyp_6184.artin_galois_prop_lem_2856 hd T (fun a => PolynomialRingsNs822.mvpoly_poly_weighted_homog_iff_lem.1 a.1.2) matrix_eq_zero_lem_168 hδ
  refine ⟨ρ, hρ, fun o a b h_le_hyp_15032 hb ha => ?_⟩
  rw [h_eq_hyp_322] at hb ha ⊢
  have hm : (t'.schemesCurvesDef_528 (T o)).sumDef_10 c = fun f => T o (t'.sumDef_10 c f) := funext (t'.core_arithmetic_exists_lem_1304 c (T o))
  rw [hm]
  refine h_le_hyp_10960 o a b h_le_hyp_15032 (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [CoreArithmeticNs970.core_arithmetic_eq_lem_1530]
    exact ⟨z, hz, rfl⟩
  · rw [CoreArithmeticNs970.core_arithmetic_eq_lem_1530]
    exact ⟨z, hz, rfl⟩

theorem CoreArithmeticNs2456.inf_place_fin_place_exists_of_finrank_lem (h_step_hyp_56518 : IsMvpolyPolyInfPlaceExistsPred2) (hT : CoreArithmeticStruct80) (hd : ∀ o, finrank ℚ (F o) = d)
    (matrix_eq_zero_lem_168 : ∀ o, 1 ≤ J o) (c : CoreArithmeticNs2900 s ψ φ) (t : CoreArithmeticNs2456 s ψ φ (PolynomialRingsNs822 F J))
    (ht : ∀ o, (t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o)).ArtinGaloisNs2492 c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → ψ ⊕ φ) (b : FinitePlace (F o) → ψ ⊕ φ),
      discrLogAbsDef_6 (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o)).core_arithmetic_le_lem_12 c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o)).core_arithmetic_le_lem_12 c (a v), v z ≤ Real.exp (ρ * J o)) →
      infPlaceFinPlaceDef_2 ((t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o)).sumDef_10 c) a b < δ * J o := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, hlift⟩ := t.core_arithmetic_eq_lem_16360
  obtain ⟨t', h_step_hyp_8640⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := CoreArithmeticStruct208 IsConvexMeasureExistsPred82
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (PolynomialRingsNs822.value_2 o).comp (Subring.closure Z).subtype
  have h_eq_hyp_322 : ∀ o, t.schemesCurvesDef_528 (PolynomialRingsNs822.value_2 o) = t'.schemesCurvesDef_528 (T o) := fun o => by
    rw [← h_step_hyp_8640, CoreArithmeticNs2456.core_arithmetic_eq_lem_2474]
  have h_eq_hyp_6184 : t'.ArtinGaloisNs2492 c :=
    CoreArithmeticNs2456.ArtinGaloisNs2492.core_arithmetic_prop_lem_704 (PolynomialRingsNs822.coeff_mem_lem_72.nat_deg_le_lem_158 _) fun o => by
      rw [← h_eq_hyp_322]
      exact ht o
  obtain ⟨ρ, hρ, h_le_hyp_10960⟩ := witt_subspace_exists_of_finrank_lem_4 h_step_hyp_56518 (t'.core_arithmetic_eq_lem_22520 c) h_eq_hyp_6184.core_arithmetic_eq_lem_24712
    (h_eq_hyp_6184.artin_galois_prop_lem_2856 hT) hd T (fun a => PolynomialRingsNs822.mvpoly_poly_weighted_homog_iff_lem.1 a.1.2) matrix_eq_zero_lem_168 hδ
  refine ⟨ρ, hρ, fun o a b h_le_hyp_15032 hb ha => ?_⟩
  rw [h_eq_hyp_322] at hb ha ⊢
  have hm : (t'.schemesCurvesDef_528 (T o)).sumDef_10 c = fun f => T o (t'.sumDef_10 c f) := funext (t'.core_arithmetic_exists_lem_1304 c (T o))
  rw [hm]
  refine h_le_hyp_10960 o a b h_le_hyp_15032 (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [CoreArithmeticNs2456.core_arithmetic_eq_lem_1530]
    exact ⟨z, hz, rfl⟩
  · rw [CoreArithmeticNs2456.core_arithmetic_eq_lem_1530]
    exact ⟨z, hz, rfl⟩

end Arithmetic2.CurveReduction
