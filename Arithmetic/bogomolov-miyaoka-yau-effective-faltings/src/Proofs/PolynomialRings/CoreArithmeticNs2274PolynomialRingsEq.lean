import Proofs.MatrixLinear.CoreArithmeticNs2274IdealSubmoduleAbs
noncomputable section
namespace Arithmetic2.EffectiveForm.CoreArithmeticNs2274
open MvPolynomial CoreArithmeticNs3662

abbrev Z {K : Type} [Field K] [Algebra ℂ K] (u v : K) : Prop := ∃ P : Place ℂ K, P.suppSumProdDef 1 u ∧ P.suppSumProdDef 1 v

theorem polynomial_rings_eq_lem_7166 {Γ : ComplexAnalyticNs64} {W V : Γ.P → Type} {a : ∀ π, Γ.X π → W π → ℂ} (h : PolynomialRingsNs1110 Γ W a)
    (f : ∀ π, V π → W π) : PolynomialRingsNs1110 Γ V fun π x v => a π x (f π v) :=
  PolynomialRingsNs1110.intro fun _ ρ j => h.core_arithmetic_exists_lem_24 ρ fun π => f _ (j π)

theorem polynomial_rings_eq_lem_3912 (dl : ArtinGaloisStruct68) (IsMatrixLinearExistsPred212 : ArtinGaloisStruct208) (rel : ArtinGaloisNs24) (kl : MatrixLinearStruct66) {Γ : ComplexAnalyticNs64}
    {C : ∀ π, Γ.X π → ArtinGaloisNs1732} {u v : ∀ π x, (C π x).K} (hc : ConvexMeasureNs1422 Γ C) (hu : ArtinGaloisNs1644 Γ C u)
    (core_arithmetic_eq_lem_15176 : ArtinGaloisNs1644 Γ C v) : PolynomialRingsNs30 Γ fun π x => Z (u π x) (v π x) := by
  obtain ⟨norm_sum_le_lem_4, h_step_hyp_21374, h_submodule_mem_hyp_8⟩ := hu.1
  obtain ⟨ev, h_step_hyp_45348, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := core_arithmetic_eq_lem_15176.1
  have coreArithmeticDef_2268 : ArtinGaloisNs2378 fun π => norm_sum_le_lem_4 π + ev π + 1 := (h_step_hyp_21374.add h_step_hyp_45348).add (.const 1)
  refine PolynomialRingsNs30.congr (R := fun π x => ∀ y : ℕ × ℕ → ℂ,
      aeval ![u π x, v π x] (matrix_linear_eq_of_mvpoly_poly_lem_274 (norm_sum_le_lem_4 π + ev π + 1) y) = 0 → y (0, 0) = 0) ?_ fun π x =>
    (rel (C π x).K (u π x) (v π x) _ (by have := h_submodule_mem_hyp_8 π x; omega) (by have := matrix_linear_eq_of_mvpoly_poly_lem_12 π x; omega)).1
  refine dl.prop_fld_1022 fun Γ' ρ a ha => dl.imp ?_ ?_
  · exact kl.eq (hc.pull ρ) (kl.matrix_linear_eq_of_mvpoly_poly_lem_274 (hc.pull ρ) (coreArithmeticDef_2268.comp ρ.core_arithmetic_prop_of_prime_lem_8) (hu.pull ρ) (core_arithmetic_eq_lem_15176.pull ρ) ha)
      (kl.zero (hc.pull ρ))
  · exact IsMatrixLinearExistsPred212.eq (ha.core_arithmetic_exists_lem_24 (Hom.core_arithmetic_eq_lem_114 Γ') fun _ => ((0, 0) : ℕ × ℕ)) IsMatrixLinearExistsPred212.zero

end Arithmetic2.EffectiveForm.CoreArithmeticNs2274
