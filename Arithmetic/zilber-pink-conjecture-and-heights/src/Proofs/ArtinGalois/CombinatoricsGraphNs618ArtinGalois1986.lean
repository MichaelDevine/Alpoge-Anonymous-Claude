module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct598

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_1986 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    {Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834} {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → towerBound → convexMeasureDef_696 w.D ω} (hG : ArtinGaloisStruct598 K AlgebraicNumbers a Λ X pos ω W) :
    ∃ (k : convexMeasureDef_312) (IsFinrankSubmoduleExistsPred4 IsExpNormExistsPred16 : WittSubspaceNs122), (∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ) ∧ (∀ α, convex_measure_eq_lem_1760 k (W α) = W α) ∧
      IsFinrankSubmoduleExistsPred4.Is (fun o α => X (pos α) o) ∧ IsExpNormExistsPred16.Is (fun o α => W α o) ∧ IsExpNormExistsPred16.IsConvexMeasureLePred66 (fun o γ => X γ o) ∧
      IsFinrankSubmoduleExistsPred4.IsConvexMeasureLePred66 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) := by
  classical
  obtain ⟨h_step_hyp_17554, h_eq_hyp_4052, h_le_hyp_4652⟩ := convex_measure_iff_lem_102.mp hG.val_fld_4476
  let e : (κ → convexMeasureDef_696 w.D ω) → (∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) ≃ (∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) := fun z =>
    Equiv.piCongrRight fun γ =>
      if h : ∃ α, pos α = γ then Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (AlgebraicNumbers γ) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (z h.choose)))
      else Equiv.refl _
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := combinatorics_graph_eq_lem_4516 hG.val_fld_2108 h_le_hyp_4652 e
  have h_step_hyp_880 : ∀ γ, convex_measure_eq_lem_1760 k (X γ) = IsArtinGaloisPropPred70 w X pos W γ := by
    intro γ
    funext o
    have h1 : convex_measure_eq_lem_1760 k (X γ) o = e (fun α => W α o) (fun γ => X γ o) γ := congrFun (congrFun schemes_curves_mem_lem_272 o) γ
    rw [h1]
    by_cases h : ∃ α, pos α = γ
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_pos h]
      unfold IsArtinGaloisPropPred70
      rw [dif_pos h]
      rfl
    · simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]
      rw [dif_neg h]
      unfold IsArtinGaloisPropPred70
      rw [dif_neg h]
      rfl
  have h_eq_hyp_678 : ∀ α, convex_measure_eq_lem_1760 k (W α) = W α := fun α => funext fun o => congrFun (congrFun core_arithmetic_eq_lem_1694 o) α
  let sp : ((∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ)) × (κ → convexMeasureDef_696 w.D ω)) ≃
      ((∀ α, convexMeasureDef_696 w.D (AlgebraicNumbers (pos α))) × ((∀ γ : {γ // γ ∉ Set.range pos}, convexMeasureDef_696 w.D (AlgebraicNumbers γ.1)) ×
        (κ → convexMeasureDef_696 w.D ω))) :=
    ((Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range pos) (fun γ => convexMeasureDef_696 w.D (AlgebraicNumbers γ))).prodCongr
      (Equiv.refl _)).trans ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.piCongrLeft' (fun γ : Set.range pos => convexMeasureDef_696 w.D (AlgebraicNumbers γ.1))
          (Equiv.ofInjective pos hG.inj).symm).prodCongr (Equiv.refl _)))
  have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => X (pos α) o)
      (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hG.val_fld_4476 sp
  obtain ⟨h_le_hyp_10246, -, h_mem_hyp_3946⟩ := convex_measure_iff_lem_102.mp hu
  obtain ⟨IsFinrankSubmoduleExistsPred4, hBX, h_step_hyp_39344⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_le_hyp_10246 h_mem_hyp_3946
  obtain ⟨IsExpNormExistsPred16, h_mem_hyp_3230, h_step_hyp_4598⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_eq_hyp_4052 h_le_hyp_4652.symm
  exact ⟨k, IsFinrankSubmoduleExistsPred4, IsExpNormExistsPred16, h_step_hyp_880, h_eq_hyp_678, hBX, h_mem_hyp_3230, h_step_hyp_4598, h_step_hyp_39344⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs760
