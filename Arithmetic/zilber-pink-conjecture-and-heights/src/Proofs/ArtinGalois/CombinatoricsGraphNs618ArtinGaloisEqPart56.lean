module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearExpansion
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2740

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}

theorem artin_galois_eq_lem_6712 (S : ArtinGaloisNs1760 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p) (v : C) :
    S.E.CoreArithmeticNs2796 S.E.Y ⊞₂ S.E.CoreArithmeticNs2796 (fun o => (S.E.zmodDef_102 v o, S.E.MatrixLinearNs2022.T₀ o)) = w.primeDef_126 p (S.B.top w.W) := by
  classical
  have hB := S.hB
  rw [← S.X_eq, ← S.val_fld_5640, ← S.witt_subspace_eq_lem_2884] at hB
  obtain ⟨hX, h_step_hyp_29582, h_step_hyp_52726⟩ := convex_measure_iff_lem_102.1 S.E.MatrixLinearNs2022.deriv_norm_eventually_lem
  obtain ⟨val_fld_2864, -, h_step_hyp_59058⟩ := convex_measure_iff_lem_102.1 h_step_hyp_29582
  have hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 S.E.MatrixLinearNs2022.X S.E.MatrixLinearNs2022.T₀) := convex_measure_iff_lem_102.2 ⟨hX, val_fld_2864, h_step_hyp_52726.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 _ _)⟩
  have h_step_hyp_44874 : Indep (mvpoly_poly_eq_lem_28 S.E.MatrixLinearNs2022.X S.E.MatrixLinearNs2022.T₀) S.E.MatrixLinearNs2022.T₁ := (Indep.convex_measure_eq_lem_18 h_step_hyp_52726 h_step_hyp_59058).1
  have h_step_hyp_43178 : Indep (mvpoly_poly_eq_lem_28 S.E.MatrixLinearNs2022.X S.E.MatrixLinearNs2022.T₀) S.E.Y :=
    h_step_hyp_44874.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (S.E.MatrixLinearNs2022.prop_fld_922 ())
  obtain ⟨-, h_coeff_eq_hyp_48⟩ := Indep.wittSubspaceDef_454 hE h_step_hyp_43178 fun y =>
    Equiv.prodCongr (Equiv.addRight (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (S.E.ul v * core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) y))) (Equiv.refl h_step_hyp_47426)
  have hind : Indep S.E.Y (mvpoly_poly_eq_lem_28 (S.E.zmodDef_102 v) S.E.MatrixLinearNs2022.T₀) := h_coeff_eq_hyp_48.symm
  have h_step_hyp_18170 := (convex_measure_eq_zero_lem_1022 (W := w.A.res p.1.P) hind).1
  have hc : IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) (mvpoly_poly_eq_lem_28 S.E.Y (mvpoly_poly_eq_lem_28 (S.E.zmodDef_102 v) S.E.MatrixLinearNs2022.T₀)) =
      IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) fun o => (S.E.MatrixLinearNs2022.X o, S.E.MatrixLinearNs2022.T₀ o, S.E.Y o) := by
    apply convex_measure_eq_lem_5488
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      simp only [mvpoly_poly_eq_lem_28, ArtinGaloisNs750.zmodDef_102, CombinatoricsGraphNs232.zmodDef_188, CombinatoricsGraphNs232.artinGaloisDef_1058, h1, h2, h3]
    · intro o o' h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      obtain ⟨hY, h_step_hyp_14060, hT⟩ := h
      simp only [ArtinGaloisNs750.zmodDef_102, CombinatoricsGraphNs232.zmodDef_188, CombinatoricsGraphNs232.artinGaloisDef_1058, coreArithmeticDef_818, hY] at h_step_hyp_14060
      simp only [add_left_inj] at h_step_hyp_14060
      simp only [h_step_hyp_14060, hT, hY]
  have hr : w.primeDef_126 p (S.B.top w.W) = IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P) fun o => (S.E.MatrixLinearNs2022.X o, S.E.MatrixLinearNs2022.T₀ o, S.E.Y o) := by
    rw [hB.top]
    exact convex_measure_eq_lem_3152 w.toConvexMeasureReductionNs p hB.core_arithmetic_eq_lem_236
  rw [hr, ← hc, h_step_hyp_18170]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2740
