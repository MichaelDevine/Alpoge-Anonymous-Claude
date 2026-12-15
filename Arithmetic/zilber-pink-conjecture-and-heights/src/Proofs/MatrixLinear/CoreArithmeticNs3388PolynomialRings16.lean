import Proofs.PolynomialRings.PolynomialRingsNs1434WittSubspaceNs26
import Proofs.ArtinGalois.PolynomialRingsNs1196LtPred8
import Proofs.CoreArithmetic.GPolynomialRingsNs2228
import Proofs.PolynomialRings.ConvexMeasureNs1604MvpolyPolyIdeal
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352
import Proofs.ArtinGalois.CoreArithmeticNs170SubmoduleLe214
import Proofs.ComplexAnalytic.MatrixLinearNs826AnalyticTendstoNorm

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs3388
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 Matrix

theorem polynomial_rings_prop_lem_16 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (abs_subset_lem : F.IsAbsMemPred16)
    (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (deriv_eq_of_has_deriv_lem : PureShimura.ConvexMeasureNs1604.IsCoreArithmeticMemPred62) (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (sum_eq_lem_1946 : MatrixLinearNs806.IsMatrixLinearLtPred46) (sl : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (du : F.IsLinIndepCardExistsPred)
    (primeDef_258 : AbelianHeightsNs16.IsMatrixLinearLtPred70) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) (pc : MatrixLinearNs806.TensorLiouvilleNs122) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) : MatrixLinearNs14.G.PolynomialRingsNs2228 :=
  ⟨hc, ce, cn, matrix_linear_le_lem_368, finrankDef_12, core_arithmetic_le_lem_6338, complex_analytic_eq_lem_634, abs_subset_lem, matrix_linear_eq_lem_12148, deriv_eq_of_has_deriv_lem, a2, wo, wz, sum_eq_lem_1946, sl, du, primeDef_258, mvpolyPolyIdealDef_138, pc, hk⟩
theorem matrix_linear_eq_lem_5884 (c : MatrixLinearNs826.IsComplexAnalyticEqPred288) (h : ∀ S, CoreArithmeticNs3762.IsPrimeExistsPred136 S) : PolynomialRingsNs1434.IsLinearRecurrenceNePred := fun D C => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : WittSubspaceNs1120, S.C D = C := ⟨⟨Function.update (fun D => (c D).some) D C⟩, by simp⟩
  obtain ⟨N, MatrixLinearNs996, a⟩ := h S D D
  exact ⟨N, MatrixLinearNs996, fun p hp nd V _ lt => (a p hp nd ⟨V, lt⟩).2.1⟩
theorem matrix_linear_le_lem_850 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (abs_subset_lem : F.IsAbsMemPred16) (matrix_linear_eq_lem_12148 : F.CoreArithmeticNs2540) (S : WittSubspaceNs1120) : PolynomialRingsNs1196.IsArtinGaloisExistsPred368 S := fun D c 𝔱 T o m b is => by
  have le : D.submoduleDef_14 c ≤ 𝔱 := sInf_le b.1.2
  have cm : D.CombinatoricsGraphNs366 c := ⟨b.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, a', hb, rfl⟩; exact (b.2.1 a).1 (le ha) a' (le hb))⟩
  obtain ⟨a, e, h, -⟩ := is.prodDef_104
  obtain ⟨s, h⟩ := h (o.sec c)
  have t : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 (D := D) (D' := D) 1 c = c := by rw [CoreArithmeticNs3762.mvpoly_poly_eq_lem_4, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
  rw [(o.sc c b.1.1).1, t] at h
  by_cases z : ∀ i, T.ev (o.sec c) (m.z i) = 0
  · exact ⟨_, (o.sc c b.1.1).1, fun i => z i ▸ zero_mem _⟩
  obtain ⟨i, n⟩ := not_forall.1 z
  refine ⟨(Units.mk0 _ n)⁻¹ • o.sec c, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc c b.1.1).1, fun l => ?_⟩
  have := m.matrix_linear_mem_lem_1776 l (Units.mk0 _ n)⁻¹ (o.sec c)
  simp only [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] at this
  rw [this, inv_mul_eq_div, h l, h i, mul_div_mul_left _ _ (left_ne_zero_of_mul (h i ▸ n)), ← Finset.prod_div_distrib]
  exact prod_mem fun j _ => PureShimura.MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 artinGaloisDef_260 abs_subset_lem matrix_linear_eq_lem_12148 _ three_pos dvd_rfl cm _ _

end PureShimura.MatrixLinearNs832.CoreArithmeticNs3388
