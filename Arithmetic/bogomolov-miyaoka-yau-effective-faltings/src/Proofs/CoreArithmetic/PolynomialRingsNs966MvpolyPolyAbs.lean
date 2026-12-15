import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

namespace CoreArithmeticNs874

theorem mvpoly_poly_abs_le_lem_28 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : G b ≤ G^[99] b := by
  have coreArithmeticDef_2274 : id ≤ G := fun x => by
    have h1 : x ≤ (x + 2) ^ (x + 2) :=
      le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by omega) _)
    exact le_trans h1 (hG.2 x)
  rw [Function.iterate_succ_apply']
  exact hG.1 (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 98 b)

theorem discr_le_lem_12 (f : ℤ[X]) (hdisc : f.discr ≠ 0) : sum_mem_of_ideal_lem_10 f.discr ≤ discrNatDegAbsDef f := by
  have h_discr_le_hyp_2 : 1 ≤ sum_mem_of_ideal_lem_10 f.discr := MatrixLinearNs110.abs_ne_zero_lem_166 f.discr
  have h_discr_abs_le_hyp_2 : sum_mem_of_ideal_lem_10 f.discr ≤ |(f.discr : ℝ)| := MatrixLinearNs110.abs_prod_le_lem_6 f.discr hdisc
  have h_discr_abs_le_hyp_4 : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have matrix_linear_eq_lem_5150 : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  unfold discrNatDegAbsDef
  apply le_min h_discr_abs_le_hyp_2
  have := Real.one_le_rpow h_discr_abs_le_hyp_4 matrix_linear_eq_lem_5150
  nlinarith

end CoreArithmeticNs874

theorem CoreArithmeticNs874 : IsWittSubspaceEqPred1480 := by
  intro G G' hL hD g d matrix_linear_eq_lem_5466 f hm IsPolyCoeffNatDegLePred6 hdisc α hα β hβ
  have h1 := (hD g d matrix_linear_eq_lem_5466 f IsPolyCoeffNatDegLePred6 hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  set ε : ℝ := 1 / ((g : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have core_arithmetic_eq_lem_22782 := CoreArithmeticNs874.discr_le_lem_12 f hdisc
  have h_discr_le_hyp_2 : 1 ≤ sum_mem_of_ideal_lem_10 f.discr := MatrixLinearNs110.abs_ne_zero_lem_166 f.discr
  have hdb : 0 < discrNatDegAbsDef f := lt_of_lt_of_le (by linarith) core_arithmetic_eq_lem_22782
  have h_step_hyp_40434 : ((G g : ℕ) : ℝ) ≤ ((G' g : ℕ) : ℝ) := by
    exact_mod_cast le_trans (CoreArithmeticNs874.mvpoly_poly_abs_le_lem_28 hL.1 g) (hL.2 g)
  calc ‖α - β‖ ≤ (G g : ℝ) * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 f.discr ^ ε := h1
    _ ≤ (G' g : ℝ) * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_40434 hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ (G' g : ℝ) * discrNatDegAbsDef f * discrNatDegAbsDef f ^ ε := by
        gcongr
    _ = (G' g : ℝ) * discrNatDegAbsDef f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end Arithmetic2.MilnorWood.PolynomialRingsNs966
