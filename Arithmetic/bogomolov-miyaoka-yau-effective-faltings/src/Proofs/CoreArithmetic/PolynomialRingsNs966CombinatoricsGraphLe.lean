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

namespace CoreArithmeticNs1850

lemma combinatorics_graph_le_lem_2052 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 3 ^ G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_finrank_le_hyp_142⟩, core_arithmetic_le_of_exp_norm_lem⟩ := hL
  have ideal_mem_lem_130 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) (b + 2)) (h_finrank_le_hyp_142 b)
  have coreArithmeticDef_2274 : id ≤ G := fun b => le_trans (by simp) (ideal_mem_lem_130 b)
  have h3 : ∀ b, 3 ^ b ≤ G b := by
    intro b
    refine le_trans ?_ (h_finrank_le_hyp_142 b)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · norm_num
    · exact le_trans (Nat.pow_le_pow_left (by omega) b)
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hA : G (g + 1) ≤ G (G g) := hmono (by have := ideal_mem_lem_130 g; omega)
  have hB : G (G (G g)) ≤ G^[99] g := by
    have := Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (show 3 ≤ 99 by norm_num) g
    simpa [Function.iterate_succ_apply'] using this
  calc 3 ^ G (g + 1) ≤ 3 ^ G (G g) := Nat.pow_le_pow_right (by norm_num) hA
    _ ≤ G (G (G g)) := h3 _
    _ ≤ G^[99] g := hB
    _ ≤ G' g := core_arithmetic_le_of_exp_norm_lem g

lemma exp_le_lem_496 (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  have h := Real.exp_one_lt_d9
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) n

lemma core_arithmetic_le_lem_1504 (m : ℤ) : 1 ≤ sum_mem_of_ideal_lem_10 m :=
  Finset.one_le_prod₀ fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le

end CoreArithmeticNs1850

theorem CoreArithmeticNs1850 : IsWittSubspaceEqPred770 := by
  intro G G' hL hP g d matrix_linear_eq_lem_5466 f N q hd hD hN hq hw matrix_linear_mem_lem_1776 matrix_linear_eq_lem_13028 matrix_linear_ne_zero_lem_38 hz2
  have log_height_le_lem_26 := hP (g + 1) d (by omega)
  set ε' : ℝ := 1 / (((g + 1 : ℕ) : ℝ) + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  have h_le_hyp_10118 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from
        RingHom.ext_int _ _, ← Polynomial.map_map]
    exact SplittingField.splits _
  have hb := MatrixLinearNs110.WittSubspaceNs860.bound CoreArithmeticNs1772 artin_galois_eq_lem_5076 ε'
    (G (g + 1) : ℝ) hε0 f N q (fun mvpolyPolyProdDef_12 α => log_height_le_lem_26 ℚ E (by simp) mvpolyPolyProdDef_12 α) hD hN hq (hw E) hs
    matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_eq_lem_13028 hz2
  refine hb.trans ?_
  have h_integral_hyp_2 := CoreArithmeticNs1850.core_arithmetic_le_lem_1504 (f.leadingCoeff * f.discr)
  have matrix_linear_eq_lem_5150 : Real.exp (G (g + 1) : ℝ) ≤ (G' g : ℝ) := by
    refine (CoreArithmeticNs1850.exp_le_lem_496 _).trans ?_
    exact_mod_cast CoreArithmeticNs1850.combinatorics_graph_le_lem_2052 hL g
  have deriv_coeff_nat_deg_le_lem_6 : sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ (1 + ε') ≤
      sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ (1 + 1 / ((g : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le h_integral_hyp_2 (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  exact mul_le_mul matrix_linear_eq_lem_5150 deriv_coeff_nat_deg_le_lem_6 (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)

end Arithmetic2.MilnorWood.PolynomialRingsNs966
