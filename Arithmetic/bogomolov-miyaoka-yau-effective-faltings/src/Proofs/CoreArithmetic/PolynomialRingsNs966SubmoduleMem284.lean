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

namespace CoreArithmeticNs3680

lemma submodule_mem_lem_284 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : G g * g ≤ G' g ∧ 1 ≤ G' g := by
  obtain ⟨⟨-, h_finrank_le_hyp_142⟩, core_arithmetic_le_of_exp_norm_lem⟩ := hL
  have deriv_coeff_nat_deg_le_lem_6 : ∀ x : ℕ, x + 2 ≤ (x + 2) ^ (x + 2) := fun x => by
    simpa using Nat.pow_le_pow_right (show 0 < x + 2 by omega) (show 1 ≤ x + 2 by omega)
  have coreArithmeticDef_2274 : ∀ x, x ≤ G x := fun x => le_trans (by omega) (le_trans (deriv_coeff_nat_deg_le_lem_6 x) (h_finrank_le_hyp_142 x))
  have h2 : G^[2] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun x => coreArithmeticDef_2274 x) (by norm_num : 2 ≤ 99) g
  have h_step_hyp_40434 : G^[2] g = G (G g) := rfl
  have hsq : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hg := coreArithmeticDef_2274 g
  have hB := h_finrank_le_hyp_142 (G g)
  have hmul : G g * g ≤ G g * G g := Nat.mul_le_mul_left _ hg
  have key : G g * g ≤ G (G g) := by nlinarith
  have one : 1 ≤ G (G g) := le_trans (Nat.one_le_two_pow.trans (by
    calc 2 ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left (by omega) _)) hB
  exact ⟨le_trans key (h_step_hyp_40434 ▸ h2.trans (core_arithmetic_le_of_exp_norm_lem g)), le_trans one (h_step_hyp_40434 ▸ h2.trans (core_arithmetic_le_of_exp_norm_lem g))⟩

lemma mono (hS : IsTendstoCoeffNormIffPred) {f : ℤ[X]} {α β : ℂ} {ε B B' : ℝ} (h_nat_deg_eq_hyp_30 : B ≤ B')
    (h : ‖α - β‖ ≤ B * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * sum_mem_of_ideal_lem_10 f.leadingCoeff *
        min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * √|(f.discr : ℝ)|) *
          sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε) :
    ‖α - β‖ ≤ B' * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B' * sum_mem_of_ideal_lem_10 f.leadingCoeff *
        min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * √|(f.discr : ℝ)|) *
          sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε := by
  have hR : 0 ≤ sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_nonneg (le_trans zero_le_one (hS.1 _).1) _
  have h_le_hyp_3174 : 0 ≤ sum_mem_of_ideal_lem_10 f.leadingCoeff := le_trans zero_le_one (hS.1 _).1
  have h_finrank_le_hyp_54 : 0 ≤ sum_mem_of_ideal_lem_10 f.discr := le_trans zero_le_one (hS.1 _).1
  have hdb : 0 ≤ discrNatDegAbsDef f :=
    le_min (abs_nonneg _) (mul_nonneg h_finrank_le_hyp_54 (Real.rpow_nonneg (abs_nonneg _) _))
  have hm : 0 ≤ min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * √|(f.discr : ℝ)|) :=
    le_min (abs_nonneg _) (mul_nonneg h_finrank_le_hyp_54 (Real.sqrt_nonneg _))
  constructor
  · calc ‖α - β‖ ≤ B * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε := h.1
      _ ≤ B' * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε := by gcongr
  · calc _ ≤ _ := h.2
      _ ≤ _ := by gcongr

lemma matrix_linear_mem_of_mvpoly_poly_lem_134 (hS : IsTendstoCoeffNormIffPred) (hL : DiscrPrimeStruct4) {d : ℕ} (hd : 3 ≤ d)
    {ε MatrixLinearNs2072 : ℝ} (hε : 0 < ε) (h_le_hyp_12690 : 0 ≤ MatrixLinearNs2072) (hBc : IsFinPlaceDiscrNatDegNeZeroPred d ε MatrixLinearNs2072) {f : ℤ[X]}
    (hfd : f.natDegree = d) (hD : f.discr ≠ 0) {α β : ℂ} (hα : α ∈ f.rootSet ℂ)
    (hβ : β ∈ f.rootSet ℂ) :
    ‖α - β‖ ≤ MatrixLinearNs2072 * d * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε ∧
      |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ MatrixLinearNs2072 * d * sum_mem_of_ideal_lem_10 f.leadingCoeff *
        min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * √|(f.discr : ℝ)|) *
          sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε := by
  have hf : f ≠ 0 := by rintro rfl; simp at hfd; omega
  have h_ne_zero_hyp_1368 : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hN : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
  have hP1 : (0 : ℝ) < (MatrixLinearNs110.CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff : ℝ) := by
    exact_mod_cast MatrixLinearNs110.CombinatoricsGraphNs546.polynomial_rings_lt_lem_98 _ _
  have h_eq_hyp_1636 : (0 : ℝ) < (MatrixLinearNs110.CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.leadingCoeff f.discr : ℝ) := by
    exact_mod_cast MatrixLinearNs110.CombinatoricsGraphNs546.polynomial_rings_lt_lem_98 _ _
  have h_abs_lt_hyp : 0 < |(f.leadingCoeff : ℝ)| := abs_pos.mpr (by exact_mod_cast h_ne_zero_hyp_1368)
  have r1 := hBc f (d * (d - 1))
    ((f.discr : ℚ) / (MatrixLinearNs110.CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff : ℚ) ^ (d * (d - 1)))
    hfd hD hN
    (div_ne_zero (by exact_mod_cast hD)
      (pow_ne_zero _ (by exact_mod_cast (MatrixLinearNs110.CombinatoricsGraphNs546.polynomial_rings_lt_lem_98 _ _).ne')))
    (fun K _ _ γ w hγ =>
      MatrixLinearNs110.CombinatoricsGraphNs546.discr_le_lem_4 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have r2 := hBc f 2 ((f.discr : ℚ) / (f.leadingCoeff : ℚ) ^ 2) hfd hD two_pos
    (div_ne_zero (by exact_mod_cast hD) (pow_ne_zero _ (by exact_mod_cast h_ne_zero_hyp_1368)))
    (fun K _ _ γ w hγ =>
      MatrixLinearNs110.CombinatoricsGraphNs546.discr_le_lem_2 w.1 (fun x y => w.add_le x y) hL f hd hf γ hγ) α hα β hβ
  have matrix_linear_le_lem_238 := hBc f 1 ((d : ℚ) * f.discr /
      ((f.leadingCoeff : ℚ) * (MatrixLinearNs110.CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.leadingCoeff f.discr : ℚ))) hfd hD
    one_pos
    (div_ne_zero (mul_ne_zero (by exact_mod_cast (show d ≠ 0 by omega)) (by exact_mod_cast hD))
      (mul_ne_zero (by exact_mod_cast h_ne_zero_hyp_1368)
        (by exact_mod_cast (MatrixLinearNs110.CombinatoricsGraphNs546.polynomial_rings_lt_lem_98 _ _).ne')))
    (fun K _ _ γ w hγ =>
      MatrixLinearNs110.CombinatoricsGraphNs546.discr_le_lem_10 w.1 (fun x y => w.add_le x y) hL f hd hf hD γ hγ)
    α hα β hβ
  have hS1 := hS.1
  have hR1 : 1 ≤ sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) := (hS1 _).1
  have h_step_hyp_58844 : sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ (1 + ε) =
      sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε :=
    Real.rpow_one_add' (by linarith) (by linarith)
  have h_le_hyp_6302 : 0 ≤ sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε := Real.rpow_nonneg (by linarith) _
  have hRA := MatrixLinearNs110.CombinatoricsGraphNs546.abs_eq_lem_838 h_ne_zero_hyp_1368 hD
  have h_step_hyp_34740 : sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) =
      sum_mem_of_ideal_lem_10 f.discr * MatrixLinearNs110.CombinatoricsGraphNs546.poly_tot_deg_mem_of_mvpoly_lem f.discr f.leadingCoeff := by
    rw [mul_comm]
    exact MatrixLinearNs110.CombinatoricsGraphNs546.abs_eq_lem_838 hD h_ne_zero_hyp_1368
  have h_step_hyp_35234 : sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ≤ sum_mem_of_ideal_lem_10 f.leadingCoeff * sum_mem_of_ideal_lem_10 f.discr :=
    (hS1 _).2.2 _
  have h_discr_le_hyp : 1 ≤ sum_mem_of_ideal_lem_10 f.discr := (hS1 _).1
  have h_abs_le_hyp_120 : sum_mem_of_ideal_lem_10 f.leadingCoeff ≤ |(f.leadingCoeff : ℝ)| := (hS1 _).2.1 h_ne_zero_hyp_1368
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  rw [h_step_hyp_58844] at r1 r2 matrix_linear_le_lem_238
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast,
    abs_div, abs_pow, abs_mul, Nat.abs_cast] at r1 r2 matrix_linear_le_lem_238
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast hP1.le hN.ne'] at r1
  rw [Real.div_rpow (abs_nonneg _) (by positivity),
    Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero] at r2
  rw [Nat.cast_one, inv_one, Real.rpow_one] at matrix_linear_le_lem_238
  have matrix_linear_eq_lem_5150 : ((d * (d - 1) : ℕ) : ℝ)⁻¹ = 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, one_div]
  rw [matrix_linear_eq_lem_5150] at r1
  have hsq : √|(f.discr : ℝ)| = |(f.discr : ℝ)| ^ (((2 : ℕ) : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [← hsq] at r2
  have mvpoly_poly_eq_lem_1986 := MatrixLinearNs110.CombinatoricsGraphNs546.combinatorics_graph_le_lem_2588 h_le_hyp_12690 h_le_hyp_6302 (by linarith) (by positivity) hP1 core_arithmetic_eq_lem_3242 h_step_hyp_34740 r1
  have polynomial_rings_eq_lem_4406 := MatrixLinearNs110.CombinatoricsGraphNs546.combinatorics_graph_le_lem_112 h_le_hyp_12690 h_le_hyp_6302 (Real.sqrt_nonneg _) h_abs_lt_hyp core_arithmetic_eq_lem_3242 h_step_hyp_35234
    (by linarith) r2
  obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := MatrixLinearNs110.CombinatoricsGraphNs546.combinatorics_graph_le_lem_1534 h_le_hyp_12690 h_le_hyp_6302 (abs_nonneg _) h_abs_lt_hyp h_eq_hyp_1636
    (by linarith) h_abs_le_hyp_120 hRA matrix_linear_le_lem_238
  unfold discrNatDegAbsDef
  rw [hfd]
  exact ⟨MatrixLinearNs110.CombinatoricsGraphNs546.combinatorics_graph_le_lem_866 polynomial_rings_exists_lem_690 mvpoly_poly_eq_lem_1986, MatrixLinearNs110.CombinatoricsGraphNs546.combinatorics_graph_le_lem_866 polynomial_rings_eq_lem_3516 polynomial_rings_eq_lem_4406⟩

end CoreArithmeticNs3680

theorem CoreArithmeticNs3680 : IsWittSubspaceEqPred146 := by
  intro G G' h_step_hyp_58680 hW g d matrix_linear_eq_lem_5466
  show IsDiscrNatDegNormNeZeroPred4 d (1 / ((g : ℝ) + 1)) (G' g)
  have h_eq_hyp_7458 := CoreArithmeticNs1772
  have hS := core_arithmetic_eq_lem_19224 h_eq_hyp_7458
  have coreArithmeticDef_2040 := discr_eq_lem_30 h_eq_hyp_7458
  obtain ⟨h_step_hyp_18880, val_fld_2938⟩ := CoreArithmeticNs3680.submodule_mem_lem_284 h_step_hyp_58680 g
  have hε : (0 : ℝ) < 1 / ((g : ℝ) + 1) := by positivity
  have hBc : IsFinPlaceDiscrNatDegNeZeroPred d (1 / ((g : ℝ) + 1)) (G g) := hW g d matrix_linear_eq_lem_5466
  intro f hfd hD α hα β hβ
  rcases lt_or_ge d 3 with hd | hd
  · by_cases has_deriv_eq_lem_62 : d = 2
    · subst has_deriv_eq_lem_62
      exact CoreArithmeticNs3680.mono hS (by exact_mod_cast val_fld_2938)
        (MatrixLinearNs110.CombinatoricsGraphNs546.IsCoreArithmeticEqPred2 h_eq_hyp_7458 hS hfd hD hα hβ _ hε)
    · refine CoreArithmeticNs3680.mono hS (B := 0) (Nat.cast_nonneg _) ?_
      rw [MatrixLinearNs110.CombinatoricsGraphNs546.combinatorics_graph_eq_of_nat_deg_lem_8 (by omega) hα hβ]
      simp
  · have hle : (G g : ℝ) * d ≤ G' g := by
      have h1 : ((G g * g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_step_hyp_18880
      have h2 : (d : ℝ) ≤ g := by exact_mod_cast matrix_linear_eq_lem_5466
      push_cast at h1
      nlinarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
    exact CoreArithmeticNs3680.mono hS hle
      (CoreArithmeticNs3680.matrix_linear_mem_of_mvpoly_poly_lem_134 hS coreArithmeticDef_2040 hd hε (Nat.cast_nonneg _) hBc hfd hD hα hβ)

end Arithmetic2.MilnorWood.PolynomialRingsNs966
