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

namespace CoreArithmeticNs3918

theorem core_arithmetic_le_lem_1062 (G G' : ℕ → ℕ) (hL : Lift G G') {g d : ℕ} (matrix_linear_eq_lem_5466 : d ≤ g)
    (hd : 3 ≤ d) :
    convexMeasureDef_696 d * convexMeasureDef_696 d ^ (d - 2) * (G g : ℝ) ≤ G' g := by
  obtain ⟨⟨hmono, h_finrank_le_hyp_142⟩, hlift⟩ := hL
  have hinf : ∀ b, b ≤ G b := fun b =>
    le_trans (le_trans (by omega : b ≤ b + 2) (Nat.le_self_pow (by omega) (b + 2))) (h_finrank_le_hyp_142 b)
  have h2 : G (G g) ≤ G' g := by
    have hm := hmono.monotone_iterate_of_le_map (hinf g)
    have h_step_hyp_22886 : G^[2] g ≤ G^[99] g := hm (by norm_num)
    exact le_trans h_step_hyp_22886 (hlift g)
  set a := G g with h_step_hyp_44200
  have ha : (g + 2) ^ (g + 2) ≤ a := h_finrank_le_hyp_142 g
  have matrix_linear_eq_lem_5150 : (d + 2) ^ 3 * (d - 1) ≤ a + 1 :=
    calc (d + 2) ^ 3 * (d - 1) ≤ (d + 2) ^ 3 * (d + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ a + 1 := le_trans ha (Nat.le_succ a)
  have log_height_abs_le_lem : 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ G' g :=
    calc 2 ^ ((d + 2) ^ 3 * (d - 1)) * a ≤ 2 ^ (a + 1) * (a + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150) (by omega)
      _ ≤ (a + 2) ^ (a + 1) * (a + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (a + 2) ^ (a + 2) := by ring
      _ ≤ G a := h_finrank_le_hyp_142 a
      _ ≤ G' g := h2
  have h_eq_hyp_6764 : convexMeasureDef_696 d * convexMeasureDef_696 d ^ (d - 2) = (2 : ℝ) ^ ((d + 2) ^ 3 * (d - 1)) := by
    unfold convexMeasureDef_696
    rw [← pow_succ', ← pow_mul, show d - 2 + 1 = d - 1 by omega]
  rw [h_eq_hyp_6764]
  exact_mod_cast log_height_abs_le_lem

end CoreArithmeticNs3918

open CoreArithmeticNs3918 in
theorem CoreArithmeticNs3918 : IsWittSubspaceLePred120 := by
  intro hsize h_eq_zero_hyp_80 G G' hL hw g d matrix_linear_eq_lem_5466 hd f hf hD x y V hxy hV hV0
  have hw' := hw g d matrix_linear_eq_lem_5466
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := Arithmetic2.MilnorWood.MatrixLinearNs110.CombinatoricsGraphNs784.inj_prod_exists_lem f d hf
  obtain ⟨h_step_hyp_7316, p, β, hg, hgl, h_mem_hyp_16, hβ, h_lt_hyp_1854⟩ :=
    Arithmetic2.MilnorWood.MatrixLinearNs110.PolynomialRingsNs1010 Arithmetic2.MilnorWood.MatrixLinearNs110.CoreArithmeticNs1772
      f d x y V α hf hα hxy hV hV0
  have coeff_ne_zero_of_val_lem : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [h_step_hyp_7316, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := h_eq_zero_hyp_80 d (by omega) α x y coeff_ne_zero_of_val_lem
  obtain ⟨-, hdisc⟩ := Arithmetic2.MilnorWood.MatrixLinearNs110.CoreArithmeticNs1772 ℤ ℂ f d α core_arithmetic_eq_zero_lem_46 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with h_step_hyp_50862
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, h_step_hyp_50862]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨-, -, hM, -⟩ := hsize d f core_arithmetic_eq_zero_lem_46 hf
  have hM' := hM α hα
  have h_discr_ne_zero_hyp_2 : p.discr ≠ 0 := h_mem_hyp_16 ▸ hD
  have hdiam := (hw' p hg h_discr_ne_zero_hyp_2 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, h_mem_hyp_16] at hdiam
  rw [← h_lt_hyp_1854 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm h_step_hyp_7316
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with h_step_hyp_2560
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have artin_galois_exists_of_submodule_matrix_lem : min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * s) = s * min (sum_mem_of_ideal_lem_10 f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← h_step_hyp_2560, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (sum_mem_of_ideal_lem_10 _) s]
  rw [artin_galois_exists_of_submodule_matrix_lem] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set MatrixLinearNs898 := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set coreArithmeticDef_2398 := ‖β a - β b‖
  set ε : ℝ := 1 / ((g : ℝ) + 1) with h_step_hyp_16728
  set constantZero : ℝ := convexMeasureDef_696 d * convexMeasureDef_696 d ^ (d - 2) * (G g : ℝ) with hB0
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ MatrixLinearNs898 := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have h_step_hyp_36490 : 0 ≤ convexMeasureDef_696 d := by unfold convexMeasureDef_696; positivity
  have core_arithmetic_eq_lem_3242 : d - 1 = (d - 2) + 1 := by omega
  have h_le_hyp_10332 : 0 ≤ MilnorWood.size f := Nat.cast_nonneg _
  have key : s * H ^ (d - 2) ≤ s * (constantZero * sum_mem_of_ideal_lem_10 V * min (sum_mem_of_ideal_lem_10 f.discr) s *
      MilnorWood.size f ^ (d - 2) * sum_mem_of_ideal_lem_10 (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (convexMeasureDef_696 d * MatrixLinearNs898 ^ (d - 2) * Lp * coreArithmeticDef_2398) := by gcongr
      _ = convexMeasureDef_696 d * (A * MatrixLinearNs898) ^ (d - 2) * ((A * Lp) * coreArithmeticDef_2398) := by rw [core_arithmetic_eq_lem_3242]; ring
      _ ≤ convexMeasureDef_696 d * (convexMeasureDef_696 d * MilnorWood.size f) ^ (d - 2) * (|(V : ℝ)| * coreArithmeticDef_2398) := by
          rw [← hVn]; gcongr
      _ ≤ convexMeasureDef_696 d * (convexMeasureDef_696 d * MilnorWood.size f) ^ (d - 2) *
          ((G g : ℝ) * sum_mem_of_ideal_lem_10 V * (s * min (sum_mem_of_ideal_lem_10 f.discr) s) * sum_mem_of_ideal_lem_10 (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by rw [hB0]; ring
  have hfin := le_of_mul_le_mul_left key hs0
  have h_integral_hyp_2 : ∀ m : ℤ, 0 ≤ sum_mem_of_ideal_lem_10 m := fun m => Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  have hR : 0 ≤ sum_mem_of_ideal_lem_10 V * min (sum_mem_of_ideal_lem_10 f.discr) s * MilnorWood.size f ^ (d - 2) *
      sum_mem_of_ideal_lem_10 (V * f.discr) ^ ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (h_integral_hyp_2 V) (le_min (h_integral_hyp_2 _) hs0.le))
      (pow_nonneg h_le_hyp_10332 _)) (Real.rpow_nonneg (h_integral_hyp_2 _) _)
  calc H ^ (d - 2) ≤ constantZero * (sum_mem_of_ideal_lem_10 V * min (sum_mem_of_ideal_lem_10 f.discr) s * MilnorWood.size f ^ (d - 2) *
        sum_mem_of_ideal_lem_10 (V * f.discr) ^ ε) := hfin.trans_eq (by ring)
    _ ≤ (G' g : ℝ) * (sum_mem_of_ideal_lem_10 V * min (sum_mem_of_ideal_lem_10 f.discr) s * MilnorWood.size f ^ (d - 2) *
        sum_mem_of_ideal_lem_10 (V * f.discr) ^ ε) := mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_1062 G G' hL matrix_linear_eq_lem_5466 hd) hR
    _ = _ := by ring

end Arithmetic2.MilnorWood.PolynomialRingsNs966
