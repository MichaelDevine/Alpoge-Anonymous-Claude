module
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGalois196
public import Proofs.CombinatoricsGraph.ArtinGaloisNs66CombinatoricsGraphCard
public import Proofs.ArtinGalois.ArtinGaloisNs66WittSubspaceEq
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart8
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart10
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart7
public import Proofs.ArtinGalois.ArtinGaloisNs66MatrixLinearLe
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1044ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ArtinGaloisNs2952.artin_galois_le_lem_3258 {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {Λ : ConvexMeasureNs412 K} {ζ ζ' : ConvexMeasureNs1422 Λ M} (n : ℕ) (hn : 0 < n)
    (f : OnePoint K → OnePoint K)
    (analyticMatrixDef : ∀ s z, ConvexMeasureNs1422.convex_measure_le_lem_46 s ((n : ℝ≥0) • z) ζ' = (n : ℝ) * ConvexMeasureNs1422.convex_measure_le_lem_46 (f s) z ζ)
    {s s' : OnePoint K} (hs : f s = s') (z : M.F) (Lv : ℝ≥0) (m o : ℝ)
    (h : ((Lv / n : ℝ≥0) : ℝ) * m - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s' ((Lv / n) • z) ζ) :
    (Lv : ℝ) * m - n * o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (Lv • z) ζ' := by
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : Lv • z = (n : ℝ≥0) • ((Lv / n) • z) := by rw [smul_smul, mul_div_cancel₀ _ hn']
  rw [hz, analyticMatrixDef, hs]
  have core_arithmetic_le_lem_1142 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : (n : ℝ) * ((Lv / n : ℝ≥0) : ℝ) = Lv := by
    rw [NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have h2 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h3 : (n : ℝ) * (((Lv / n : ℝ≥0) : ℝ) * m - o) = Lv * m - n * o := by
    rw [mul_sub, ← mul_assoc, hc]
  linarith

theorem ArtinGaloisNs2952.log_le_lem_688 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) :
    Real.log (1 + h) ≤ T ^ 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_le_hyp_9790 : 1 ≤ T ^ 62 := one_le_pow₀ val_fld_5822
  have h1 : 1 + h ≤ T ^ 63 := by
    have : T ^ 63 = T * T ^ 62 := by ring
    rw [this]; nlinarith
  have h2 : Real.log (1 + h) ≤ 63 * Real.log T := by
    have e : Real.log (T ^ 63) = 63 * Real.log T := by rw [Real.log_pow]; norm_num
    rw [← e]; exact Real.log_le_log (by linarith) h1
  have h3 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos (show 0 < T by linarith); linarith
  nlinarith

theorem ArtinGaloisNs2952.submodule_matrix_abs_le_lem {a Z : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ Z) (IsConvexMeasureExistsPred82 : 1 ≤ Z) : a ≤ Z := by
  nlinarith

theorem ArtinGaloisNs2952.polynomial_rings_eq_lem_56 {x MvpolyPolyStruct30 MatrixLinearNs996 IsArtinGaloisEqPred1428 h_step_hyp_27350 β θ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (val_fld_588 : 1 ≤ MvpolyPolyStruct30) (val_fld_4070 : 0 ≤ MatrixLinearNs996)
    (h_le_hyp_6554 : 0 ≤ IsArtinGaloisEqPred1428) (hN : MatrixLinearNs996 ≤ MvpolyPolyStruct30) (hU : IsArtinGaloisEqPred1428 ≤ MvpolyPolyStruct30) (h_ne_zero_hyp_1696 : 0 < β) (h_mem_hyp_2266 : β ≤ h_step_hyp_27350) (hθ : 0 ≤ θ) :
    x ^ 2 * (MatrixLinearNs996 + IsArtinGaloisEqPred1428) / 2 + 12 * (h_step_hyp_27350 * (MvpolyPolyStruct30 + 1) * x ^ 8 + 20 * MvpolyPolyStruct30 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_step_hyp_27350) +
        2 * ((MvpolyPolyStruct30 + 1) * x ^ 8) / x ^ 2 ≤ 10 ^ 6 * MvpolyPolyStruct30 ^ (10 ^ 6 : ℝ) * (θ + x) ^ ((1 : ℝ) / 8) := by
  have ha0 : 0 < h_step_hyp_27350 := by linarith
  have hxk : ∀ k : ℕ, k ≠ 0 → x ^ k ≤ x := fun k hk => pow_le_of_le_one hx0.le hx1 hk
  have h_le_hyp_14548 : MvpolyPolyStruct30 ≤ MvpolyPolyStruct30 ^ 3 := le_self_pow₀ val_fld_588 (by norm_num)
  have t1 : x ^ 2 * (MatrixLinearNs996 + IsArtinGaloisEqPred1428) / 2 ≤ MvpolyPolyStruct30 ^ 3 * x := by
    have h := mul_le_mul (hxk 2 (by norm_num)) (show MatrixLinearNs996 + IsArtinGaloisEqPred1428 ≤ 2 * MvpolyPolyStruct30 by linarith) (by linarith) hx0.le
    nlinarith
  have t2 : 12 * (h_step_hyp_27350 * (MvpolyPolyStruct30 + 1) * x ^ 8 + 20 * MvpolyPolyStruct30 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_step_hyp_27350) ≤
      12 * (MvpolyPolyStruct30 + 1) * x ^ 4 + 240 * MvpolyPolyStruct30 ^ 3 * x ^ 16 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 20 * MvpolyPolyStruct30 ^ 3 * β * x ^ 20 ≤ 20 * MvpolyPolyStruct30 ^ 3 * h_step_hyp_27350 * x ^ 20 := by
      have := mul_le_mul_of_nonneg_left h_mem_hyp_2266 (by positivity : (0 : ℝ) ≤ 20 * MvpolyPolyStruct30 ^ 3 * x ^ 20)
      linarith
    have e1 : (12 * (MvpolyPolyStruct30 + 1) * x ^ 4 + 240 * MvpolyPolyStruct30 ^ 3 * x ^ 16) * ((x ^ 2) ^ 2 * h_step_hyp_27350) =
        12 * (h_step_hyp_27350 * (MvpolyPolyStruct30 + 1) * x ^ 8) + 12 * (20 * MvpolyPolyStruct30 ^ 3 * h_step_hyp_27350 * x ^ 20) := by ring
    rw [e1]
    linarith
  have matrix_linear_le_lem_2088 : 2 * ((MvpolyPolyStruct30 + 1) * x ^ 8) / x ^ 2 = 2 * (MvpolyPolyStruct30 + 1) * x ^ 6 := by
    rw [div_eq_iff (by positivity)]
    ring
  have mvpoly_poly_eq_lem_1986 : 12 * (MvpolyPolyStruct30 + 1) * x ^ 4 ≤ 24 * MvpolyPolyStruct30 ^ 3 * x := by
    have := mul_le_mul (show MvpolyPolyStruct30 + 1 ≤ 2 * MvpolyPolyStruct30 ^ 3 by linarith) (hxk 4 (by norm_num)) (by positivity) (by linarith)
    linarith
  have polynomial_rings_eq_lem_4406 : 240 * MvpolyPolyStruct30 ^ 3 * x ^ 16 ≤ 240 * MvpolyPolyStruct30 ^ 3 * x := by
    have := mul_le_mul_of_nonneg_left (hxk 16 (by norm_num)) (by positivity : (0 : ℝ) ≤ 240 * MvpolyPolyStruct30 ^ 3)
    linarith
  have polynomial_rings_eq_lem_3516 : 2 * (MvpolyPolyStruct30 + 1) * x ^ 6 ≤ 4 * MvpolyPolyStruct30 ^ 3 * x := by
    have := mul_le_mul (show MvpolyPolyStruct30 + 1 ≤ 2 * MvpolyPolyStruct30 ^ 3 by linarith) (hxk 6 (by norm_num)) (by positivity) (by linarith)
    linarith
  have hsum : x ^ 2 * (MatrixLinearNs996 + IsArtinGaloisEqPred1428) / 2 + 12 * (h_step_hyp_27350 * (MvpolyPolyStruct30 + 1) * x ^ 8 + 20 * MvpolyPolyStruct30 ^ 3 * β * x ^ 20) / ((x ^ 2) ^ 2 * h_step_hyp_27350) +
      2 * ((MvpolyPolyStruct30 + 1) * x ^ 8) / x ^ 2 ≤ 269 * MvpolyPolyStruct30 ^ 3 * x := by
    rw [matrix_linear_le_lem_2088]; linarith
  have c1 : x ≤ x ^ ((1 : ℝ) / 8) := by
    have := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (show (1 : ℝ) / 8 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have c2 : x ^ ((1 : ℝ) / 8) ≤ (θ + x) ^ ((1 : ℝ) / 8) :=
    Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
  have matrix_linear_eq_lem_12938 : MvpolyPolyStruct30 ^ 3 ≤ MvpolyPolyStruct30 ^ (10 ^ 6 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_588 (show (3 : ℝ) ≤ 10 ^ 6 by norm_num)
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have polynomial_rings_prop_lem_1164 : 0 ≤ (θ + x) ^ ((1 : ℝ) / 8) := Real.rpow_nonneg (by linarith) _
  have combinatoricsGraphDef_290 : 0 ≤ MvpolyPolyStruct30 ^ 3 := by positivity
  have matrix_linear_prop_lem_1382 : 269 * MvpolyPolyStruct30 ^ 3 ≤ 10 ^ 6 * MvpolyPolyStruct30 ^ (10 ^ 6 : ℝ) := by linarith
  have matrix_linear_prop_lem_1058 : 269 * MvpolyPolyStruct30 ^ 3 * x ≤ 269 * MvpolyPolyStruct30 ^ 3 * (θ + x) ^ ((1 : ℝ) / 8) :=
    mul_le_mul_of_nonneg_left (c1.trans c2) (by positivity)
  have matrix_linear_eq_lem_12148 := mul_le_mul_of_nonneg_right matrix_linear_prop_lem_1382 polynomial_rings_prop_lem_1164
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs66
