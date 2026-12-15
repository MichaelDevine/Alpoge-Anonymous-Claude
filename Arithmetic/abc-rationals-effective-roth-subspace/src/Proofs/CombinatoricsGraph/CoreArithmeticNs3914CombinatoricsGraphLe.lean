import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3
import Proofs.CoreArithmetic.CoreArithmeticNs3914CoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs64LogSumEventuallyPart3
import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart5

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22 convexMeasureDef_462 convexMeasureDef_222)
open Arithmetic2.ConvexMeasureBoxNs (ConvexMeasureSitesNs coeff_abs_eq_zero_lem IsConvexMeasureLePred coreArithmeticDef_1504 MatrixLinearNs108)

namespace CombinatoricsGraphNs686

theorem combinatorics_graph_le_lem_2994 (t : ℝ) : (matrix_linear_eq_lem_60 t : ℝ) = 2 + (sum_exists_lem_32 t : ℝ) / 2 := by
  simp [matrix_linear_eq_lem_60]

theorem card_le_of_matrix_lem_2 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) : ((sum_exists_lem_32 t + 2 : ℕ) : ℝ) ≤ l := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have hc : (sum_exists_lem_32 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  have a : t ≤ t ^ 13 := le_self_pow₀ h1 (by norm_num)
  have b : 1 ≤ t ^ 7 := one_le_pow₀ h1
  have e : t ^ 20 = t ^ 7 * t ^ 13 := by ring
  push_cast
  nlinarith

theorem combinatorics_graph_eq_of_sum_lem_58 (H : ℕ) (c : ℝ) :
    ∑ v : Fin (H + 2), (2 + (tendstoCardNcardDef v : ℝ) * c) = 2 * ((H : ℝ) + 2) + (2 + (H : ℝ) / 2) * c := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, CoreArithmeticNs3340.core_arithmetic_eq_of_sum_lem_70]
  simp
  ring

theorem combinatorics_graph_le_lem_3074 {N S T a L B : ℝ} (hN : 0 ≤ N) (hT : 0 ≤ T) (ha : 0 ≤ a) (hS : S ≤ T * a) (hL : S - N ≤ L)
    (hB : a * L ≤ B) (hB0 : 0 ≤ B) : N * (S - N) ≤ T * B := by
  rcases le_total (S - N) 0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hN, mul_nonneg hT hB0]
  · calc N * (S - N) ≤ (T * a) * L := mul_le_mul (by linarith) hL h (by positivity)
      _ = T * (a * L) := by ring
      _ ≤ T * B := mul_le_mul_of_nonneg_left hB hT

theorem combinatorics_graph_le_lem_2088 {H r ν : ℝ} (hH : 0 ≤ H) (hr : r ≤ ν + 5) :
    2 * (H + 2) + (2 + H / 2) * r ≤ (2 + H / 2) * (ν + 14) := by
  nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 + H / 2 by positivity)]

theorem combinatorics_graph_le_lem_22 {H R l : ℝ} (hk : H + 2 ≤ l) (hR : R ≤ l ^ 2) (h_step_hyp_14068 : 0 ≤ R) (hl : 3 ≤ l) :
    (H + 2) * R + 2 * (H + 2) ≤ l ^ 4 := by
  have a1 : (H + 2) * R ≤ l * l ^ 2 := mul_le_mul hk hR h_step_hyp_14068 (by positivity)
  have a2 : l ≤ l ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have a3 := mul_le_mul_of_nonneg_right hl (show 0 ≤ l ^ 3 by positivity)
  nlinarith

theorem combinatorics_graph_le_lem_1182 {T c l J D₁ D₂ : ℝ} (val_fld_2864 : 0 ≤ T) (hT : T ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ l)
    (h_le_hyp_11480 : D₁ ≤ J ^ 2 / 2) (h_le_hyp_440 : D₂ ≤ J ^ 2 / 2) (hl : 2 ≤ l) (h_le_hyp_12008 : l ^ 7 ≤ J) : T * (c * (D₁ + D₂ + l ^ 5)) ≤ J ^ 4 := by
  have h_le_hyp_6148 : l ^ 2 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have matrix_eq_zero_lem_168 : 2 ≤ J := (le_self_pow₀ (by linarith) (by norm_num)).trans' hl |>.trans h_le_hyp_12008
  calc T * (c * (D₁ + D₂ + l ^ 5)) ≤ T * (c * (J ^ 2 + l ^ 5)) := by gcongr; linarith
    _ ≤ l * (l * (J ^ 2 + l ^ 5)) := by gcongr
    _ = l ^ 2 * J ^ 2 + l ^ 7 := by ring
    _ ≤ J * J ^ 2 + J := by gcongr; linarith
    _ ≤ J ^ 4 := by
        have e1 := mul_le_mul_of_nonneg_right matrix_eq_zero_lem_168 (show 0 ≤ J * J ^ 2 by positivity)
        have e2 : J ≤ J * J ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
        have matrix_linear_eq_lem_9940 : J ^ 4 = J * (J * J ^ 2) := by ring
        linarith

theorem combinatorics_graph_le_lem_2546 {D S L F T c l D₁ D₂ σ : ℝ} (hD : D ≤ S + L * F + l ^ 15)
    (hS : S ≤ T * (c * (D₁ + D₂ + l ^ 5))) (hF : L * F ≤ L * (T * c * σ)) (h_mem_hyp_1064 : 1 ≤ T * c) (hl : 2 ≤ l) :
    D ≤ T * c * (D₁ + D₂ + σ * L + l ^ 21) := by
  have c1 : l ^ 5 + l ^ 15 ≤ l ^ 21 := ConvexMeasureNs64.convex_measure_le_lem hl 5 15
  have c2 : l ^ 15 ≤ T * c * l ^ 15 := le_mul_of_one_le_left (by positivity) h_mem_hyp_1064
  have matrix_linear_eq_lem_12938 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ T * c by linarith)
  nlinarith

end CombinatoricsGraphNs686

open CombinatoricsGraphNs686 in
theorem combinatorics_graph_eq_lem_3626 : CombinatoricsGraphNs686 := by
  intro exp_eventually_lem_18 IsConvexMeasureExistsPred58 red lines defect h_step_hyp_57180 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hj hQ diff_on_diff_exists_lem_8 he₁ he₂ h_le_hyp_11480 h_le_hyp_440
  obtain ⟨hT, matrix_linear_ne_zero_lem_686, hbe, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 le_rfl).trans hT
  have hl : coeff_abs_eq_zero_lem s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans matrix_linear_ne_zero_lem_686
  have t1 : (1 : ℝ) ≤ coeff_abs_eq_zero_lem s := by linarith
  have h_le_hyp_9492 : 10 ^ 6 ≤ s.lam := ht.trans ((le_self_pow₀ t1 (by norm_num)).trans hl)
  have hw := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_3912 s hW.ok
  have h_le_hyp_10786 := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 (Arithmetic2.ConvexMeasureBoxNs.convex_measure_lt_lem_312 (C₀ := 10) le_rfl) s hW.ok
  have h_le_hyp_12008 : s.lam ^ 7 ≤ s.J :=
    (pow_le_pow_right₀ (by linarith) (by have := K.prop_fld_234; omega)).trans hbe
  have h_le_hyp_6148 : s.lam ≤ s.lam ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have matrix_eq_zero_lem_168 : 10 ^ 6 ≤ s.J := by linarith
  have hk : ((sum_exists_lem_32 (coeff_abs_eq_zero_lem s) + 2 : ℕ) : ℝ) ≤ s.lam := card_le_of_matrix_lem_2 ht hl
  have hk' : (sum_exists_lem_32 (coeff_abs_eq_zero_lem s) : ℝ) + 2 ≤ s.lam := by exact_mod_cast hk
  have val_fld_2864 : (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) : ℝ) = 2 + (sum_exists_lem_32 (coeff_abs_eq_zero_lem s) : ℝ) / 2 := combinatorics_graph_le_lem_2994 _
  have h_ne_zero_hyp_280 : (0 : ℝ) ≤ sum_exists_lem_32 (coeff_abs_eq_zero_lem s) := Nat.cast_nonneg _
  have hlo : s.lam / 2 ≤ lo (IsConvexMeasureLePred s) s.lam := hw.convex_measure_le_lem_1784
  have h_step_hyp_56588 : lo (IsConvexMeasureLePred s) s.lam ≤ s.lam := hw.lo_le
  have h_le_hyp_5510 : 1 ≤ (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) : ℝ) * lo (IsConvexMeasureLePred s) s.lam := by rw [val_fld_2864]; nlinarith
  obtain ⟨y, z, R, r, hR, core_arithmetic_eq_lem_15176, hDz, sum_ne_zero_of_abs_lem⟩ := IsConvexMeasureExistsPred58 U hA hW hj h_le_hyp_11480 h_le_hyp_440
  choose hf hz h_eq_hyp_8354 hy hzy h_mem_hyp_4048 using core_arithmetic_eq_lem_15176
  have h_sum_hyp_236 : ∑ v, d.D (z v) ≤ s.J ^ 4 := hDz.trans (combinatorics_graph_le_lem_1182 (by rw [val_fld_2864]; positivity)
    (by rw [val_fld_2864]; linarith) (by linarith) h_step_hyp_56588 h_le_hyp_11480 h_le_hyp_440 (by linarith) h_le_hyp_12008)
  have h_step_hyp_26672 := red z R Q hf hz hA hW.ok hQ hk hR diff_on_diff_exists_lem_8 h_sum_hyp_236
  obtain ⟨h_le_hyp_5840, log_height_finrank_le_lem_62⟩ := ConvexMeasureNs64.convex_measure_prop_of_abs_lem_32 hA hf hz hQ h_eq_hyp_8354
  obtain ⟨_, rfl, h_eq_hyp_7622⟩ := Arithmetic2.ConvexMeasureBoxNs.log_sum_eventually_lem_4 hA 2
  have core_arithmetic_eq_lem_1694 : ((sum_exists_lem_32 (coeff_abs_eq_zero_lem s) + 2 : ℕ) : ℝ) ≤ s.lam ^ 2 := hk.trans (le_self_pow₀ (by linarith) two_ne_zero)
  have hhf := Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1798.1 h_eq_hyp_7622 s hW.ok (convexMeasureDef_222 z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl core_arithmetic_eq_lem_1694 hR
  generalize (convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1)) = h₀ at h_le_hyp_5840 log_height_finrank_le_lem_62 hhf h_step_hyp_26672
  change d.D h₀ ≤ ∑ v, d.D (z v) + Real.log Q * (norm_integral_eq_of_measurable_lem h₀.matrix_linear_eq_lem_3254 * (∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem h₀.matrix_linear_eq_lem_3254)) + s.lam ^ 15
    at hhf
  push_cast at h_le_hyp_5840
  have hε0 : 0 ≤ ε₁ + ε₂ := add_nonneg (ConvexMeasureNs64.convex_measure_ne_lem_22 U.core_arithmetic_eq_lem_3856 h_le_hyp_10786) (ConvexMeasureNs64.convex_measure_ne_lem_22 U.lift₂ h_le_hyp_10786)
  have matrix_linear_eq_lem_4016 : coreArithmeticDef_1504 s 5 ≤ 10⁻¹ := by
    have h1 : (coeff_abs_eq_zero_lem s)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    exact (pow_le_of_le_one (by positivity) (h1.trans (by norm_num)) (by norm_num)).trans h1
  have hti : s.convexMeasureDef_126 1 ≤ 10⁻¹ := by
    rw [Sc.convexMeasureDef_126, pow_one]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨p, h_step_hyp_47996, h_step_hyp_41070⟩ := (sum_ne_zero_of_abs_lem.core_arithmetic_eq_lem_264 h_step_hyp_26672).core_arithmetic_eventually_of_abs_lem (by linarith) h_le_hyp_10786
  have h_card_lt_hyp := exp_eventually_lem_18 hW p
  have h_le_hyp_15370 : ε₁ + ε₂ ≤ 2 * (coeff_abs_eq_zero_lem s)⁻¹ ^ 5 := by
    have matrix_linear_eq_lem_8308 : coreArithmeticDef_1504 s 5 = (coeff_abs_eq_zero_lem s)⁻¹ ^ 5 := rfl
    linarith
  obtain ⟨hν, h_step_hyp_51824, mvpoly_poly_tot_deg_le_lem_206⟩ := h_step_hyp_57180 h_card_lt_hyp hj hε0 h_le_hyp_15370
  have h_step_hyp_45128 := (lines (𝒮 p) h_card_lt_hyp hj (U.deriv_norm_eventually_lem p)).2
  have h_step_hyp_50860 := defect (r := r) (r₀ := 2) (fun v => A.primeDef_126 p.1 (y v)) (fun v => A.primeDef_126 p.1 (z v).matrix_linear_eq_lem_3254) (Q : ℤ)
    h_card_lt_hyp hν h_step_hyp_45128 h_step_hyp_51824 fun v => ⟨(convex_measure_eq_lem_1674 p.1 (y v)).2.trans (hy v), (h_step_hyp_47996 v).trans (by linarith),
      (convex_measure_eq_lem_1674 p.1 _).1.trans (FilteredRingGrading.convex_measure_eq_zero_lem_532 (convex_measure_eq_lem_2252 A) _),
      by rw [← MatrixLinearNs110.convex_measure_eq_lem_6320]; exact (convex_measure_le_lem_2554 p.1 _ _).trans (h_mem_hyp_4048 v)⟩
  have hr : r ≤ coreArithmeticDef_2300 (IsConvexMeasureLePred s) s.lam j + (lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 5) := by
    have h1 : norm_integral_eq_of_measurable_lem (A.primeDef_126 p.1 (y 0)) ≤ dist (A.primeDef_126 p.1 (y 0)) ((𝒮 p).convexMeasureDef_4 (U.x p 0)) + norm_integral_eq_of_measurable_lem ((𝒮 p).convexMeasureDef_4 (U.x p 0)) :=
      dist_triangle _ _ _
    have h2 : norm_integral_eq_of_measurable_lem ((𝒮 p).convexMeasureDef_4 (U.x p 0)) = coreArithmeticDef_2300 (IsConvexMeasureLePred s) s.lam j := (h_step_hyp_45128 _).1
    rw [(convex_measure_eq_lem_1674 p.1 (y 0)).2, hy 0] at h1
    linarith [h_step_hyp_47996 0]
  have hS : ∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 ≤ 2 * ((sum_exists_lem_32 (coeff_abs_eq_zero_lem s) : ℝ) + 2) + (2 + (sum_exists_lem_32 (coeff_abs_eq_zero_lem s) : ℝ) / 2) * r := by
    rw [← combinatorics_graph_eq_of_sum_lem_58]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 ≤ dist (z v).matrix_linear_eq_lem_3254 (tendstoCardNcardDef v • y v) + norm_integral_eq_of_measurable_lem (tendstoCardNcardDef v • y v) := dist_triangle _ _ _
    rw [convex_measure_eq_lem_6884, hy v] at h1
    linarith [h_mem_hyp_4048 v]
  have hza : ∑ v, dist (A.primeDef_126 p.1 (z v)) (A.primeDef_126 p.1 (z v).matrix_linear_eq_lem_3254) ≤ 2 * ((sum_exists_lem_32 (coeff_abs_eq_zero_lem s) : ℝ) + 2) := by
    refine (Finset.sum_le_sum (g := fun _ => (2 : ℝ)) fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring)
    rw [dist_comm]
    exact (ConvexMeasureNs64.abs_le_of_prime_lem_4 p.1 _ _).trans (by rw [dist_self]; linarith [h_eq_hyp_8354 v])
  have hD := (ConvexMeasureNs64.abs_le_of_prime_lem_4 p.1 h₀ _).trans (add_le_add h_le_hyp_5840 ((h_step_hyp_41070 fun v => A.primeDef_126 p.1 (z v).matrix_linear_eq_lem_3254).trans
    (add_le_add hza le_rfl)))
  have h_eq_hyp_2362 : norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 _) (fun v => A.primeDef_126 p.1 (z v).matrix_linear_eq_lem_3254) (Q : ℤ)) ≤
      norm_integral_eq_of_measurable_lem h₀.matrix_linear_eq_lem_3254 + dist (A.primeDef_126 p.1 h₀.matrix_linear_eq_lem_3254) (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 _) (fun v => A.primeDef_126 p.1 (z v).matrix_linear_eq_lem_3254) (Q : ℤ)) := by
    have h1 := dist_triangle (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 _) (fun v => A.primeDef_126 p.1 (z v).matrix_linear_eq_lem_3254) (Q : ℤ)) (A.primeDef_126 p.1 h₀.matrix_linear_eq_lem_3254) 0
    have h2 : dist (A.primeDef_126 p.1 h₀.matrix_linear_eq_lem_3254) 0 = norm_integral_eq_of_measurable_lem h₀.matrix_linear_eq_lem_3254 := (convex_measure_eq_lem_1674 p.1 _).2
    have h3 := dist_comm (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 _) (fun v => A.primeDef_126 p.1 (z v).matrix_linear_eq_lem_3254) (Q : ℤ)) (A.primeDef_126 p.1 h₀.matrix_linear_eq_lem_3254)
    show dist _ 0 ≤ _
    linarith
  have hsa : ∑ v, norm_integral_eq_of_measurable_lem (A.primeDef_126 p.1 (z v).matrix_linear_eq_lem_3254) = ∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 :=
    Finset.sum_congr rfl fun v _ => (convex_measure_eq_lem_1674 p.1 _).2
  rw [hsa] at h_step_hyp_50860
  have h_ne_zero_hyp_354 : coreArithmeticDef_262 (coeff_abs_eq_zero_lem s) (IsConvexMeasureLePred s) s.lam (coreArithmeticDef_2300 (IsConvexMeasureLePred s) s.lam j) (lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 6) (2 * 2) +
      5 * ((sum_exists_lem_32 (coeff_abs_eq_zero_lem s) : ℝ) + 2) =
      coreArithmeticDef_262 (coeff_abs_eq_zero_lem s) (IsConvexMeasureLePred s) s.lam (coreArithmeticDef_2300 (IsConvexMeasureLePred s) s.lam j) (lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    unfold coreArithmeticDef_262
    ring
  have hdiff : ∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem h₀.matrix_linear_eq_lem_3254 ≤
      coreArithmeticDef_262 (coeff_abs_eq_zero_lem s) (IsConvexMeasureLePred s) s.lam (coreArithmeticDef_2300 (IsConvexMeasureLePred s) s.lam j) (lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 6) 9 := by
    linarith
  have hT : (0 : ℝ) ≤ matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) := by rw [val_fld_2864]; positivity
  have h_le_hyp_15048 : 0 ≤ lo (IsConvexMeasureLePred s) s.lam := by linarith
  have hX : ∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 ≤ matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * (coreArithmeticDef_2300 (IsConvexMeasureLePred s) s.lam j + lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 14) := by
    rw [val_fld_2864]
    have := combinatorics_graph_le_lem_2088 h_ne_zero_hyp_280 (show r ≤ coreArithmeticDef_2300 (IsConvexMeasureLePred s) s.lam j + lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 5 by linarith)
    linarith
  have h_deriv_hyp_20 : 0 ≤ absDef_16 (IsConvexMeasureLePred s) := by linarith [hw.prop_fld_1486, hw.pos]
  have h_step_hyp_49996 : (matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) : ℝ) * lo (IsConvexMeasureLePred s) s.lam * MatrixLinearNs108 s =
      matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * ((1 + 3 / √(coeff_abs_eq_zero_lem s)) * lo (IsConvexMeasureLePred s) s.lam ^ 2 * absDef_16 (IsConvexMeasureLePred s)) := by
    rw [Arithmetic2.ConvexMeasureBoxNs.MatrixLinearNs108]
    ring
  have hfac : norm_integral_eq_of_measurable_lem h₀.matrix_linear_eq_lem_3254 * (∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 - norm_integral_eq_of_measurable_lem h₀.matrix_linear_eq_lem_3254) ≤ matrix_linear_eq_lem_60 (coeff_abs_eq_zero_lem s) * lo (IsConvexMeasureLePred s) s.lam * MatrixLinearNs108 s := by
    rw [h_step_hyp_49996]
    refine combinatorics_graph_le_lem_3074 dist_nonneg hT (by have := mul_nonneg h_le_hyp_15048 hε0; linarith) hX hdiff mvpoly_poly_tot_deg_le_lem_206 (by positivity)
  have h_log_hyp_64 := mul_le_mul_of_nonneg_left hfac (Real.log_natCast_nonneg Q)
  refine ⟨h₀.matrix_linear_eq_lem_3254, log_height_finrank_le_lem_62.mono ?_ (hhf.trans ?_), ?_⟩
  · push_cast
    exact combinatorics_graph_le_lem_22 hk' hR (Nat.cast_nonneg _) (by linarith)
  · exact combinatorics_graph_le_lem_2546 le_rfl hDz h_log_hyp_64 h_le_hyp_5510 (by linarith)
  · refine (sum_ne_zero_of_abs_lem.core_arithmetic_eq_lem_264 h_step_hyp_26672).mono (by linarith) fun q ⟨h₁, h₂⟩ => ?_
    have hkp : sum_exists_lem_32 (coeff_abs_eq_zero_lem s) + 2 ≤ (q.1 : ℕ) := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
      exact_mod_cast hk.trans ((h_le_hyp_6148.trans h_le_hyp_12008).trans (this.trans q.2.1))
    have hc := ConvexMeasureNs64.inj_eq_lem_146 (AlgebraicClosure (ZMod q.1)) q.1 hkp
    rw [ConvexMeasureIncNs.convex_measure_eq_of_inj_zmod_lem_4 _ hc]
    have h4 : ∑ v, dist (A.primeDef_126 q.1 (z v)) ((𝒮 q).convexMeasureDef_4 (tendstoCardNcardDef v • U.x q v)) ≤
        2 * ((sum_exists_lem_32 (coeff_abs_eq_zero_lem s) : ℝ) + 2) + (2 + (sum_exists_lem_32 (coeff_abs_eq_zero_lem s) : ℝ) / 2) * (lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 5) := by
      rw [← combinatorics_graph_eq_of_sum_lem_58]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [ConvexMeasureIncNs.convex_measure_eq_zero_lem_566]
      have d1 := dist_triangle (A.primeDef_126 q.1 (z v)) (tendstoCardNcardDef v • A.primeDef_126 q.1 (y v)) (tendstoCardNcardDef v • (𝒮 q).convexMeasureDef_4 (U.x q v))
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at d1
      have d2 : dist (A.primeDef_126 q.1 (z v)) (tendstoCardNcardDef v • A.primeDef_126 q.1 (y v)) ≤ 2 := by
        rw [← MatrixLinearNs110.convex_measure_eq_lem_6320]
        exact (convex_measure_le_lem_2554 q.1 _ _).trans (hzy v)
      have d3 := mul_le_mul_of_nonneg_left (h₁ v) (NNReal.coe_nonneg (tendstoCardNcardDef v))
      linarith
    have h5 := (ConvexMeasureNs64.abs_le_of_prime_lem_4 q.1 h₀ _).trans (add_le_add h_le_hyp_5840 ((h₂ fun v => (𝒮 q).convexMeasureDef_4 (tendstoCardNcardDef v • U.x q v)).trans
      (add_le_add h4 le_rfl)))
    rw [val_fld_2864]
    have := combinatorics_graph_le_lem_2088 h_ne_zero_hyp_280 (le_refl (lo (IsConvexMeasureLePred s) s.lam * (ε₁ + ε₂) + 5))
    linarith

end Arithmetic2.E.CoreArithmeticNs3914
