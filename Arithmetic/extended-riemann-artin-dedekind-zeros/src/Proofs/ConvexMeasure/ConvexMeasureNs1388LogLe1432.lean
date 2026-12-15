module

public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs2054ConvexMeasureExp
public import Proofs.ConvexMeasure.ConvexMeasureNs1098ConvexMeasure734
public import Proofs.CoreArithmetic.CoreArithmeticNs998CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1388

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem log_le_lem_1432 (hS : IsExpGaloisExistsPred) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      MatrixLinearNs708 c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      MatrixLinearNs708 k (polyDef_24 sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * (polyDef_24 sc k hG he).T ^ 10 ≤ Q₀ →
        Real.log Q₀ ≤ (polyDef_24 sc k hG he).T / 2 →
      ∀ (J : w.ConvexMeasureNs1206 sc Q a) (J₀ : w.ConvexMeasureNs1206 (polyDef_24 sc k hG he) Q₀ a) (B : towerBound → ZMod Q) (B₀ : towerBound → ZMod Q₀)
        (X : towerBound → ZMod q), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) → MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X) →
        dist (absDef_484 X (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B))
          (absDef_484 X (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀)) ≤ 3 / (4 * sc.T) := by
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_8 hS 6
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ConvexMeasureNs1098.CoreArithmeticStruct82 hS
  refine ⟨cF + mvpoly_poly_coeff_le_lem_92, fun k hk w sc g q₀ l L m a q _ h_closed_hyp_32 hG he h_step_hyp_14264 Q _ hQ h_log_hyp_64 Q₀ _ h_step_hyp_43780 h_log_le_hyp_1158 J J₀ B B₀ X
    hBX h_le_hyp_13168 => ?_⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_1524 : (polyDef_24 sc k hG he).T = 4 * sc.T := rfl
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_lt_hyp_814 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
  have hip : tensorLiouvilleDef_126 (J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, h_cont_hyp_150, hq₀, h_le_hyp_7478, h_step_hyp_45838, hL, hm, hst, hle, hon, h_le_hyp_860, hq, -⟩ :=
      h_closed_hyp_32.mono (show cF ≤ cF + mvpoly_poly_coeff_le_lem_92 by omega)
    exact hF w sc g hR h_cont_hyp_150 q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 hL a m hm hst hle hon h_le_hyp_860 q hq Q hQ h_log_hyp_64 J B X hBX
  have h_step_hyp_50094 : tensorLiouvilleDef_126 (J₀.Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, h_cont_hyp_150, hq₀, h_le_hyp_7478, h_step_hyp_45838, hL, hm, hst, hle, hon, h_le_hyp_860, hq, -⟩ :=
      h_step_hyp_14264.mono (show cF ≤ k by omega)
    refine (hF w _ g hR h_cont_hyp_150 q₀ hq₀ h_le_hyp_7478 l L h_step_hyp_45838 hL a m hm hst hle hon h_le_hyp_860 q hq Q₀ h_step_hyp_43780 h_log_le_hyp_1158 J₀ B₀ X
      h_le_hyp_13168).trans ?_
    rw [val_fld_1524]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ val_fld_2864.le (by linarith) 6)
  obtain ⟨S, Q₂, h_step_hyp_35736, hST, h_sum_hyp_216, h_sum_mem_hyp_134, h_le_hyp_12978, h_step_hyp_28930, h_step_hyp_58392, ⟨J₂⟩, ⟨J', hJ'⟩, ⟨J₀', h_matrix_det_ne_zero_hyp_8⟩⟩ :=
    hC k (by omega) w sc g q₀ l L m a q (h_closed_hyp_32.mono (by omega)) hG he h_step_hyp_14264 Q h_log_hyp_64 Q₀ h_log_le_hyp_1158 J J₀
  haveI := h_step_hyp_35736
  obtain ⟨D, hD, h_le_hyp_12454⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod Q₂) hBX.1
  obtain ⟨D₀, h_eq_hyp_3386, h_step_hyp_58000⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod Q₂) h_le_hyp_13168.1
  have h_ne_zero_hyp_2010 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q₀ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ val_fld_2864.le (by rw [val_fld_1524]; linarith) 10) polynomial_rings_eq_lem_1442) h_step_hyp_43780
  have h_step_hyp_4534 : 4 * (q : ℝ) ≤ Q := by nlinarith
  have h_le_hyp_11202 : 4 * (q : ℝ) ≤ Q₀ := by nlinarith
  have hr : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_lt_hyp_742, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ
  have hr₀ : (q : ℝ) / Q₀ ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ h_lt_hyp_814, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ'
  obtain ⟨hU, h_step_hyp_57970⟩ := ConvexMeasureNs2054.convex_measure_prop_of_exp_zmod_lem_2 J' J₂ hBX hD h_le_hyp_12454 h_le_hyp_12978 h_step_hyp_58392 h_step_hyp_4534 (o := (sc.T ^ 6)⁻¹)
    (by rw [hJ']; exact hip)
  obtain ⟨hU₀, h_step_hyp_52430⟩ := ConvexMeasureNs2054.convex_measure_prop_of_exp_zmod_lem_2 J₀' J₂ h_le_hyp_13168 h_eq_hyp_3386 h_step_hyp_58000 h_step_hyp_28930 h_step_hyp_58392 h_le_hyp_11202 (o := (sc.T ^ 6)⁻¹)
    (by rw [h_matrix_det_ne_zero_hyp_8]; exact h_step_hyp_50094)
  rw [hJ', hST] at h_step_hyp_57970
  rw [h_matrix_det_ne_zero_hyp_8, hST] at h_step_hyp_52430
  have hn := CoreArithmeticNs998.sqrt_le_lem_112 hT S.polynomial_rings_lt_lem_40.le h_sum_hyp_216 S.core_arithmetic_lt_lem_244.le h_sum_mem_hyp_134 (div_nonneg polynomial_rings_eq_lem_1442 h_lt_hyp_742.le) hr le_rfl
    (Real.log_natCast_nonneg Q) (by linarith)
  have hn₀ := CoreArithmeticNs998.sqrt_le_lem_112 hT S.polynomial_rings_lt_lem_40.le h_sum_hyp_216 S.core_arithmetic_lt_lem_244.le h_sum_mem_hyp_134 (div_nonneg polynomial_rings_eq_lem_1442 h_lt_hyp_814.le) hr₀ le_rfl
    (Real.log_natCast_nonneg Q₀) (by rw [val_fld_1524] at h_log_le_hyp_1158; linarith)
  have e1 := ConvexMeasureNs1988.convex_measure_eq_lem_4424 (convex_measure_exists_lem_262 J₂ q) _ X hU
  have e2 := ConvexMeasureNs1988.convex_measure_eq_lem_4424 (convex_measure_exists_lem_262 J₂ q) _ X hU₀
  rw [convex_measure_eq_of_zmod_lem_110] at e1 e2
  have h1 := h_step_hyp_57970.trans hn
  have h2 := h_step_hyp_52430.trans hn₀
  rw [← e1] at h1
  rw [← e2] at h2
  have h3 := (dist_triangle_right _ _ _).trans (add_le_add h1 h2)
  have h4 : 3 / (8 * sc.T) + 3 / (8 * sc.T) = 3 / (4 * sc.T) := by
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1388
