module
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs686
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_le_lem_2908 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {x x' : w.A.M.F} {o : ℝ} (hx : w.ConvexMeasureNs14 x sc.G sc.G o)
    (hx' : w.ConvexMeasureNs14 x' sc.G sc.G o) :
    sc.ω.ConvexMeasureNs2124 (1 / sc.T) fun P =>
      dist (w.A.primeDef_126 P (x ⊞₂ x')) (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P x') ≤ 4 * o + 1 / sc.T := by
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have hu0 : 0 < 1 / sc.T := by positivity
  have hu1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_le_hyp_13692
  set S : ℝ := sc.G + 1 with h_step_hyp_43226
  have hS0 : 0 < S := by linarith
  have hδ : (0 : ℝ) < 1 / sc.T / 32 := by positivity
  have hS : sc.G + 2 * (1 / sc.T / 32) ≤ S := by rw [h_step_hyp_43226]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, h_step_hyp_56812⟩ := w.card_le_lem_90 hx hx' hδ hS hS
  set K : ℝ := 1 / (32 * S * sc.T ^ 2) with h_step_hyp_26958
  have hK : 0 < K := by positivity
  have h_step_hyp_34028 : (sc.G + sc.G + 2000 * S * (2 * S / (1 / sc.T / 32))) / (K * sc.ω.Λ) ≤ 1 / sc.T := by
    have h_log_eq_hyp_4 : 2 * S / (1 / sc.T / 32) = 64 * S * sc.T := by field_simp; ring
    have hΛ : sc.G ^ 20 * sc.T ^ 20 ≤ sc.ω.Λ := by
      have h1 : sc.G * sc.T ≤ sc.G / sc.e := by
        have := div_le_div_of_nonneg_left h_ne_zero_hyp_1506.le sc.polynomial_rings_lt_lem_40 sc.tot_deg_le_lem_36
        have h2 : sc.G / (1 / sc.T) = sc.G * sc.T := by field_simp
        linarith
      have h3 := pow_le_pow_left₀ (by positivity) h1 20
      rw [mul_pow] at h3
      exact h3.trans sc.prop_fld_1558
    have hS2 : S ≤ 2 * sc.G := by rw [h_step_hyp_43226]; linarith
    have h_le_hyp_11698 : S ^ 2 ≤ (2 * sc.G) ^ 2 := pow_le_pow_left₀ hS0.le hS2 2
    have val_fld_4290 : 2 * sc.G ≤ sc.G ^ 3 := by nlinarith
    have hA : 2 * sc.G + 128000 * S ^ 2 * sc.T ≤ 600000 * sc.G ^ 3 := by
      have : S ^ 2 * sc.T ≤ (2 * sc.G) ^ 2 * sc.G := mul_le_mul h_le_hyp_11698 h_step_hyp_47444 val_fld_2864.le (by positivity)
      nlinarith
    have val_fld_5644 : sc.T ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 3
    have hB : 32 * S * sc.T ^ 3 ≤ 64 * sc.G ^ 4 := by
      have : S * sc.T ^ 3 ≤ (2 * sc.G) * sc.G ^ 3 := mul_le_mul hS2 val_fld_5644 (by positivity) (by positivity)
      nlinarith
    have hC : (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) ≤ 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) :=
      mul_le_mul hA hB (by positivity) (by positivity)
    have h_le_hyp_12564 : (100 : ℝ) ^ 13 ≤ sc.G ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
    have h_le_hyp_12366 : (1 : ℝ) ≤ sc.T ^ 20 := one_le_pow₀ (by linarith)
    have hD : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) ≤ sc.G ^ 20 * sc.T ^ 20 := by
      have e1 : 600000 * sc.G ^ 3 * (64 * sc.G ^ 4) = 38400000 * sc.G ^ 7 := by ring
      have e2 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
      have val_fld_4214 : 0 < sc.G ^ 7 := by positivity
      have h4 : 38400000 * sc.G ^ 7 ≤ sc.G ^ 13 * sc.G ^ 7 := by nlinarith
      have h5 : sc.G ^ 20 ≤ sc.G ^ 20 * sc.T ^ 20 := le_mul_of_one_le_right (by positivity) h_le_hyp_12366
      rw [e1]; rw [e2] at h5 ⊢; linarith
    rw [h_log_eq_hyp_4, div_le_div_iff₀ (mul_pos hK sc.ω.val_fld_550) val_fld_2864, one_mul, h_step_hyp_26958, one_div_mul_eq_div,
      le_div_iff₀ (by positivity)]
    have matrix_linear_eq_lem_9940 : (sc.G + sc.G + 2000 * S * (64 * S * sc.T)) * sc.T * (32 * S * sc.T ^ 2) =
        (2 * sc.G + 128000 * S ^ 2 * sc.T) * (32 * S * sc.T ^ 3) := by ring
    rw [matrix_linear_eq_lem_9940]; linarith
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (h_step_hyp_56812 sc.ω K hK) h_step_hyp_34028 ?_
  rintro P - ⟨h1, -⟩
  have hsq : 8 * S * K = (1 / sc.T / 2) ^ 2 := by rw [h_step_hyp_26958]; field_simp; ring
  rw [hsq] at h1
  have h_eq_hyp_8490 : dist (w.A.primeDef_126 P (y ⊞₂ z)) (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) ≤ 1 / sc.T / 2 :=
    (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h1
  have a1 := w.core_arithmetic_le_of_prime_lem_46 P (x ⊞₂ x') (y ⊞₂ z)
  have a2 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 x x' y z
  have a3 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) (w.A.primeDef_126 P x) (w.A.primeDef_126 P x')
  have polynomial_rings_le_lem_1128 := w.core_arithmetic_le_of_prime_lem_46 P y x
  have polynomial_rings_le_lem_1056 := w.core_arithmetic_le_of_prime_lem_46 P z x'
  have t := dist_triangle4 (w.A.primeDef_126 P (x ⊞₂ x')) (w.A.primeDef_126 P (y ⊞₂ z))
    (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) (w.A.primeDef_126 P x ⊞₂ w.A.primeDef_126 P x')
  rw [dist_comm x y, dist_comm x' z] at a2
  linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs686
