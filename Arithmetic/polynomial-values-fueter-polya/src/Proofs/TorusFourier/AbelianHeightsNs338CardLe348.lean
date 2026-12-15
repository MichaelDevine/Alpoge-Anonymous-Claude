module
public import Proofs.TorusFourier.AbelianHeightsNs338MultiTorusFourier

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
open UnitAddTorus MeasureTheory Arithmetic2.TorusFourierNs28.CoreArithmeticNs2110

namespace TorusFourierNs24

theorem card_le_lem_348 (d n : ℕ) : normSumDef_2 d n (fun _ => 1) = (coreArithmeticDef_496 d n).card := by
  simp [normSumDef_2]

theorem card_le_lem_866 {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : IsCoreArithmeticLePred404 K)
    (hS : CoreArithmeticNs1534) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ((coreArithmeticDef_496 4 n).card : ℝ) ^ 2 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hS n hn
  have h2 := hE ε hε n (fun _ => 1) hn
  rw [card_le_lem_348] at h2
  set N : ℝ := ((coreArithmeticDef_496 4 n).card : ℝ)
  have hrhs : 0 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) :=
    mul_nonneg (mul_nonneg (by norm_num) (hK ε hε)) (Real.rpow_nonneg hnpos.le _)
  have hsplit : (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hnpos, Real.rpow_two]
  rcases (sq_nonneg N).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hrhs
  · have h3 : N ^ 2 * N ^ 2 ≤ N ^ 2 * (625 * K ε * (n : ℝ) ^ (2 + ε)) := by
      have h4 : (625 : ℝ) * (n : ℝ) ^ 2 * derivIntegralDef 4 n (fun _ => 1) ≤
          625 * (n : ℝ) ^ 2 * (K ε * (n : ℝ) ^ ε * N ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc N ^ 2 * N ^ 2 = N ^ 4 := by ring
        _ ≤ _ := h1.trans h4
        _ = _ := by rw [hsplit]; ring
    exact le_of_mul_le_mul_left h3 hpos

theorem norm_integral_le_lem_2 {K : ℝ → ℝ} (hE : IsCoreArithmeticLePred404 K) (h4 : TorusFourierNs8) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) (a : (Fin 4 → ℤ) → ℂ) :
    ∫ t, ‖multiTorusFourierSum 4 n a t‖ ^ (4 : ℝ) ≤ K ε * (n : ℝ) ^ ε * normSumDef_2 4 n a ^ 2 := by
  have h : (fun t => ‖multiTorusFourierSum 4 n a t‖ ^ (4 : ℝ)) = fun t => ‖multiTorusFourierSum 4 n a t‖ ^ (4 : ℕ) := by
    funext t
    exact_mod_cast Real.rpow_natCast ‖multiTorusFourierSum 4 n a t‖ 4
  rw [h]
  exact (h4 4 n a).trans (hE ε hε n a hn)

theorem matrix_linear_le_lem_1804 {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : IsCoreArithmeticLePred404 K)
    (hS : CoreArithmeticNs1534) {p : ℝ} (hp : 4 ≤ p) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (a : (Fin 4 → ℤ) → ℂ) :
    (((coreArithmeticDef_496 4 n).card : ℝ) * normSumDef_2 4 n a) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
        normSumDef_2 4 n a ^ ((p - 4) / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (coreArithmeticDef_496 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ normSumDef_2 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ (p - 4) / 4 := by linarith
  have hcard : ((coreArithmeticDef_496 4 n).card : ℝ) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) := by
    have hsq : ((coreArithmeticDef_496 4 n).card : ℝ) ^ ((p - 4) / 2) =
        (((coreArithmeticDef_496 4 n).card : ℝ) ^ 2) ^ ((p - 4) / 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hN]
      congr 1; ring
    rw [hsq, Real.rpow_mul hnpos.le, ← Real.mul_rpow (mul_nonneg (by norm_num) (hK ε hε))
      (Real.rpow_nonneg hnpos.le _)]
    exact Real.rpow_le_rpow (sq_nonneg _) (card_le_lem_866 hK hE hS hε hn) hq
  rw [Real.mul_rpow hN hm]
  exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm _)

end TorusFourierNs24

open TorusFourierNs24 in
theorem torus_fourier_lt_lem_2 (h4 : TorusFourierNs8) (hS : CoreArithmeticNs1534) (hP : TorusFourierNs10) : TorusFourierNs24 := by
  intro K hK hE p hp ε hε n a hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (coreArithmeticDef_496 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ normSumDef_2 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_step_hyp_48708 := hK ε hε
  have matrix_eq_zero_lem_168 : 0 ≤ K ε * (n : ℝ) ^ ε * normSumDef_2 4 n a ^ 2 :=
    mul_nonneg (mul_nonneg h_step_hyp_48708 (Real.rpow_nonneg hnpos.le _)) (sq_nonneg _)
  have h_eq_hyp_8112 : (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε =
      (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  have h_step_hyp_33352 : normSumDef_2 4 n a ^ ((p - 4) / 2) * normSumDef_2 4 n a ^ 2 = normSumDef_2 4 n a ^ (p / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add' hm (by linarith)]; congr 1; ring
  calc ∫ t, ‖multiTorusFourierSum 4 n a t‖ ^ p
      ≤ (((coreArithmeticDef_496 4 n).card : ℝ) * normSumDef_2 4 n a) ^ ((p - 4) / 2) *
          ∫ t, ‖multiTorusFourierSum 4 n a t‖ ^ (4 : ℝ) := hP p hp 4 n a
    _ ≤ (((coreArithmeticDef_496 4 n).card : ℝ) * normSumDef_2 4 n a) ^ ((p - 4) / 2) *
          (K ε * (n : ℝ) ^ ε * normSumDef_2 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_integral_le_lem_2 hE h4 hε hn a)
          (Real.rpow_nonneg (mul_nonneg hN hm) _)
    _ ≤ (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
          normSumDef_2 4 n a ^ ((p - 4) / 2) * (K ε * (n : ℝ) ^ ε * normSumDef_2 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_right (matrix_linear_le_lem_1804 hK hE hS hp hε hn a) matrix_eq_zero_lem_168
    _ = (625 * K ε) ^ ((p - 4) / 4) * K ε *
          ((n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε) *
          (normSumDef_2 4 n a ^ ((p - 4) / 2) * normSumDef_2 4 n a ^ 2) := by ring
    _ = _ := by rw [h_eq_hyp_8112, h_step_hyp_33352]

end Arithmetic2.TorusFourierNs28.AbelianHeightsNs338
