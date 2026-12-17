module
public import Proofs.Measure.MeasureIntegralComplex15

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs4048
open UnitAddTorus MeasureTheory aux_sym_5167.AuxNs6785.aux_sym_5642

namespace AuxNs5768

theorem card_eq_lem_51 (d n : ℕ) : complexNormSumDef_2 d n (fun _ => 1) = (finsetDef_77 d n).card := by
  simp [complexNormSumDef_2]

theorem aux_le_lem_7436 {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : complexDef_512 K)
    (hS : AuxNs2656) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ((finsetDef_77 4 n).card : ℝ) ^ 2 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := hS n hn
  have h2 := hE ε hε n (fun _ => 1) hn
  rw [card_eq_lem_51] at h2
  set N : ℝ := ((finsetDef_77 4 n).card : ℝ)
  have hrhs : 0 ≤ 625 * K ε * (n : ℝ) ^ (2 + ε) :=
    mul_nonneg (mul_nonneg (by norm_num) (hK ε hε)) (Real.rpow_nonneg hnpos.le _)
  have hsplit : (n : ℝ) ^ (2 + ε) = (n : ℝ) ^ 2 * (n : ℝ) ^ ε := by
    rw [Real.rpow_add hnpos, Real.rpow_two]
  rcases (sq_nonneg N).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hrhs
  · have h3 : N ^ 2 * N ^ 2 ≤ N ^ 2 * (625 * K ε * (n : ℝ) ^ (2 + ε)) := by
      have h4 : (625 : ℝ) * (n : ℝ) ^ 2 * aux_sym_1195 4 n (fun _ => 1) ≤
          625 * (n : ℝ) ^ 2 * (K ε * (n : ℝ) ^ ε * N ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      calc N ^ 2 * N ^ 2 = N ^ 4 := by ring
        _ ≤ _ := h1.trans h4
        _ = _ := by rw [hsplit]; ring
    exact le_of_mul_le_mul_left h3 hpos

theorem integral_norm_le_of_complex_lem_5 {K : ℝ → ℝ} (hE : complexDef_512 K) (h4 : AuxNs1414) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 1 ≤ n) (a : (Fin 4 → ℤ) → ℂ) :
    ∫ t, ‖sumDef_82 4 n a t‖ ^ (4 : ℝ) ≤ K ε * (n : ℝ) ^ ε * complexNormSumDef_2 4 n a ^ 2 := by
  have h : (fun t => ‖sumDef_82 4 n a t‖ ^ (4 : ℝ)) = fun t => ‖sumDef_82 4 n a t‖ ^ (4 : ℕ) := by
    funext t
    exact_mod_cast Real.rpow_natCast ‖sumDef_82 4 n a t‖ 4
  rw [h]
  exact (h4 4 n a).trans (hE ε hε n a hn)

theorem aux_le_lem_7735 {K : ℝ → ℝ} (hK : ∀ ε > (0 : ℝ), 0 ≤ K ε) (hE : complexDef_512 K)
    (hS : AuxNs2656) {p : ℝ} (hp : 4 ≤ p) {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (a : (Fin 4 → ℤ) → ℂ) :
    (((finsetDef_77 4 n).card : ℝ) * complexNormSumDef_2 4 n a) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
        complexNormSumDef_2 4 n a ^ ((p - 4) / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (finsetDef_77 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ complexNormSumDef_2 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq : 0 ≤ (p - 4) / 4 := by linarith
  have hcard : ((finsetDef_77 4 n).card : ℝ) ^ ((p - 4) / 2) ≤
      (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) := by
    have hsq : ((finsetDef_77 4 n).card : ℝ) ^ ((p - 4) / 2) =
        (((finsetDef_77 4 n).card : ℝ) ^ 2) ^ ((p - 4) / 4) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hN]
      congr 1; ring
    rw [hsq, Real.rpow_mul hnpos.le, ← Real.mul_rpow (mul_nonneg (by norm_num) (hK ε hε))
      (Real.rpow_nonneg hnpos.le _)]
    exact Real.rpow_le_rpow (sq_nonneg _) (aux_le_lem_7436 hK hE hS hε hn) hq
  rw [Real.mul_rpow hN hm]
  exact mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hm _)

end AuxNs5768

open AuxNs5768 in
theorem aux_lem_32544 (h4 : AuxNs1414) (hS : AuxNs2656) (hP : AuxNs1959) : AuxNs5768 := by
  intro K hK hE p hp ε hε n a hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hN : (0 : ℝ) ≤ (finsetDef_77 4 n).card := Nat.cast_nonneg _
  have hm : 0 ≤ complexNormSumDef_2 4 n a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_step_43112 := hK ε hε
  have aux_sym_5952 : 0 ≤ K ε * (n : ℝ) ^ ε * complexNormSumDef_2 4 n a ^ 2 :=
    mul_nonneg (mul_nonneg h_step_43112 (Real.rpow_nonneg hnpos.le _)) (sq_nonneg _)
  have h_step_46552 : (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε =
      (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  have h_step_29377 : complexNormSumDef_2 4 n a ^ ((p - 4) / 2) * complexNormSumDef_2 4 n a ^ 2 = complexNormSumDef_2 4 n a ^ (p / 2) := by
    rw [← Real.rpow_two, ← Real.rpow_add' hm (by linarith)]; congr 1; ring
  calc ∫ t, ‖sumDef_82 4 n a t‖ ^ p
      ≤ (((finsetDef_77 4 n).card : ℝ) * complexNormSumDef_2 4 n a) ^ ((p - 4) / 2) *
          ∫ t, ‖sumDef_82 4 n a t‖ ^ (4 : ℝ) := hP p hp 4 n a
    _ ≤ (((finsetDef_77 4 n).card : ℝ) * complexNormSumDef_2 4 n a) ^ ((p - 4) / 2) *
          (K ε * (n : ℝ) ^ ε * complexNormSumDef_2 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_left (integral_norm_le_of_complex_lem_5 hE h4 hε hn a)
          (Real.rpow_nonneg (mul_nonneg hN hm) _)
    _ ≤ (625 * K ε) ^ ((p - 4) / 4) * (n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) *
          complexNormSumDef_2 4 n a ^ ((p - 4) / 2) * (K ε * (n : ℝ) ^ ε * complexNormSumDef_2 4 n a ^ 2) :=
        mul_le_mul_of_nonneg_right (aux_le_lem_7735 hK hE hS hp hε hn a) aux_sym_5952
    _ = (625 * K ε) ^ ((p - 4) / 4) * K ε *
          ((n : ℝ) ^ ((2 + ε) * ((p - 4) / 4)) * (n : ℝ) ^ ε) *
          (complexNormSumDef_2 4 n a ^ ((p - 4) / 2) * complexNormSumDef_2 4 n a ^ 2) := by ring
    _ = _ := by rw [h_step_46552, h_step_29377]

end aux_sym_5167.AuxNs6785.AuxNs4048
