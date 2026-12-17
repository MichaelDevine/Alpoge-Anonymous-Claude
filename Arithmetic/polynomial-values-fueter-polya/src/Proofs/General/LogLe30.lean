module
public import Proofs.Measure.MeasureIntegralComplex16

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxNs3261

open aux_sym_5167.V.aux_sym_7037

namespace AuxNs6359

private theorem aux_le_lem_2123 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)

private theorem aux_le_lem_12 {G : ℕ → ℕ} (hG : aux_sym_8606 G) : id ≤ G := fun b => by
  have := aux_le_lem_2123 hG b
  simp only [id]
  omega

private theorem aux_le_lem_5421 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (aux_le_lem_12 hG) hij b

private theorem aux_le_lem_7678 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) : G (2 * n + 2) ≤ G^[2] n := by
  have h : 2 * n + 2 ≤ G n := by
    refine le_trans ?_ (hG.2 n)
    calc 2 * n + 2 ≤ (n + 2) ^ 2 := by nlinarith
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  simpa [Function.iterate_succ_apply'] using hG.1 h

private theorem aux_le_lem_8167 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n : ℕ) :
    (44 * (n + 1)) ^ 7 ≤ G^[4] n := by
  set d := G^[2] n with hd
  have aux_sym_1538 : n + 2 ≤ d := by
    have h1 := aux_le_lem_2123 hG n
    have h2 : G^[1] n ≤ G^[2] n := aux_le_lem_5421 hG (by norm_num) n
    simp only [Function.iterate_one] at h2
    omega
  have aux_sym_5488 : 256 ≤ d := by
    have h1 : 2 ≤ G n := le_trans (by omega) (aux_le_lem_2123 hG n)
    have h2 : G 2 ≤ G (G n) := hG.1 h1
    have h3 : (2 + 2) ^ (2 + 2) ≤ G 2 := hG.2 2
    simp only [hd, Function.iterate_succ_apply', Function.iterate_zero_apply] at *
    norm_num at h3
    omega
  have aux_sym_7114 : (d + 2) ^ (d + 2) ≤ G^[3] n := by
    rw [Function.iterate_succ_apply']
    exact hG.2 d
  have aux_sym_4030 : G^[3] n ≤ G^[4] n := aux_le_lem_5421 hG (by norm_num) n
  set e := d + 2 with he
  have h_step_54633 : 44 * (n + 1) ≤ e ^ 2 := by nlinarith
  calc (44 * (n + 1)) ^ 7 ≤ (e ^ 2) ^ 7 := Nat.pow_le_pow_left h_step_54633 7
    _ = e ^ 14 := by rw [← pow_mul]
    _ ≤ e ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[4] n := le_trans aux_sym_7114 aux_sym_4030

private theorem aux_le_lem_2545 (n : ℕ) : 28 * (n + 1) / Real.log 2 + 3 ≤ 44 * ((n : ℝ) + 1) := by
  have hl := Real.log_two_gt_d9
  have h_step_17229 : (0 : ℝ) < Real.log 2 := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 28 * ((n : ℝ) + 1) / Real.log 2 ≤ 41 * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ h_step_17229]
    nlinarith
  linarith

private theorem aux_le_lem_6537 {G G' : ℕ → ℕ} (h : Lift G G') (n : ℕ) :
    (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ G' n := by
  have hG := h.1
  set W := G^[4] n with hW
  have hM : G (2 * n + 2) ≤ W := le_trans (aux_le_lem_7678 hG n) (aux_le_lem_5421 hG (by norm_num) n)
  have hK : (44 * (n + 1)) ^ 7 ≤ W := aux_le_lem_8167 hG n
  have h5 : G W = G^[5] n := (Function.iterate_succ_apply' G 4 n).symm
  calc (44 * (n + 1)) ^ 7 * G (2 * n + 2) ≤ W * W := Nat.mul_le_mul hK hM
    _ ≤ (W + 2) ^ 2 := by nlinarith
    _ ≤ (W + 2) ^ (W + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G W := hG.2 W
    _ = G^[5] n := h5
    _ ≤ G^[99] n := aux_le_lem_5421 hG (by norm_num) n
    _ ≤ G' n := h.2 n

end AuxNs6359

theorem aux_decl_725 : AuxNs6359 := by
  intro G G' h n
  have h_step_37854 : (0 : ℝ) ≤ 28 * (n + 1) / Real.log 2 + 3 := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hA := pow_le_pow_left₀ h_step_37854 (AuxNs6359.aux_le_lem_2545 n) 7
  have hN : (((44 * (n + 1)) ^ 7 * G (2 * n + 2) : ℕ) : ℝ) ≤ (G' n : ℝ) := by
    exact_mod_cast AuxNs6359.aux_le_lem_6537 h n
  push_cast at hN
  calc (28 * (n + 1) / Real.log 2 + 3) ^ 7 * (G (2 * n + 2) : ℝ)
      ≤ (44 * ((n : ℝ) + 1)) ^ 7 * (G (2 * n + 2) : ℝ) :=
        mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
    _ ≤ G' n := hN

end aux_sym_5167.AuxNs6785.AuxNs3261
