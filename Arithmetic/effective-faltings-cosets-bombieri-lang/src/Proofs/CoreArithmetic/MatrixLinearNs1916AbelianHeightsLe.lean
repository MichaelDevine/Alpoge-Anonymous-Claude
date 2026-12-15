module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1916
open Arithmetic2.V.EffectiveForm

private theorem abelian_heights_le_lem_1150 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_step_hyp_55074, hj⟩ := matrix_eq_zero_lem_168
  obtain ⟨-, -, -, hmono, -, -, -, -, h_step_hyp_40984, -⟩ := Arithmetic2.V.EffectiveForm.core_arithmetic_eq_lem_4820 G h_step_hyp_55074
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ jump G b' := h_step_hyp_40984 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem core_arithmetic_le_lem_1294 {G G' G'' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (hJ' : CoreArithmeticNs78 1 G' G'') {g m g₁ d : ℕ}
    (hg₁ : g₁ ≤ (g + 2) ^ (g + 6)) (hm : G^[30] m ≤ G' g₁) : G m ≤ G'' g ∧ G (m + d) ≤ G'' (g + d) := by
  have hG := matrix_eq_zero_lem_168.1
  have hG' := hJ'.1
  have deriv_coeff_nat_deg_le_lem_6 : (g + 2) ^ (g + 6) ≤ G^[4] g := by
    have a3 : g + 6 ≤ G^[3] g := hG.log_le_lem_14 (hG.core_arithmetic_le_lem_262 2 g) (le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g))
    exact hG.artin_galois_le_of_nat_deg_lem (le_trans (by omega) a3) a3
  have h_deriv_mem_hyp_2 : G' g₁ ≤ G'^[2] g :=
    hG'.1 (hg₁.trans (deriv_coeff_nat_deg_le_lem_6.trans (abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 (by norm_num) le_rfl)))
  have h_measurable_hyp_90 : G m ≤ G^[30] m := hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl
  constructor
  · calc G m ≤ G^[30] m := h_measurable_hyp_90
      _ ≤ G' g₁ := hm
      _ ≤ G'^[2] g := h_deriv_mem_hyp_2
      _ ≤ G'' g := abelian_heights_le_lem_1150 hJ' (by norm_num) le_rfl
  · have hm' : m ≤ G'^[2] (g + d) :=
      ((hG.core_arithmetic_le_lem_262 30 m).trans (hm.trans h_deriv_mem_hyp_2)).trans (hG'.core_arithmetic_le_lem_2330 le_rfl (by omega))
    have hd : d ≤ G'^[2] (g + d) := le_trans (by omega) (hG'.core_arithmetic_le_lem_262 2 (g + d))
    have hs : m + d ≤ G'^[3] (g + d) := hG'.log_le_lem_14 hm' hd
    calc G (m + d) ≤ G' (m + d) := abelian_heights_le_lem_1150 (c := 1) matrix_eq_zero_lem_168 (by norm_num) le_rfl
      _ ≤ G' (G'^[3] (g + d)) := hG'.1 hs
      _ = G'^[4] (g + d) := (Function.iterate_succ_apply' G' 3 _).symm
      _ ≤ G'' (g + d) := abelian_heights_le_lem_1150 hJ' (by norm_num) le_rfl

theorem core_arithmetic_le_lem_3598 {a p r g n : ℕ} (h : a + r + p ≤ g) (hn : n ≤ (a + p * ((r + 1) * (r + 1))) * (g + 1) ^ (r + 1)) :
    n + g + (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 6) := by
  have hr : r + 1 ≤ g + 1 := by omega
  have h₁ : a + p * ((r + 1) * (r + 1)) ≤ (g + 2) ^ 3 := by
    have : p * ((r + 1) * (r + 1)) ≤ g * ((g + 1) * (g + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hr hr)
    nlinarith
  have h₂ : (g + 1) ^ (r + 1) ≤ (g + 2) ^ (g + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hr)
  have hX : n ≤ (g + 2) ^ (g + 4) :=
    hn.trans ((Nat.mul_le_mul h₁ h₂).trans (le_of_eq (by rw [← pow_add]; ring_nf)))
  have hg : g ≤ (g + 2) ^ (g + 4) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
  have hY : (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have IsConvexMeasureExistsPred82 : (g + 2) ^ (g + 6) = (g + 2) ^ 2 * (g + 2) ^ (g + 4) := by rw [← pow_add]; ring_nf
  have h₄ : 4 ≤ (g + 2) ^ 2 := by nlinarith
  rw [IsConvexMeasureExistsPred82]
  nlinarith

end Corollaries.LogCotangent.MatrixLinearNs1916
