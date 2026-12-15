module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

namespace Corollaries.LogCotangent.CombinatoricsGraphNs182
open Arithmetic2.V.EffectiveForm

def coreArithmeticDef_1096 (N c g : ℕ) : ℕ := N ^ 2 * 2 ^ N * ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ N

theorem abelian_heights_le_lem_248 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {g n m c : ℕ} (hm : m ≤ (g + 1) ^ g)
    (hc : c ≤ ((g + 1) ^ g) ^ 2 * g) :
    (g + 1) ^ g ≤ G' g ∧ m ≤ G' (g + n) ∧ n * m * coreArithmeticDef_1096 (n * m) c g ≤ G' (g + n) := by
  have hG := matrix_eq_zero_lem_168.1
  have hL : Lift G G' := CoreArithmeticNs78.lift (i := 0) matrix_eq_zero_lem_168
  obtain ⟨b, hb⟩ : ∃ b, g + n = b := ⟨_, rfl⟩
  rw [hb]
  have h0 : (g + 1) ^ g ≤ G^[1] g := by
    have a1 : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
    have a2 : (g + 2) ^ g ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact a1.trans (a2.trans (hG.2 g))
  have deriv_coeff_nat_deg_le_lem_6 : (g + 1) ^ g ≤ G^[1] b := h0.trans (hG.core_arithmetic_le_lem_2330 (i := 1) (j := 1) (b := g) (b' := b) le_rfl (by omega))
  have hg1 : g ≤ G^[1] b := (by omega : g ≤ b).trans (hG.core_arithmetic_le_lem_262 1 b)
  have hn1 : n ≤ G^[1] b := (by omega : n ≤ b).trans (hG.core_arithmetic_le_lem_262 1 b)
  have h2 : 2 ≤ G^[1] b := (by omega : 2 ≤ b + 2).trans (hG.witt_subspace_le_lem_236 b)
  have h1 : 1 ≤ G^[1] b := by omega
  have hm1 : m ≤ G^[1] b := hm.trans deriv_coeff_nat_deg_le_lem_6
  have hN : n * m ≤ G^[2] b := hG.tensor_liouville_le_lem_8 hn1 hm1
  have matrix_linear_eq_zero_lem_508 : ((g + 1) ^ g) ^ 2 ≤ G^[2] b := hG.artin_galois_le_of_nat_deg_lem deriv_coeff_nat_deg_le_lem_6 h2
  have hc3 : c ≤ G^[3] b := hc.trans (hG.tensor_liouville_le_lem_8 matrix_linear_eq_zero_lem_508 (hG.up hg1 (by norm_num)))
  have h_eq_hyp_1426 : c + 1 ≤ G^[4] b := hG.log_le_lem_14 hc3 (hG.up h1 (by norm_num))
  have hcg : (c + 1) ^ g ≤ G^[5] b := hG.artin_galois_le_of_nat_deg_lem h_eq_hyp_1426 (hG.up hg1 (by norm_num))
  have hg2 : g + 1 ≤ G^[2] b := hG.log_le_lem_14 hg1 h1
  have h2g : 2 ^ (g + 1) ≤ G^[3] b := hG.core_arithmetic_le_lem_770 hg2
  have h_eq_hyp_5020 : (g + 1) * (c + 1) ^ g ≤ G^[6] b := hG.tensor_liouville_le_lem_8 (hG.up hg2 (by norm_num)) hcg
  have h_step_hyp_7780 : (g + 1) * (c + 1) ^ g * 2 ^ (g + 1) ≤ G^[7] b := hG.tensor_liouville_le_lem_8 h_eq_hyp_5020 (hG.up h2g (by norm_num))
  have hN2 : (n * m) ^ 2 ≤ G^[3] b := hG.artin_galois_le_of_nat_deg_lem hN (hG.up h2 (by norm_num))
  have h_step_hyp_18246 : 2 ^ (n * m) ≤ G^[3] b := hG.core_arithmetic_le_lem_770 hN
  have val_fld_5760 : (n * m) ^ 2 * 2 ^ (n * m) ≤ G^[4] b := hG.tensor_liouville_le_lem_8 hN2 h_step_hyp_18246
  have hBN : ((g + 1) * (c + 1) ^ g * 2 ^ (g + 1)) ^ (n * m) ≤ G^[8] b := hG.artin_galois_le_of_nat_deg_lem h_step_hyp_7780 (hG.up hN (by norm_num))
  have h_step_hyp_9848 : coreArithmeticDef_1096 (n * m) c g ≤ G^[9] b := hG.tensor_liouville_le_lem_8 (hG.up val_fld_5760 (by norm_num)) hBN
  have hT : n * m * coreArithmeticDef_1096 (n * m) c g ≤ G^[10] b := hG.tensor_liouville_le_lem_8 (hG.up hN (by norm_num)) h_step_hyp_9848
  exact ⟨hL.le h0 (by norm_num), hL.le hm1 (by norm_num), hL.le hT (by norm_num)⟩

end Corollaries.LogCotangent.CombinatoricsGraphNs182
