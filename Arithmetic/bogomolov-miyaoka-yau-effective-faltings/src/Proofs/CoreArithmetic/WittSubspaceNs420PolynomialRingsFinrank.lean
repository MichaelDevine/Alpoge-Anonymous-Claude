import Proofs.PolynomialRings.MatrixLinearNs136ArtinGalois50
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section

namespace Arithmetic2.MatrixLinearNs136.WittSubspaceNs420

open Arithmetic2.V.EffectiveForm

theorem polynomial_rings_prop_of_finrank_lem {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    1 ≤ G g ∧ g + 1 ≤ (g + 1) ^ 5 * G g ∧ (g + 1) ^ 3 ≤ (g + 1) ^ 5 * G g ∧
      G ((g + 1) ^ 5 * G g) + 1 ≤ G' g ∧ g * g * G ((g + 1) ^ 5 * G g) ≤ G' g := by
  have h := hL.1
  have val_fld_2938 : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (h.2 g)
  have h_norm_lt_hyp_10 : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have h_step_hyp_20874 : (g + 1) ^ 3 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm : (g + 1) ^ 5 ≤ (g + 1) ^ 5 * G g := Nat.le_mul_of_pos_right _ val_fld_2938
  have h1 : g + 1 ≤ G^[2] g := by have := h.artin_galois_le_lem_3310 2 g; omega
  have h5 : 5 ≤ G^[2] g := le_trans (by norm_num) (h.core_arithmetic_le_lem_2840 g)
  have prop_fld_1748 : (g + 1) ^ 5 ≤ G^[3] g := h.artin_galois_le_of_nat_deg_lem h1 h5
  have h_le_hyp_724 : G g ≤ G^[3] g := h.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl
  have hg' : (g + 1) ^ 5 * G g ≤ G^[4] g := h.tensor_liouville_le_lem_8 prop_fld_1748 h_le_hyp_724
  have h_le_hyp_706 : G ((g + 1) ^ 5 * G g) ≤ G^[5] g := h.abelian_heights_le_lem_2 hg'
  have h_eq_hyp_8490 : 1 ≤ G^[5] g := by have := h.artin_galois_le_lem_3310 5 g; omega
  have matrix_linear_le_lem_250 : G ((g + 1) ^ 5 * G g) + 1 ≤ G^[6] g := h.log_le_lem_14 h_le_hyp_706 h_eq_hyp_8490
  have hgg : g ≤ G^[6] g := h.core_arithmetic_le_lem_262 6 g
  have h_le_hyp_802 : g * g ≤ G^[7] g := h.tensor_liouville_le_lem_8 hgg hgg
  have val_fld_4214 : G ((g + 1) ^ 5 * G g) ≤ G^[7] g := h.up h_le_hyp_706 (by norm_num)
  have hfin : g * g * G ((g + 1) ^ 5 * G g) ≤ G^[8] g := h.tensor_liouville_le_lem_8 h_le_hyp_802 val_fld_4214
  exact ⟨val_fld_2938, h_norm_lt_hyp_10.trans hm, h_step_hyp_20874.trans hm, (h.up matrix_linear_le_lem_250 (by norm_num : 6 ≤ 99)).trans (hL.2 g),
    (h.up hfin (by norm_num : 8 ≤ 99)).trans (hL.2 g)⟩

end Arithmetic2.MatrixLinearNs136.WittSubspaceNs420
