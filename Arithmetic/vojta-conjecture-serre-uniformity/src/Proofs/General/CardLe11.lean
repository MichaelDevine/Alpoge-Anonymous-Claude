import Proofs.General.AuxLemmas411
import Proofs.General.AuxLeLemmas21

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6557
open aux_sym_5167.aux_sym_10058.aux_sym_5681

namespace AuxNs1726

private theorem aux_le_lem_7463 {G G' : ℕ → ℕ} (hL : aux_sym_5167.V.aux_sym_7037.Lift G G') (n : ℕ) : 20 * (n + 1) ≤ G' n := by
  have hG := hL.1
  have h₁ : n + 1 ≤ G^[2] n := hG.up (hG.aux_le_lem_9459 1 n) (by norm_num)
  have h₂ : 20 ≤ G^[2] n := le_trans (by norm_num) (hG.aux_le_lem_4309 n)
  exact hL.le (hG.aux_sym_351 h₂ h₁) (by norm_num)

end AuxNs1726

theorem aux_lem_18437 : AuxNs1726 := by
  intro h hd hr G G' hL μ _ _
  refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, h hd hr μ⟩
  exact_mod_cast AuxNs1726.aux_le_lem_7463 hL (Fintype.card μ)

end aux_sym_5167.AuxNs105.AuxNs6557
