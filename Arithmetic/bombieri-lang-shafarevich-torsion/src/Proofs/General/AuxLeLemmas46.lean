import Proofs.General.AuxLemmas411
import Proofs.General.AuxLeLemmas21

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6557
open aux_sym_5167.aux_sym_10058.aux_sym_5681

namespace AuxNs1483

theorem aux_le_lem_8026 {G : ℕ → ℕ} (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (g : ℕ) : 16 * (g + 4) ^ 4 ≤ G^[6] g := by
  have hb : g + 4 ≤ G^[4] g := hG.aux_le_lem_9459 4 g
  have hp : (g + 4) ^ 4 ≤ G^[5] g := hG.aux_sym_32 hb (by omega)
  have hc : 16 ≤ G^[5] g := hG.up (i := 2) ((by norm_num : 16 ≤ 1000).trans (hG.aux_le_lem_4309 g)) (by norm_num)
  exact hG.aux_sym_351 hc hp

theorem aux_le_lem_2545 (N k a a' κ E g : ℕ) (h : N + k + a + a' + κ + E ≤ g) :
    (E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (E + 1) * (N + 1) * (κ + 1) * (a' + 1) ≤ (g + 4) * (g + 4) * (g + 4) * (g + 4) := by
    gcongr <;> omega
  have h2 : g + 4 ≤ (g + 4) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 4) * (g + 4) * (g + 4) * (g + 4) = (g + 4) ^ 4 := by ring
  omega

theorem aux_le_lem_68 (N k a a' κ E Γ g : ℕ) (h : N + k + a + a' + κ + E + Γ ≤ g) :
    16 * (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ 16 * (g + 4) ^ 4 := by
  have h1 : (a + a' + κ + E + k + N + Γ + 4) ^ 3 ≤ (g + 4) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : (g + 4) ^ 3 ≤ (g + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

end AuxNs1483

open AuxNs1483 in
theorem aux_lem_19006 : AuxNs1483 := by
  intro h aux_sym_6476 G G' hL N n k a a' κ E hn
  refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a' + 1) + a + k,
    hL.le ((aux_le_lem_2545 N k a a' κ E _ (by omega)).trans (aux_le_lem_8026 hL.1 _)) (by norm_num),
    fun Γ k' hk' => h aux_sym_6476 N n k a a' κ E hn Γ k' ?_⟩
  exact (aux_le_lem_68 N k a a' κ E Γ _ (by omega)).trans
    ((hL.le (aux_le_lem_8026 hL.1 _) (by norm_num)).trans hk')

end aux_sym_5167.AuxNs105.AuxNs6557
