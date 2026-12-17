import Proofs.General.AuxLemmas1132
import Proofs.General.AuxLemmas1176
import Proofs.Computability.Computable110
import Proofs.General.AuxLemmas416

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477

namespace AuxNs4462

private lemma aux_le_lem_9736 (k : ℕ) : 32 * (k + 1) ^ 2 ≤ aux_sym_10515 k := by
  unfold aux_sym_10515
  have h : 0 < aux_sym_1105 k := by unfold aux_sym_1105; positivity
  calc 32 * (k + 1) ^ 2 = 32 * (k + 1) ^ 2 * 1 := (mul_one _).symm
    _ ≤ 32 * (k + 1) ^ 2 * (auxDef_4974 k k + aux_decl_541 k + aux_sym_1105 k) := Nat.mul_le_mul_left _ (by omega)

private lemma aux_le_lem_1303 {c d m k : ℕ} (hc : c ≤ k) (hd : d + 1 ≤ k) (hm : m + 1 ≤ k) :
    c * (d + 1) + m + 1 ≤ aux_sym_10515 k := by
  have h1 : c * (d + 1) ≤ k * k := Nat.mul_le_mul hc hd
  have h2 := aux_le_lem_9736 k
  nlinarith

end AuxNs4462

open AuxNs4462 in
theorem aux_lem_18805 : AuxNs4462 := by
  intro B hB d q t hq
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact aux_lem_5833 _ _ _
  obtain ⟨-, h2, -, h4, h5, -, -, -, -⟩ :=
    aux_lem_3891 (AuxNs306.auxDef_10092 q) (auxDef_10095 q t) (aux_sym_4039 q t) d q t hd hq
  have hcard : Fintype.card (AuxNs477.AuxNs4792 (auxDef_4097 q t)) = auxDef_4097 q t ^ 2 + 10 := by simp; ring
  change Fintype.card (AuxNs477.AuxNs4792 (auxDef_4097 q t)) ≤ auxDef_2130 d q t at h2
  change d + 1 ≤ auxDef_2130 d q t at h4
  change auxDef_10095 q t + 1 ≤ auxDef_2130 d q t at h5
  have ha : auxDef_3782 d q t ≤ aux_sym_10515 (auxDef_2130 d q t) := aux_le_lem_1303 (hcard ▸ h2) h4 h5
  have hda : ∀ c : ℕ, c ≤ auxDef_4097 q t ^ 2 + 10 → c * d ≤ auxDef_3782 d q t := fun c hc => by
    unfold auxDef_3782; nlinarith
  refine aux_sym_229 auxDef_4765 aux_lem_26390 aux_sym_9507.aux_lem_28115 aux_lem_3259 (AuxNs306.auxDef_10092 q) (auxDef_10095 q t) (aux_sym_4039 q t) d q t
    _ _ hd hq (AuxNs306.aux_lem_19435 q _) ?_
  change wittNumberFieldMvpolyDef_16 d (AuxNs477.AuxNs4792 (auxDef_4097 q t)) (Fin 5) (auxDef_10095 q t + 1) (d + 1) (auxDef_2130 d q t)
    (B (auxDef_3782 d q t) (aux_sym_10515 (auxDef_2130 d q t)))
    ((B (auxDef_3782 d q t) (aux_sym_10515 (auxDef_2130 d q t)) + 1) * aux_sym_10515 (auxDef_2130 d q t))
  exact aux_lem_2367.2 d _ _ _ _ _ _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact hda _ le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hda 5 (by omega))
      (by rw [Fintype.card_unit]; unfold auxDef_3782; omega) (Nat.succ_pos _)
      (by unfold auxDef_3782; omega) (by unfold auxDef_3782; nlinarith) ha)

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
