import Proofs.MvPolynomial.MvpolyLaurentLocalRing
import Proofs.NumberField.NumberFieldPlaceLogLe2
import Proofs.General.AuxLemmas700

namespace aux_sym_5167.aux_sym_7962.AuxNs3697
open V V.aux_sym_7037 AuxNs84 AuxNs2938

theorem aux_lem_14239 (aux_sym_9103 : auxDef_7635) (aux_sym_9318 : AuxNs6438) : AuxNs5983 (aux_sym_1727^[13] (ack 4)^[5]) PairHeightWith2 := by
  have h := aux_lem_3093.aux_sym_9103 10
  have height := Cone.aux_lem_21376 AuxNs2938.aux_sym_7389 Cone.aux_sym_7389 aux_lem_3093 Cone.aux_le_lem_9721
    AuxNs1303.aux_lem_10243.1 _ fun _ => le_rfl
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[13] G = f (f (f (f^[10] G))) := fun _ _ => rfl
  rw [three]
  generalize aux_sym_1727^[10] (ack 4)^[5] = G at h height
  exact fun _ le => aux_lem_29115 aux_sym_279.aux_lem_16388 aux_sym_9318
    ⟨h.aux_sym_1727.aux_sym_1727, fun s => (h.aux_sym_1727.aux_sym_1727.aux_sym_1554 (i := 1) (by norm_num) s).trans (le s)⟩ (aux_sym_9103 G h height)

theorem aux_le_lem_1343 (s : ℕ) : aux_sym_1727^[14] (ack 4)^[5] s ≤ ack 19 (s + 5) := by
  rw [Nat.add_comm]
  exact (aux_le_lem_872 (fun _ => le_rfl) 14 s).trans (aux_le_lem_1409 18 5 s)

end aux_sym_5167.aux_sym_7962.AuxNs3697
