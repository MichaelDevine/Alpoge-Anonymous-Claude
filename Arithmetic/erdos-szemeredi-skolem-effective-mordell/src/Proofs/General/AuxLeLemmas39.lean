import Proofs.General.AuxLemmas198
import Proofs.General.AuxLemmas283
import Proofs.Finset.LogSqrtFinsetLt
import Proofs.General.AuxLeLemmas43
import Proofs.General.AuxLeLemmas38
import Proofs.General.AuxLemmas625
import Proofs.General.AuxLemmas531

namespace aux_sym_5167.aux_sym_6953

open AuxNs6654 in
private theorem aux_le_lem_1378 {r r' : ℕ} (h : r ≤ r') (x : ℕ) : auxDef_13551 r x ≤ auxDef_13551 r' x :=
  ack_mono_left (x + 5) h

open AuxNs6654 in
theorem aux_lem_10286 (hD : auxDef_2011) (hR : auxDef_11032)
    (hP : auxDef_9300) :
    (intermediateFieldNumberFieldFinrankDef_20 fun g n d => ack 40 (g + n + d + 5)) ∧ intermediateFieldNumberFieldFinsetDef_2 ∧
      intermediateFieldNumberFieldFinsetDef := by
  have hN := aux_lem_24661
  have h_step_55136 := (AuxNs4304.computable_le_lem_12).2.2 5 le_rfl
  have h_step_15133 : ∀ g, 4 * AuxNs4304.aux_sym_5756 g ≤ auxDef_13551 4 g := hN.2.2.2.1
  have h_step_9096 : ∀ g, AuxNs4304.auxDef_7943 g ≤ auxDef_13551 10 g := fun g =>
    (h_step_15133 g).trans (aux_le_lem_1378 (by norm_num) g)
  refine ⟨aux_lem_13445 aux_lem_21027 (r := 25)
    aux_sym_5167.AuxNs2305.AuxNs3864.aux_lem_28530
    (aux_lem_32414 AuxNs4304.computable_le_lem_12.1.1 AuxNs4304.computable_le_lem_12.1.2.1
      (B := auxDef_1384) aux_lem_3005
      aux_lt_lem_981
      (aux_lt_lem_41 aux_lem_23386 AuxNs6580.aux_lem_19046)
      AuxNs4304.computable_le_lem_12.1.2.2)
    aux_lem_2232 aux_lt_lem_1204 (fun _ _ hM hd => aux_lem_1341 hM hd)
    AuxNs4304.aux_lem_1173 AuxNs4304.aux_lem_712
    AuxNs4304.aux_lem_2412 AuxNs4304.aux_lem_5514 (by norm_num)
    (fun g n => AuxNs2846.aux_le_lem_3061 (by norm_num) g n)
    (fun g n M d => AuxNs2846.aux_le_lem_1384 (by norm_num) g n M d)
    (fun g => hN.2.2.2.2.2 10 _ _ _ _ (by norm_num) hD hR h_step_9096 g)
    (fun g => (h_step_15133 g).trans (aux_le_lem_1378 (by norm_num) g))
    (fun g => (hR g).trans (aux_le_lem_1378 (by norm_num) g))
    (fun g M => (h_step_55136.2.2.2 g M).trans (ack_mono_left _ (by norm_num)))
    (fun g M => (hP g M).trans (aux_le_lem_1378 (by norm_num) _))
    (fun g M => (hN.2.2.2.2.1 g M).trans ?_), aux_lem_30456, aux_lem_9141⟩
  gcongr
  exact_mod_cast aux_le_lem_1378 (by norm_num) _

theorem aux_lem_783 :
    (AuxNs6654.intermediateFieldNumberFieldFinrankDef_20 fun g n d => ack 40 (g + n + d + 5)) ∧ intermediateFieldNumberFieldFinsetDef_2 ∧
      intermediateFieldNumberFieldFinsetDef :=
  aux_lem_10286 aux_lem_10070 aux_lem_20569 aux_lem_13401

end aux_sym_5167.aux_sym_6953
