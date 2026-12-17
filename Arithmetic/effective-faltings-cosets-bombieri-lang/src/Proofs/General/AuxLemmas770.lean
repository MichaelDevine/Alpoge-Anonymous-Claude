module
public import Proofs.General.AuxLemmas232
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation54
public import Proofs.NumberField.NumberFieldMvpolyFinset14
public import Proofs.NumberField.NumberFieldMvpolyFinrankLe16

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037

namespace AuxNs4257

theorem aux_lem_24040 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (i : ℕ) : Lift (aux_sym_1727^[i] G) (aux_sym_1727^[i + 1] G) := by
  refine ⟨hG.aux_sym_9103 i, fun b => ?_⟩
  have h : (aux_sym_1727^[i] G)^[99] b ≤ aux_sym_1727 (aux_sym_1727^[i] G) b := by
    simpa using (hG.aux_sym_9103 i).aux_sym_1554 (i := 1) (by norm_num) b
  rw [Function.iterate_succ_apply' aux_sym_1727 i G]
  exact h

theorem aux_lem_20715 {G G' : ℕ → ℕ} (hG : aux_sym_8606 G) (i : ℕ) (h : ∀ b, aux_sym_1727^[i + 1] G b ≤ G' b) :
    Lift (aux_sym_1727^[i] G) G' :=
  ⟨hG.aux_sym_9103 i, fun b => ((aux_lem_24040 hG i).2 b).trans (h b)⟩

end AuxNs4257

open AuxNs4257 in
theorem aux_lem_11677 (size : auxDef_10315) (all : auxDef_10162) : AuxNs4257 := by
  intro G hG hC G' hG'
  have hS : ∀ i, AuxNs32.AuxNs263 (aux_sym_1727^[i + 3] G) := fun i =>
    size G hG hC _ fun b => by simpa [Nat.add_comm] using hG.aux_sym_4452 3 i b
  have hQ : numberFieldSumDef_3 (aux_sym_1727^[6] G) := aux_lem_5177 _ _ (aux_lem_24040 hG 5)
  have hR : Field.numberFieldFinsetSumDef_3 (aux_sym_1727^[7] G) :=
    Field.aux_lem_5308 _ _ (aux_lem_24040 hG 6) (hS 3) hQ
  exact aux_sym_8946.aux_lem_8044 _ _ (aux_lem_20715 hG 7 hG') (hS 4) hR (all G hG hC _ fun _ => le_rfl).1

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
