import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12

namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_5167.V.aux_sym_7037 (aux_sym_1727)

namespace AuxNs3642

private theorem finset_sum_lem_6 (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_sum_mem_lem_3 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [finset_sum_lem_6]
  exact Computable.nat_rec Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.snd))).to₂

private theorem computable_lem_262 {B : ℕ → ℕ} (hB : Computable B) : Computable (finsetSumDef_54 B) := by
  have aux_sym_1264 : ∀ m, Computable fun k : ℕ => k + m := fun m =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)
  have aux_sym_5406 : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (aux_sym_1264 2) (aux_sym_1264 2)
  exact Primrec.nat_add.to_comp.comp aux_sym_5406 ((computable_sum_mem_lem_3 hB).comp (aux_sym_1264 1))

private theorem computable_lem_488 (aux_sym_5952 : aux_sym_5167.V.aux_sym_7037.computableDef_3) {G : ℕ → ℕ} (hG : Computable G)
    (n : ℕ) : Computable (aux_sym_1727^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact aux_sym_5952 _ ih

end AuxNs3642

open AuxNs3642 in
theorem aux_lem_31623 : AuxNs3642 := fun aux_sym_5952 _ hB =>
  computable_lem_488 aux_sym_5952 (computable_lem_262 hB) 7

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
