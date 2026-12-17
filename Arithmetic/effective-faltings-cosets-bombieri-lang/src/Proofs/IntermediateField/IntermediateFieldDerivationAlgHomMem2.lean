module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389

theorem mem_of_derivation_lem_15 {E M : Type} [Field E] [Field M] [Algebra E M]
    (D : Derivation E M M) {S : Set M} (hS : ∀ s ∈ S, D s ∈ IntermediateField.adjoin E S) {m : M}
    (hm : m ∈ IntermediateField.adjoin E S) :
    D m ∈ IntermediateField.adjoin E S := by
  induction hm using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => rw [D.map_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx ih =>
    rw [D.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

theorem intermediate_field_derivation_eq_lem {E M : Type} [Field E] [Field M] [Algebra E M]
    (D : Derivation E M M) {S : Set M} (hS : ∀ s ∈ S, D s ∈ IntermediateField.adjoin E S) :
    ∃ D' : Derivation E (IntermediateField.adjoin E S) (IntermediateField.adjoin E S),
      ∀ m, (D' m : M) = D m := by
  refine ⟨Derivation.mk'
    { toFun := fun x => ⟨D x, mem_of_derivation_lem_15 D hS x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp } ?_, fun m => rfl⟩
  intro a b
  ext
  simp [Derivation.leibniz, smul_eq_mul]

theorem eq_of_intermediate_field_derivation_lem_7 {E L : Type} [Field E] [Field L] [Algebra E L]
    {S : Set L} (hS : IntermediateField.adjoin E S = ⊤) {D D' : Derivation E L L}
    (h : ∀ s ∈ S, D s = D' s) : D = D' := by
  ext x
  have hx : x ∈ IntermediateField.adjoin E S := hS ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap y => rw [D.map_algebraMap, D'.map_algebraMap]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | inv y _ hy => rw [D.leibniz_inv, D'.leibniz_inv, hy]
  | mul y z _ _ hy hz => rw [D.leibniz, D'.leibniz, hy, hz]

end AuxNs3019.AuxNs4389
