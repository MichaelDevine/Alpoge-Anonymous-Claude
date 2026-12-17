module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation42

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880

namespace AuxNs4624

def aux_sym_391 (K K' : Type) [Field K] [Field K'] [CharZero K'] [Algebra K K'] (u : Derivation ℚ K' K')
    (hK : ∀ f, u (algebraMap K K' f) = 0) : IntermediateField K K' where
  carrier := {a | u a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' f := hK f
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

end AuxNs4624

theorem aux_lem_21839 : AuxNs4624 := by
  intro K K' ι _ _ _ _ x hx u hK hxu
  have hle : IntermediateField.adjoin K (Set.range x) ≤ AuxNs4624.aux_sym_391 K K' u hK := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hxu i
  ext a
  have ha : a ∈ AuxNs4624.aux_sym_391 K K' u hK := hle (hx ▸ IntermediateField.mem_top)
  exact ha

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs5880
