module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly64

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs6255

open aux_sym_5167.V

namespace AuxNs3640

variable {L F : Type} [Field L] [Field F] (z : AuxStruct13 L F)

private theorem aux_sym_6400 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [AuxStruct13.val, h]

private theorem aux_lem_530 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hb, aux_sym_6400 z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem aux_lem_585 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z hb, aux_sym_6400 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem aux_eq_lem_77 {a : L} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z (z.A.neg_mem ha), ← map_neg]
  rfl

private theorem aux_sym_290 : z.val 0 = 0 := by
  rw [aux_sym_6400 z z.A.zero_mem, ← map_zero z.φ]
  rfl

private theorem aux_lem_319 : z.val 1 = 1 := by
  rw [aux_sym_6400 z z.A.one_mem, ← map_one z.φ]
  rfl

end AuxNs3640

open AuxNs3640 in
theorem aux_lem_16227 : AuxNs3640 := by
  intro L F M _ _ _ _ N S z hz
  refine ⟨{
    V := fun α ρ l => {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
    mono := fun α ρ ρ' l l' hρ hl a ha => ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
    zero_mem := fun α ρ l => ⟨z.A.zero_mem, by rw [aux_sym_290]; exact S.zero_mem α ρ l⟩
    one_mem := ⟨z.A.one_mem, by rw [aux_lem_319]; exact S.one_mem⟩
    neg_mem := fun α ρ l a ha => ⟨z.A.neg_mem ha.1, by rw [aux_eq_lem_77 z ha.1]; exact S.neg_mem α ρ l _ ha.2⟩
    add_mem := fun α ρ l a b ha hb =>
      ⟨z.A.add_mem ha.1 hb.1, by rw [aux_lem_530 z ha.1 hb.1]; exact S.add_mem α ρ l _ _ ha.2 hb.2⟩
    mul_mem := fun α β ρ ρ' l l' a b ha hb =>
      ⟨z.A.mul_mem ha.1 hb.1, by rw [aux_lem_585 z ha.1 hb.1]; exact S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
    inv_mem := fun j hj => by
      have e : algebraMap ℚ L (j : ℚ)⁻¹ = (j : L)⁻¹ := by simp
      refine ⟨e ▸ (hz j hj).1, ?_⟩
      rw [e, (hz j hj).2]
      simpa using S.inv_mem j hj }, fun α ρ l a => Iff.rfl⟩

end AuxNs3019.AuxNs6255
