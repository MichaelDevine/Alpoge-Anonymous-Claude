import Proofs.IntermediateField.IntermediateFieldRingHomSubgroup
import Proofs.NumberField.NumberFieldValuationPadicLt

namespace AuxNs1944.IntermediateFieldNumberFieldNs22

open NumberField IntermediateField AuxNs5077
variable {p : ℕ} [hp : Fact p.Prime] {e : aux_sym_4014 →+* PadicAlgCl p}

variable (e) in
def aux_sym_7269 : Ideal (𝓞 aux_sym_4014) where
  carrier := {x | ‖e x‖ < 1}
  add_mem' := fun {a b} ha hb => by
    change ‖e ((a + b : 𝓞 aux_sym_4014) : aux_sym_4014)‖ < 1
    push_cast
    rw [map_add]
    exact norm_lt_lem_27 ha hb
  zero_mem' := by simp
  smul_mem' := fun a b hb => by
    change ‖e ((a * b : 𝓞 aux_sym_4014) : aux_sym_4014)‖ < 1
    push_cast
    rw [map_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (aux_sym_3266 e a) (norm_nonneg _) hb

instance : (aux_sym_7269 e).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => ?_, fun {a b} h => ?_⟩
  · have : ‖e ((1 : 𝓞 aux_sym_4014) : aux_sym_4014)‖ < 1 := h
    simp at this
  · have h1 : ‖e ((a * b : 𝓞 aux_sym_4014) : aux_sym_4014)‖ < 1 := h
    push_cast at h1
    rw [map_mul, norm_mul] at h1
    by_contra h2
    have ⟨h3, h4⟩ := not_or.1 h2
    exact absurd h1 (not_lt.2 (one_le_mul_of_one_le_of_one_le (not_lt.1 h3) (not_lt.1 h4)))

end AuxNs1944.IntermediateFieldNumberFieldNs22
