import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace15
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.NumberField.NumberFieldPlaceIdeal14

namespace AuxNs288.AuxNs3937.AuxNs1215

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem ideal_lt_lem_10 :
    ∃ m : ℕ, 0 < m ∧ ∀ p : Ideal (𝓞 K), p ≠ ⊥ → ∃ x : 𝓞 K, Ideal.span {x} = p ^ m := by
  classical
  refine ⟨Fintype.card (ClassGroup (𝓞 K)), Fintype.card_pos, fun p hp => ?_⟩
  have hp0 : p ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hp
  have aux_sym_6094 : p ^ Fintype.card (ClassGroup (𝓞 K)) ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hp0 _
  have h1 : ClassGroup.mk0 ⟨p ^ Fintype.card (ClassGroup (𝓞 K)), aux_sym_6094⟩ = 1 := by
    have e : (⟨p ^ Fintype.card (ClassGroup (𝓞 K)), aux_sym_6094⟩ : nonZeroDivisors (Ideal (𝓞 K))) =
        (⟨p, hp0⟩ : nonZeroDivisors (Ideal (𝓞 K))) ^ Fintype.card (ClassGroup (𝓞 K)) := rfl
    rw [e, map_pow]
    exact pow_card_eq_one
  have h_step_16802 := (ClassGroup.mk0_eq_one_iff aux_sym_6094).mp h1
  exact ⟨Submodule.IsPrincipal.generator _, Ideal.span_singleton_generator _⟩

end

end AuxNs288.AuxNs3937.AuxNs1215
