module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236
open Module

theorem intermediate_field_number_field_le_of_poly_lem {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    (F₁ : IntermediateField F E) [NumberField F₁] {ν : Type} [Fintype ν] (e : ν → E) (aux_sym_4684 : ν → ℕ)
    (hd : ∀ l, ∃ p : Polynomial F₁, p ≠ 0 ∧ p.natDegree ≤ aux_sym_4684 l ∧ Polynomial.aeval (e l) p = 0) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F'), F₁ ≤ F' ∧ (∀ l, e l ∈ F') ∧
      finrank F F' ≤ finrank F F₁ * ∏ l, aux_sym_4684 l := by
  classical
  obtain ⟨F'', h_step_43978, he, aux_sym_8921⟩ := AuxNs5908.intermediate_field_number_field_le_of_poly_lem_2 (F := F₁) (E := E) e aux_sym_4684 hd
  have : NumberField F'' := h_step_43978
  let φ : F'' ≃ₐ[F] F''.restrictScalars F :=
    { toFun := fun x => ⟨x, x.2⟩
      invFun := fun x => ⟨x, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have : NumberField (F''.restrictScalars F) := NumberField.of_ringEquiv _ _ φ.toRingEquiv
  refine ⟨F''.restrictScalars F, inferInstance, fun x hx => ?_, he, ?_⟩
  · exact (IntermediateField.mem_restrictScalars F).2 (by simpa using F''.algebraMap_mem ⟨x, hx⟩)
  · have : Module.Free F₁ F'' := Module.Free.of_divisionRing F₁ F''
    rw [← φ.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank F F₁ F'']
    exact Nat.mul_le_mul_left _ aux_sym_8921

end AuxNs3019.AuxNs3294.AuxNs5236
