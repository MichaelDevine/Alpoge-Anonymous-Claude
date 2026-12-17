import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs2485

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def aux_sym_363 {p : ℕ} (τ : Fin p → K) : IntermediateField L K :=
  (algebraicClosure (IntermediateField.adjoin L (Set.range τ)) K).restrictScalars L

theorem intermediate_field_iff_lem_7 {p : ℕ} (τ : Fin p → K) (x : K) :
    x ∈ aux_sym_363 (L := L) τ ↔ IsAlgebraic (IntermediateField.adjoin L (Set.range τ)) x := by
  rw [aux_sym_363, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem aux_decl_184 {p : ℕ} (τ : Fin p → K) (x : K) (hx : IsAlgebraic (aux_sym_363 (L := L) τ) x) :
    x ∈ aux_sym_363 (L := L) τ := by
  set F' := IntermediateField.adjoin L (Set.range τ)
  have h1 : IsAlgebraic (algebraicClosure F' K) x := hx
  have h2 : x ∈ algebraicClosure (algebraicClosure F' K) K := mem_algebraicClosure_iff.2 h1
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at h2
  obtain ⟨a, rfl⟩ := h2
  exact a.2

theorem aux_mem_lem_1020 {p : ℕ} (τ : Fin p → K) (a : Fin p) : τ a ∈ aux_sym_363 (L := L) τ :=
  (intermediate_field_iff_lem_7 τ _).2 (isAlgebraic_algebraMap (R := IntermediateField.adjoin L (Set.range τ))
    (⟨τ a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ :
      IntermediateField.adjoin L (Set.range τ)))

theorem aux_lem_519 {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent L τ) :
    IsTranscendenceBasis L (fun a => (⟨τ a, aux_mem_lem_1020 τ a⟩ : aux_sym_363 (L := L) τ)) := by
  set E := aux_sym_363 (L := L) τ
  set τ₀ : Fin p → E := fun a => ⟨τ a, aux_mem_lem_1020 τ a⟩
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨AlgebraicIndependent.of_comp E.val hτ, ⟨fun e => ?_⟩⟩
  set Rx := Algebra.adjoin L (Set.range τ₀)
  have aux_sym_5060 : Rx.map E.val = Algebra.adjoin L (Set.range τ) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  let φ : Rx ≃+* Algebra.adjoin L (Set.range τ) :=
    (Rx.equivMapOfInjective E.val Subtype.val_injective).toRingEquiv.trans
      (Subalgebra.equivOfEq _ _ aux_sym_5060).toRingEquiv
  have he : IsAlgebraic (Algebra.adjoin L (Set.range τ)) (E.val e) :=
    (IntermediateField.isAlgebraic_adjoin_iff).1 ((intermediate_field_iff_lem_7 τ _).1 e.2)
  exact (isAlgebraic_ringHom_iff_of_comp_eq φ E.val.toRingHom Subtype.val_injective
    (by ext r; rfl)).1 he

end AuxNs2485

theorem AuxNs2485 : auxDef_3253 := by
  intro h_step_30675 hSub L K _ _ _ _ X Δ p m τ f h_step_23817
  obtain ⟨hτ, hf, -⟩ := h_step_30675 L K X Δ p m τ f h_step_23817
  exact ⟨AuxNs2485.aux_sym_363 τ, fun a => ⟨τ a, AuxNs2485.aux_mem_lem_1020 τ a⟩,
    fun i => ⟨f i, (AuxNs2485.intermediate_field_iff_lem_7 τ _).2 (hf i)⟩, hSub L K _ ⟨X⟩,
    AuxNs2485.aux_decl_184 τ, AuxNs2485.aux_lem_519 τ hτ, fun _ => rfl,
    fun _ => rfl⟩

end aux_sym_5167.AuxNs4562
