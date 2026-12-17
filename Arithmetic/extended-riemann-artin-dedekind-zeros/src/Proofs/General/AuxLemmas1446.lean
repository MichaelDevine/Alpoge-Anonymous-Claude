module
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4729
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_lem_5659 {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    (X : ∀ γ, aux_sym_1797 → Γ γ) (hX : AuxNs2909 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) : AuxNs2909 (aux_sym_352 (X x) (X y)) := by
  let y' : {j // j ≠ x} := ⟨y, hxy.symm⟩
  let e : (∀ γ, Γ γ) ≃ (Γ x × Γ y) × ∀ j : {k : {j // j ≠ x} // k ≠ y'}, Γ j :=
    ((Equiv.piSplitAt x Γ).trans
      ((Equiv.refl (Γ x)).prodCongr (Equiv.piSplitAt y' fun j : {j // j ≠ x} => Γ j))).trans
      (Equiv.prodAssoc _ _ _).symm
  have h := aux_sym_1069.aux_lem_17925 hX e
  exact aux_sym_1069.aux_sym_9113 (E' := fun o => (e fun γ => X γ o).2) h

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4729
