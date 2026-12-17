module
public import Proofs.WittVector.WittIntermediateFieldKaehler

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open KaehlerDifferential

private def intermediateFieldDef_53 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    Fin g → IntermediateField.adjoin k (Set.range x) :=
  fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩

private lemma intermediate_field_eq_lem_14 {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    IntermediateField.adjoin k (Set.range (intermediateFieldDef_53 (k := k) x)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

private lemma aux_lem_15264 {k K : Type} [Field k] [Field K] [Algebra k K]
    {g : ℕ} {x : Fin g → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent k (intermediateFieldDef_53 (k := k) x) :=
  AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range x)).val hx

theorem aux_lem_10977 : auxDef_4825 := by
  intro hT hS k K _ _ _ g x hx
  obtain ⟨hB, hsep⟩ := hx
  have hE := hT k (IntermediateField.adjoin k (Set.range x)) g (intermediateFieldDef_53 x)
    (aux_lem_15264 hB.1) (intermediate_field_eq_lem_14 x)
  exact hS k (IntermediateField.adjoin k (Set.range x)) K g (intermediateFieldDef_53 x) hE.1 hE.2

end aux_sym_5167.aux_sym_6953
