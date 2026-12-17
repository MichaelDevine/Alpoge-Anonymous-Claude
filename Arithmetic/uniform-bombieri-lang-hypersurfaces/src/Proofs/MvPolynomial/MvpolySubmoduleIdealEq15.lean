module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial

private theorem ideal_finset_eq_lem_6 {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ T : Finset R, ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set R) :=
  (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian _)

private theorem mvpoly_eq_of_finset_lem_5 {σ : Type*} {P : MvPolynomial σ ℤ → Prop}
    (T : Finset (MvPolynomial σ ℤ)) (hT : ∀ G ∈ T, ∃ e, G.IsHomogeneous e ∧ P G) :
    ∃ (r : ℕ) (g : Fin r → MvPolynomial σ ℤ) (deg : Fin r → ℕ),
      (∀ j, (g j).IsHomogeneous (deg j)) ∧ (∀ j, P (g j)) ∧ Set.range g = (T : Set _) := by
  refine ⟨T.card, fun j => (T.equivFin.symm j : MvPolynomial σ ℤ),
    fun j => Classical.choose (hT _ (T.equivFin.symm j).2),
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).1,
    fun j => (Classical.choose_spec (hT _ (T.equivFin.symm j).2)).2, ?_⟩
  ext G
  constructor
  · rintro ⟨j, rfl⟩
    exact (T.equivFin.symm j).2
  · intro hG
    exact ⟨T.equivFin ⟨G, hG⟩, by simp⟩

theorem aux_lem_3695 : sheafNumberFieldMvpolyDef_2 := by
  intro k _ _ V D θ
  obtain ⟨T, hTS, h_step_26873⟩ := ideal_finset_eq_lem_6
    {G : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ |
      ∃ e, G.IsHomogeneous e ∧ V.sheafMvpolyLocalRingDef θ D G}
  obtain ⟨r, g, deg, hhom, h_step_17180, hrange⟩ :=
    mvpoly_eq_of_finset_lem_5 (P := V.sheafMvpolyLocalRingDef θ D) T fun G hG => hTS hG
  refine ⟨r, g, deg, hhom, h_step_17180, fun G e hG aux_sym_6589 => ?_⟩
  rw [hrange, ← h_step_26873]
  exact Ideal.subset_span ⟨e, hG, aux_sym_6589⟩

end aux_sym_5167.V.aux_sym_956
