module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial

private theorem ideal_subset_lem_4 {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : Set R) : ∃ T : Finset R, ↑T ⊆ S ∧ Ideal.span S = Ideal.span (T : Set R) :=
  (Submodule.fg_span_iff_fg_span_finset_subset S).1 (IsNoetherian.noetherian _)

private theorem mvpoly_poly_exists_lem_104 {σ : Type*} {P : MvPolynomial σ ℤ → Prop}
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

theorem matrix_linear_eq_lem_1524 : MvpolyPolyIdealStruct90 := by
  intro k _ _ V D θ
  obtain ⟨T, hTS, h_mem_hyp_2074⟩ := ideal_subset_lem_4
    {G : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ |
      ∃ e, G.IsHomogeneous e ∧ V.IsMvpolyPolyPropPred192 θ D G}
  obtain ⟨r, g, deg, hhom, h_mem_hyp_1406, hrange⟩ :=
    mvpoly_poly_exists_lem_104 (P := V.IsMvpolyPolyPropPred192 θ D) T fun G hG => hTS hG
  refine ⟨r, g, deg, hhom, h_mem_hyp_1406, fun G e hG core_arithmetic_eq_lem_15176 => ?_⟩
  rw [hrange, ← h_mem_hyp_2074]
  exact Ideal.subset_span ⟨e, hG, core_arithmetic_eq_lem_15176⟩

end Arithmetic2.V.SchemeSetting
