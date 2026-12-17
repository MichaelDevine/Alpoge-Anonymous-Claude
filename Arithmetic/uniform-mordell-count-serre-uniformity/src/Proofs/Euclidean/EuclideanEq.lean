module

public import Proofs.NumberField.NumberFieldMvpolyPoly69

@[expose] public section

namespace AuxNs3019.AuxNs4487

open AuxNs3019.AuxNs2440

variable {S T : Set (EuclideanSpace ℝ (Fin 2))}

private lemma aux_eq_lem_6826 {k : ℕ∞} (hTS : T ⊆ S) (h : k < T.encard) :
    ∃ U ⊆ S, U ⊆ T ∧ U.encard = k + 1 := by
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  exact ⟨U, hUT.trans hTS, hUT, hU⟩

private lemma aux_sym_10137 (hTS : T ⊆ S)
    (h_step_39849 : ∀ U ⊆ S, U.encard = 3 → ¬ Collinear ℝ U) (hT : Collinear ℝ T) : T.encard ≤ 2 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := aux_eq_lem_6826 hTS h
  exact h_step_39849 U hUS hU (hT.subset hUT)

private lemma aux_le_lem_6739 (hTS : T ⊆ S)
    (h_step_36366 : ∀ U ⊆ S, U.encard = 4 → ¬ EuclideanGeometry.Cospherical U)
    (hT : EuclideanGeometry.Cospherical T) : T.encard ≤ 3 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := aux_eq_lem_6826 hTS h
  exact h_step_36366 U hUS hU (hT.subset hUT)

theorem aux_lem_16968 : auxDef_5556 := by
  intro N hN S hS h_step_39849 h_step_36366
  rcases le_or_gt S.encard N with h | h
  · exact h.trans (by exact_mod_cast Nat.le_add_right N 7)
  obtain ⟨T, hTS, hdiff, hT⟩ := hN S hS h
  have aux_sym_9278 : T.encard ≤ 3 := hT.elim
    (fun hc ↦ (aux_sym_10137 hTS h_step_39849 hc).trans (by norm_num))
    (aux_le_lem_6739 hTS h_step_36366)
  calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
    _ ≤ 4 + 3 := add_le_add hdiff aux_sym_9278
    _ = (7 : ℕ) := by norm_num
    _ ≤ (N + 7 : ℕ) := by exact_mod_cast Nat.le_add_left 7 N

end AuxNs3019.AuxNs4487
