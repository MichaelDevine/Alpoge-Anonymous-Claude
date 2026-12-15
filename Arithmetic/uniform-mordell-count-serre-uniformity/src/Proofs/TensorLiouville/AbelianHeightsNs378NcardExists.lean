module

public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists

@[expose] public section

namespace Corollaries.AbelianHeightsNs378

open Corollaries.WittSubspaceNs402

variable {S T : Set (EuclideanSpace ℝ (Fin 2))}

private lemma ncard_exists_lem {k : ℕ∞} (hTS : T ⊆ S) (h : k < T.encard) :
    ∃ U ⊆ S, U ⊆ T ∧ U.encard = k + 1 := by
  obtain ⟨U, hUT, hU⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt h)
  exact ⟨U, hUT.trans hTS, hUT, hU⟩

private lemma ncard_le_lem_96 (hTS : T ⊆ S)
    (h_step_hyp_45128 : ∀ U ⊆ S, U.encard = 3 → ¬ Collinear ℝ U) (hT : Collinear ℝ T) : T.encard ≤ 2 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := ncard_exists_lem hTS h
  exact h_step_hyp_45128 U hUS hU (hT.subset hUT)

private lemma ncard_le_lem_66 (hTS : T ⊆ S)
    (h_step_hyp_41202 : ∀ U ⊆ S, U.encard = 4 → ¬ EuclideanGeometry.Cospherical U)
    (hT : EuclideanGeometry.Cospherical T) : T.encard ≤ 3 := by
  by_contra! h
  obtain ⟨U, hUS, hUT, hU⟩ := ncard_exists_lem hTS h
  exact h_step_hyp_41202 U hUS hU (hT.subset hUT)

theorem ncard_abs_eq_lem_4 : IsPolynomialRingsLePred74 := by
  intro N hN S hS h_step_hyp_45128 h_step_hyp_41202
  rcases le_or_gt S.encard N with h | h
  · exact h.trans (by exact_mod_cast Nat.le_add_right N 7)
  obtain ⟨T, hTS, hdiff, hT⟩ := hN S hS h
  have val_fld_5644 : T.encard ≤ 3 := hT.elim
    (fun hc ↦ (ncard_le_lem_96 hTS h_step_hyp_45128 hc).trans (by norm_num))
    (ncard_le_lem_66 hTS h_step_hyp_41202)
  calc S.encard = (S \ T).encard + T.encard := (Set.encard_sdiff_add_encard_of_subset hTS).symm
    _ ≤ 4 + 3 := add_le_add hdiff val_fld_5644
    _ = (7 : ℕ) := by norm_num
    _ ≤ (N + 7 : ℕ) := by exact_mod_cast Nat.le_add_left 7 N

end Corollaries.AbelianHeightsNs378
