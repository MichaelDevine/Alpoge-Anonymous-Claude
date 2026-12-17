module
public import Proofs.MvPolynomial.MvpolyPolyFinset24

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs3840
open MvPolynomial aux_sym_5167.AuxNs288.AuxNs4518

private lemma aux_subset_lem_28 {q α : ℝ} (hq : 0 < q) (h_step_42051 : q ≤ α) : auxDef_2651 q ⊆ auxDef_2651 α := by
  rintro z ⟨h0, h1⟩
  have h_step_51736 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right h_step_42051 hx)⟩

private lemma aux_lem_22451 (hT : auxDef_9652) (hF : auxDef_12867) {f : aux_sym_3199} {α : ℝ} (hp : auxDef_10427 f α) :
    ¬ AuxNs397 f := by
  intro ht
  obtain ⟨n, hn⟩ := hF f (hT f ht)
  obtain ⟨z, -, hz⟩ := hp.2.surjOn ⟨n, rfl⟩
  exact hn ⟨z, hz⟩

private lemma of_mvpoly_lem_83 (hR : mvpolyDef_169) (hC : auxDef_12494) (hT : auxDef_9652) (hF : auxDef_12867)
    {f : aux_sym_3199} {α : ℝ} (hp : auxDef_10427 f α) (hd : 3 ≤ f.totalDegree) {q : ℚ} (hq : 0 < q) (h_step_42051 : (q : ℝ) ≤ α) :
    auxDef_10555 f (auxDef_2651 q) := by
  have hsub := aux_subset_lem_28 (by exact_mod_cast hq) h_step_42051
  rcases hR f q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC f _ h (hp.2.injOn.mono fun z hz => hsub hz)).elim
  · exact absurd h (aux_lem_22451 hT hF hp)
  · refine absurd ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩ hb
    obtain ⟨n, hn⟩ := hp.2.mapsTo (hsub hz)
    rw [← hn]
    exact Nat.cast_nonneg n

theorem aux_sym_1339 : auxDef_11412 := by
  intro hL hR hY hC hT hF f α hp hd
  have hα := hp.1
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ :=
      (hY f α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right (aux_lem_22451 hT hF hp)
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans aux_sym_1386
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right aux_sym_1386 hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _
      (of_mvpoly_lem_83 hR hC hT hF hp hd (by exact_mod_cast hq) aux_sym_5010.le)
      ((hL f).2.1 _ _ hs ((hL f).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have h_step_51736 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have aux_sym_7858 : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact of_mvpoly_lem_83 hR hC hT hF hp hd (by exact_mod_cast hα) le_rfl

end aux_sym_5167.AuxNs288.AuxNs3840
