module
public import Proofs.PolynomialRings.SectorPacking

@[expose] public section

namespace Arithmetic2.Deduction.SectorPacking
open MvPolynomial Arithmetic2.Deduction.BinaryValues

private lemma polynomial_rings_le_lem_298 {q α : ℝ} (hq : 0 < q) (h_step_hyp_47564 : q ≤ α) : IsAbsLePred38 q ⊆ IsAbsLePred38 α := by
  rintro z ⟨h0, h1⟩
  have h_deriv_hyp_28 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right h_step_hyp_47564 hx)⟩

private lemma polynomial_rings_not_lem_26 (hT : IsPolynomialRingsEqPred1134) (hF : IsPolynomialRingsExistsPred468) {f : BinaryPolynomial} {α : ℝ} (hp : IsAbsLtPred32 f α) :
    ¬ CoreArithmeticNs198 f := by
  intro ht
  obtain ⟨n, hn⟩ := hF f (hT f ht)
  obtain ⟨z, -, hz⟩ := hp.2.surjOn ⟨n, rfl⟩
  exact hn ⟨z, hz⟩

private lemma polynomial_rings_prop_of_tot_deg_abs_lem (hR : IsTotDegLePred6) (hC : IsAbsMemPred48) (hT : IsPolynomialRingsEqPred1134) (hF : IsPolynomialRingsExistsPred468)
    {f : BinaryPolynomial} {α : ℝ} (hp : IsAbsLtPred32 f α) (hd : 3 ≤ f.totalDegree) {q : ℚ} (hq : 0 < q) (h_step_hyp_47564 : (q : ℝ) ≤ α) :
    IsAbsEqZeroPred28 f (IsAbsLePred38 q) := by
  have hsub := polynomial_rings_le_lem_298 (by exact_mod_cast hq) h_step_hyp_47564
  rcases hR f q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC f _ h (hp.2.injOn.mono fun z hz => hsub hz)).elim
  · exact absurd h (polynomial_rings_not_lem_26 hT hF hp)
  · refine absurd ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩ hb
    obtain ⟨n, hn⟩ := hp.2.mapsTo (hsub hz)
    rw [← hn]
    exact Nat.cast_nonneg n

theorem polynomial_rings_eq_lem_750 : IsPolynomialRingsEqPred1344 := by
  intro hL hR hY hC hT hF f α hp hd
  have hα := hp.1
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ :=
      (hY f α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right (polynomial_rings_not_lem_26 hT hF hp)
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans polynomial_rings_eq_lem_774
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right polynomial_rings_eq_lem_774 hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _
      (polynomial_rings_prop_of_tot_deg_abs_lem hR hC hT hF hp hd (by exact_mod_cast hq) norm_le_lem_540.le)
      ((hL f).2.1 _ _ hs ((hL f).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have h_deriv_hyp_28 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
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
    have matrix_linear_eq_lem_9940 : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact polynomial_rings_prop_of_tot_deg_abs_lem hR hC hT hF hp hd (by exact_mod_cast hα) le_rfl

end Arithmetic2.Deduction.SectorPacking
