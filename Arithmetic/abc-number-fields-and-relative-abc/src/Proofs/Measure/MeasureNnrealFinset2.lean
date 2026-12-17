import Proofs.Measure.MeasureZmodExp4

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

theorem aux_lem_23590 : expSumDef_2 := by
  intro σ _ Z z π h Q hQ
  obtain ⟨hl, ht⟩ := h
  unfold AuxNs451
  have hQ' : ∀ α, (1 : ℤ) ≤ (Q α : ℤ) := fun α => by exact_mod_cast hQ α
  refine (AuxNs594.measure_le_lem_12 hl (fun α => (Q α : ℤ)) hQ'
      (Measure.pi fun α => aux_decl_805 (z α))).trans ?_
  refine add_le_add ht ((measure_sum_le_lem z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_))
  split_ifs with h1
  · simp only [h1, Nat.cast_one, eq_of_measure_lem, eq_zero_of_measure_lem_2, le_refl]
  · exact exp_le_lem_286 (z α) (hQ α)

end aux_sym_5167.E.aux_sym_384
