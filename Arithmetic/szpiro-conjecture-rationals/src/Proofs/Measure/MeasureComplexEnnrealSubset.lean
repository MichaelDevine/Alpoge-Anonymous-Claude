module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem subset_of_complex_lem_8 {U B : Set ℂ} (hU : IsOpen U)
    (aux_sym_8036 : U.Nonempty) (hB : B.Countable) (aux_sym_446 : closure U ⊆ B ∪ U) : Bᶜ ⊆ U := by
  have hconn : IsPreconnected Bᶜ :=
    (hB.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have h_step_31735 : (Bᶜ ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := (hB.dense_compl ℝ).inter_open_nonempty U hU aux_sym_8036
    exact ⟨x, hx.2, hx.1⟩
  refine hconn.subset_of_closure_inter_subset hU h_step_31735 ?_
  rintro x ⟨hxU, hxB⟩
  rcases aux_sym_446 hxU with h | h
  · exact absurd h hxB
  · exact h

end AuxNs3019
