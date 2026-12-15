module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CombinatoricsGraphNs790

private theorem combinatorics_graph_exists_lem_494 {e d k : ℕ} (hk : 2 ≤ k) (he : e ∣ d) : (e : ℤ) ^ 2 ∣ (d : ℤ) ^ k :=
  (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr he) 2).trans (pow_dvd_pow _ hk)

private theorem combinatorics_graph_exists_lem_298 (hD : IsLinearRecurrenceExistsPred36) (f : ℤ[X]) {k Y X m d : ℕ} (hk : 2 ≤ k) (hY : 1 ≤ Y)
    (h_eq_hyp_2828 : m ≤ X) (hf : f.eval ((m : ℕ) : ℤ) ≠ 0) (h_tot_deg_le_hyp_96 : Y < d) (hd : Squarefree d)
    (hdvd : (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)) :
    IsPrimeExistsPred164 f m ∨ ∃ e ∈ Finset.Ioc Y (Y * Nat.sqrt X), Squarefree e ∧ (e : ℤ) ^ 2 ∣ f.eval ((m : ℕ) : ℤ) := by
  by_cases h_eq_hyp_6070 : ∃ p ∈ d.primeFactors, Nat.sqrt X < p
  · obtain ⟨p, hp, hpX⟩ := h_eq_hyp_6070
    refine Or.inl ⟨hf, p, Nat.prime_of_mem_primeFactors hp, ?_, ?_⟩
    · exact lt_of_le_of_lt h_eq_hyp_2828 (Nat.sqrt_lt'.mp hpX)
    · exact (combinatorics_graph_exists_lem_494 hk (Nat.dvd_of_mem_primeFactors hp)).trans hdvd
  · push Not at h_eq_hyp_6070
    obtain ⟨e, hed, h_diff_on_diff_hyp_14, h_le_hyp_1658⟩ := hD d Y (Nat.sqrt X) hY h_tot_deg_le_hyp_96 h_eq_hyp_6070
    exact Or.inr ⟨e, Finset.mem_Ioc.mpr ⟨h_diff_on_diff_hyp_14, h_le_hyp_1658⟩, hd.squarefree_of_dvd hed, (combinatorics_graph_exists_lem_494 hk hed).trans hdvd⟩

end CombinatoricsGraphNs790

open CombinatoricsGraphNs790 in
theorem combinatorics_graph_eq_lem_6078 (hD : IsLinearRecurrenceExistsPred36) : CombinatoricsGraphNs790 := by
  classical
  intro f k Y X hk hY
  set T := (Finset.Ioc Y (Y * Nat.sqrt X)).filter Squarefree with hT
  have hsub : {m ∈ Finset.Icc 1 X | f.eval ((m : ℕ) : ℤ) ≠ 0 ∧
        ∃ d : ℕ, Y < d ∧ Squarefree d ∧ (d : ℤ) ^ k ∣ f.eval ((m : ℕ) : ℤ)} ⊆
      {m ∈ Finset.Icc 1 X | IsPrimeExistsPred164 f m} ∪
        T.biUnion fun e => {m ∈ Finset.Icc 1 X | ((e ^ 2 : ℕ) : ℤ) ∣ f.eval ((m : ℕ) : ℤ)} := by
    intro m hm
    obtain ⟨h_ne_zero_hyp_884, hf, d, h_tot_deg_le_hyp_96, hd, hdvd⟩ := Finset.mem_filter.mp hm
    rcases combinatorics_graph_exists_lem_298 hD f hk hY (Finset.mem_Icc.mp h_ne_zero_hyp_884).2 hf h_tot_deg_le_hyp_96 hd hdvd with hb | ⟨e, he, hsq, log_height_le_lem_26⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h_ne_zero_hyp_884, hb⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hsq⟩, ?_⟩)
      exact Finset.mem_filter.mpr ⟨h_ne_zero_hyp_884, by push_cast; exact log_height_le_lem_26⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine add_le_add le_rfl ((Finset.card_biUnion_le).trans ?_)
  rfl

end Arithmetic2.LinearRecurrenceNs154
