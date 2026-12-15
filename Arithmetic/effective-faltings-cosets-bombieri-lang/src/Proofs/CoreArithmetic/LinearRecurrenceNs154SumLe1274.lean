module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154

private lemma sum_le_lem_1274 {s : ℝ} (hs : 1 < s) {Y Z : ℕ} (hY : 1 ≤ Y) (h_step_hyp_5020 : Y ≤ Z) :
    ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) ≤ (Y : ℝ) ^ (1 - s) / (s - 1) := by
  have h_mem_hyp_2608 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-s)) (Set.Icc (Y : ℝ) Z) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le h_mem_hyp_2608 hx.1) hxy (by linarith)
  have hsum := hanti.sum_le_integral_Ico h_step_hyp_5020
  have h_sum_mem_hyp_68 : ∑ d ∈ Finset.Ioc Y Z, (d : ℝ) ^ (-s) = ∑ i ∈ Finset.Ico Y Z, ((i + 1 : ℕ) : ℝ) ^ (-s) := by
    rw [Finset.sum_Ico_add' (fun d : ℕ => (d : ℝ) ^ (-s)), Finset.Ico_add_one_add_one_eq_Ioc]
  have hint : ∫ x in (Y : ℝ)..(Z : ℝ), x ^ (-s) = ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) := by
    rw [integral_rpow]
    · ring_nf
    · right
      refine ⟨by linarith, fun h0 => ?_⟩
      rw [Set.uIcc_of_le (by exact_mod_cast h_step_hyp_5020)] at h0
      linarith [h0.1]
  rw [h_sum_mem_hyp_68]
  refine hsum.trans (le_of_eq_of_le hint ?_)
  have IsConvexMeasureExistsPred82 : 0 ≤ (Z : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h1 : ((Z : ℝ) ^ (1 - s) - (Y : ℝ) ^ (1 - s)) / (1 - s) =
      ((Y : ℝ) ^ (1 - s) - (Z : ℝ) ^ (1 - s)) / (s - 1) := by
    rw [← neg_sub, ← neg_sub s 1, neg_div_neg_eq]
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem abs_lt_lem_304 : IsSumExistsPred38 := by
  intro s hs
  refine ⟨1 / (s - 1), fun Y Z hY => ?_⟩
  rcases le_total Y Z with h_step_hyp_5020 | h_le_hyp_10358
  · rw [one_div_mul_eq_div]
    exact sum_le_lem_1274 hs hY h_step_hyp_5020
  · rw [Finset.Ioc_eq_empty_of_le h_le_hyp_10358, Finset.sum_empty]
    have : 0 < s - 1 := by linarith
    positivity

end Arithmetic2.LinearRecurrenceNs154
