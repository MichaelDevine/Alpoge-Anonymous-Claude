module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

variable {ι : Type*} [LinearOrder ι]

private lemma card_lt_lem_38 {J : Finset ι} {j : ι} (hj : j ∈ J) (k : ι) :
    ((J.erase j).filter (· < k)).card + (if j < k then 1 else 0) = (J.filter (· < k)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hj, h⟩)
  · rw [Finset.erase_eq_of_notMem (by simp [h]), add_zero]

private lemma card_lt_lem_2 {J : Finset ι} {j k : ι} (hj : j ∈ J) (hk : k ∈ J) (hjk : j ≠ k) :
    (-1 : ℤ) ^ (J.filter (· < j)).card * (-1) ^ ((J.erase j).filter (· < k)).card =
      -((-1) ^ (J.filter (· < k)).card * (-1) ^ ((J.erase k).filter (· < j)).card) := by
  rw [← card_lt_lem_38 hk j, ← card_lt_lem_38 hj k]
  rcases hjk.lt_or_gt with h | h <;> simp [h, h.not_gt, pow_add] <;> ring

theorem combinatorics_graph_ne_lem_20 : PolynomialRingsStruct128 := by
  intro ι _ M _ c
  funext J
  simp only [IsCardSumLtPred, Finset.smul_sum, smul_smul, Pi.zero_apply]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hx
    obtain ⟨hj, hkj, hk⟩ : j ∈ J ∧ k ≠ j ∧ k ∈ J := by simpa using hx
    dsimp only
    rw [card_lt_lem_2 hj hk hkj.symm, neg_smul, Finset.erase_right_comm, neg_add_cancel]
  · rintro ⟨j, k⟩ hx _ h
    obtain ⟨-, hkj, -⟩ : j ∈ J ∧ k ≠ j ∧ k ∈ J := by simpa using hx
    exact hkj (congrArg Sigma.fst h)
  · rintro ⟨j, k⟩ hx
    obtain ⟨hj, hkj, hk⟩ : j ∈ J ∧ k ≠ j ∧ k ∈ J := by simpa using hx
    simpa using ⟨hk, hkj.symm, hj⟩
  · intro _ _
    rfl

end Arithmetic2.AbelianHeights.MatrixLinearNs8
