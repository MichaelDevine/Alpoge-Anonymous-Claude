import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFinPart3
import Proofs.WittSubspace.WittSubspaceNs696FinrankLogEq
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem combinatorics_graph_ne_zero_lem_198 (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : IsSumNeZeroPred34 x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have coeff_ne_zero_of_val_lem : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) coeff_ne_zero_of_val_lem

omit [NumberField K] in
private theorem combinatorics_graph_ne_zero_of_sum_lem_12 (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : IsSumNeZeroPred34 x) (r : Fin (n + 1)) :
    wittSubspaceDef_928 n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : wittSubspaceDef_928 (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [wittSubspaceDef_928, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (combinatorics_graph_ne_zero_lem_198 hn hx 0)
  | succ k =>
    have e : wittSubspaceDef_928 (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [wittSubspaceDef_928, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact combinatorics_graph_ne_zero_lem_198 hn hx _

private theorem combinatorics_graph_eq_lem_5784 :
    IsExpLePred6 (fun r j => ((1 : ℕ) : K) * wittSubspaceDef_928 (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + listHeight (wittSubspaceDef_928 (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold wittSubspaceDef_928
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one

theorem combinatorics_graph_ne_zero_lem_130 : IsWittSubspaceEqPred586 := by
  intro G C₃ C₇ h_step_hyp_44312 hMin hMk h_step_hyp_57458 hSP h_le_hyp_930 hSub n d t hn K _ _ hd x hs h_eq_hyp_8556 hA T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    combinatorics_graph_ne_zero_lem_198 hn h_eq_hyp_8556 (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases witt_subspace_prop_of_finrank_log_lem G C₃ C₇ (fun _ _ _ => 0) h_step_hyp_44312 hMin hMk h_step_hyp_57458 hSP h_le_hyp_930 hn hd
      (wittSubspaceDef_928 n) (fun _ => 1) (fun _ => Nat.one_pos) combinatorics_graph_eq_lem_5784 (fun _ => by simp)
      T h_eq_hyp_2504 IsArtinGaloisExistsPred252 hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (combinatorics_graph_ne_zero_of_sum_lem_12 hn hs h_eq_hyp_8556 r)
  · exact absurd h_eq_hyp_8556 (hSub n K U hU x hs hyU)
  · exact h

end ExplicitBounds.WittSubspaceNs696
