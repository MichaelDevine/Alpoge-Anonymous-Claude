module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem combinatorics_graph_lt_lem_670 (A B : ℤ) : 0 < IsProdLePred24 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

private theorem combinatorics_graph_lt_lem_42 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    0 < wittSubspaceDef_542 f A B := by
  have := combinatorics_graph_lt_lem_670 A B
  unfold wittSubspaceDef_542
  positivity

private theorem combinatorics_graph_iff_lem_170 {d N X : ℝ} (hd : 0 < d) (hN : 0 < N) :
    d ≤ d / N * X ↔ N ≤ X := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hN, mul_le_mul_iff_right₀ hd]

private theorem abs_le_lem_2394 (hB : IsAbsLePred124) (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ)
    (A B : ℤ) : |IsAbsLePred176 f X n A B| ≤ 1 := by
  have hs : |(wittSubspaceDef_884 n A B : ℝ)| ≤ 1 := by exact_mod_cast (hB f n A B).1
  have hi : |wittSubspaceDef_934 (((|wittSubspaceDef_222 A B| : ℤ) : ℝ) ≤ wittSubspaceDef_886 f n A B * X)| ≤ 1 := by
    unfold wittSubspaceDef_934; split_ifs <;> simp
  rw [IsAbsLePred176, abs_mul]
  simpa using mul_le_mul hs hi (abs_nonneg _) zero_le_one

theorem combinatorics_graph_eq_lem_5288 : IsCoreArithmeticEqPred1402 := by
  intro hId h_step_hyp_54932 h_step_hyp_16512 f X Y hY A B hD
  set M := 36 * (wittSubspaceDef_222 A B).natAbs ^ 3
  set T := M.divisors.filter fun n => ¬ n ≤ ⌊Y⌋₊
  have hM : M ≠ 0 := by simp [M, hD]
  have hd : (0 : ℝ) < ((|wittSubspaceDef_222 A B| : ℤ) : ℝ) := by exact_mod_cast abs_pos.2 hD
  have hN : (0 : ℝ) < wittSubspaceDef_542 f A B := by exact_mod_cast combinatorics_graph_lt_lem_42 f A B
  have h_step_hyp_31388 : ∑ n ∈ M.divisors, IsAbsLePred176 f X n A B =
      wittSubspaceDef_934 (IsPrimeDvdPred4 A B ∧ (wittSubspaceDef_542 f A B : ℝ) ≤ X) := by
    refine (hId f A B hD fun v => wittSubspaceDef_934 (((|wittSubspaceDef_222 A B| : ℤ) : ℝ) ≤ v * X)).trans ?_
    rw [combinatorics_graph_iff_lem_170 hd hN]
    by_cases hR : IsPrimeDvdPred4 A B <;> by_cases hX : (wittSubspaceDef_542 f A B : ℝ) ≤ X <;>
      simp [wittSubspaceDef_934, hR, hX]
  have h_step_hyp_56414 : ∑ n ∈ M.divisors.filter (· ≤ ⌊Y⌋₊), IsAbsLePred176 f X n A B =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, IsAbsLePred176 f X n A B := by
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · obtain ⟨hn, h_le_hyp_15186⟩ := Finset.mem_filter.1 hn
      exact Finset.mem_Icc.2 ⟨Nat.pos_of_mem_divisors hn, h_le_hyp_15186⟩
    · obtain ⟨hn1, h_le_hyp_15186⟩ := Finset.mem_Icc.1 hn
      have hs : wittSubspaceDef_884 n A B = 0 := by
        by_contra hs
        exact hn' (Finset.mem_filter.2
          ⟨Nat.mem_divisors.2 ⟨(h_step_hyp_54932 A B hD).1 n hn1 hs, hM⟩, h_le_hyp_15186⟩)
      simp [IsAbsLePred176, hs]
  rw [← h_step_hyp_31388, ← h_step_hyp_56414, ← Finset.sum_filter_add_sum_filter_not M.divisors (· ≤ ⌊Y⌋₊),
    add_sub_cancel_left]
  by_cases htail : IsAbsExistsPred336 f X Y A B
  ·
    have h1 : wittSubspaceDef_934 (IsAbsExistsPred336 f X Y A B) = 1 := by simp [wittSubspaceDef_934, htail]
    rw [h1, one_mul,
      ← Finset.sum_filter_of_ne (p := fun n => wittSubspaceDef_884 n A B ≠ 0) fun n _ h hs => h (by
        simp [IsAbsLePred176, hs])]
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun n _ => abs_le_lem_2394 h_step_hyp_16512 f X n A B).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (T.filter fun n => wittSubspaceDef_884 n A B ≠ 0).card ≤
        (M.divisors.filter fun n => wittSubspaceDef_884 n A B ≠ 0).card :=
      Finset.card_le_card fun n hn => by
        simp only [T, Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1, hn.2⟩
    exact_mod_cast hcard.trans (h_step_hyp_54932 A B hD).2
  ·
    rw [Finset.sum_eq_zero fun n hn => ?_]
    · simp [wittSubspaceDef_934, htail]
    obtain ⟨-, h_le_hyp_15186⟩ := Finset.mem_filter.1 hn
    have h_step_hyp_32994 : Y < n := (Nat.floor_lt (by linarith)).1 (not_le.1 h_le_hyp_15186)
    by_cases hs : wittSubspaceDef_884 n A B = 0
    · simp [IsAbsLePred176, hs]
    · have hle : ¬ ((|wittSubspaceDef_222 A B| : ℤ) : ℝ) ≤ wittSubspaceDef_886 f n A B * X := fun h =>
        htail ⟨hD, n, h_step_hyp_32994, hs, h⟩
      simp only [IsAbsLePred176, wittSubspaceDef_934, hle, ↓reduceIte, mul_zero]

end Corollaries.ConductorCount
