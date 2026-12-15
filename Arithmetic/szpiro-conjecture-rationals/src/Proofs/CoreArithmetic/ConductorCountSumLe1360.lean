module

public import Proofs.CoreArithmetic.ConductorCountPrimeIffPred20

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem sum_le_lem_1360 {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ Y ^ 14 :=
  calc ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, Y ^ 13 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (Nat.cast_nonneg m)
          ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le hY)) 13
    _ = ⌊Y⌋₊ * Y ^ 13 := by simp
    _ ≤ Y * Y ^ 13 := by gcongr; exact Nat.floor_le hY
    _ = Y ^ 14 := by ring

open Classical in
private theorem card_sum_mem_lem_46 {α : Type*} (U : Finset α) (P : α → Prop) :
    ∑ q ∈ U, wittSubspaceDef_934 (P q) = ((U.filter P).card : ℝ) := by
  simp [wittSubspaceDef_934, Finset.sum_boole]

theorem core_arithmetic_le_lem_1904 : IsCoreArithmeticEqPred888 := by
  classical
  intro h_step_hyp_50318 h_step_hyp_8074 cardDef_78 h_eq_hyp_5894 C₁ C₂ h_step_hyp_15638 f hf n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  set U : Finset (ℤ × ℤ) := S ∪ (cardDef_78 1 (Y * X) (X ^ 2)).toFinset ∪
    (cardDef_78 (-1) (Y * X) (X ^ 2)).toFinset with hU
  have h_mem_hyp_2680 : ∀ q ∈ U, wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 := by
    intro q hq
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, IsAbsLePred184,
      Set.mem_ofPred_eq] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨⟨-, hD, -⟩, hA⟩ := (hS q).1 hq
      exact ⟨hD, hA⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
  have h_step_hyp_2584 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ∀ q : ℤ × ℤ, wittSubspaceDef_222 q.1 q.2 ≠ 0 →
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 → ((|wittSubspaceDef_222 q.1 q.2| : ℤ) : ℝ) ≤ m * X → q ∈ U := by
    intro m hm q hD hA hle
    have h_witt_hyp_30 : (m : ℝ) ≤ Y :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le (by linarith))
    have hle' : ((|wittSubspaceDef_222 q.1 q.2| : ℤ) : ℝ) ≤ Y * X :=
      hle.trans (mul_le_mul_of_nonneg_right h_witt_hyp_30 (by linarith))
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, IsAbsLePred184, Set.mem_ofPred_eq]
    rcases hD.lt_or_gt with hneg | hpos
    · exact Or.inr ⟨by linarith, by simpa [abs_of_neg hneg] using hle', hA⟩
    · exact Or.inl (Or.inr ⟨by linarith, by simpa [abs_of_pos hpos] using hle', hA⟩)
  have hcard : (S.card : ℝ) =
      ∑ q ∈ U, wittSubspaceDef_934 (IsPrimeDvdPred4 q.1 q.2 ∧ (wittSubspaceDef_542 f q.1 q.2 : ℝ) ≤ X) := by
    rw [card_sum_mem_lem_46]
    congr 2
    ext q
    simp only [Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨⟨hR, -, hN⟩, -⟩ := (hS q).1 hq
      exact ⟨by simp [hU, hq], hR, hN⟩
    · rintro ⟨hq, hR, hN⟩
      exact (hS q).2 ⟨⟨hR, (h_mem_hyp_2680 q hq).1, hN⟩, (h_mem_hyp_2680 q hq).2⟩
  have htail : |∑ q ∈ U, (wittSubspaceDef_934 (IsPrimeDvdPred4 q.1 q.2 ∧
        (wittSubspaceDef_542 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, IsAbsLePred176 f X m q.1 q.2)| ≤
      9 * (coreArithmeticDef_2496 n : ℝ) ^ 2 * wittSubspaceDef_572 C₁ C₂ n *
        X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hW : ∀ q ∈ U, wittSubspaceDef_934 (IsAbsExistsPred336 f X Y q.1 q.2) *
          (9 * 3 ^ (IsProdLePred24 q.1 q.2).primeFactors.card) ≤
        wittSubspaceDef_934 (IsAbsExistsPred336 f X Y q.1 q.2) *
          (9 * ((coreArithmeticDef_2496 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
      intro q _
      unfold wittSubspaceDef_934
      split_ifs with h
      · gcongr
        exact h_eq_hyp_5894 f n X Y hX hY q.1 q.2 h
      · simp
    have h_card_hyp_132 := h_step_hyp_15638 f n X Y hY hYX (U.filter fun q => IsAbsExistsPred336 f X Y q.1 q.2)
      fun q hq => (Finset.mem_filter.1 hq).2
    have matrix_linear_eq_lem_5150 : X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    calc _ ≤ ∑ q ∈ U, |wittSubspaceDef_934 (IsPrimeDvdPred4 q.1 q.2 ∧
            (wittSubspaceDef_542 f q.1 q.2 : ℝ) ≤ X) -
            ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, IsAbsLePred176 f X m q.1 q.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ U, wittSubspaceDef_934 (IsAbsExistsPred336 f X Y q.1 q.2) *
            (9 * 3 ^ (IsProdLePred24 q.1 q.2).primeFactors.card) :=
          Finset.sum_le_sum fun q hq => h_step_hyp_50318 f X Y hY q.1 q.2 (h_mem_hyp_2680 q hq).1
      _ ≤ ∑ q ∈ U, wittSubspaceDef_934 (IsAbsExistsPred336 f X Y q.1 q.2) *
            (9 * ((coreArithmeticDef_2496 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := Finset.sum_le_sum hW
      _ = ((U.filter fun q => IsAbsExistsPred336 f X Y q.1 q.2).card : ℝ) *
            (9 * ((coreArithmeticDef_2496 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
          rw [← Finset.sum_mul, card_sum_mem_lem_46]
      _ ≤ wittSubspaceDef_572 C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) *
            (9 * ((coreArithmeticDef_2496 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by gcongr
      _ = _ := by rw [matrix_linear_eq_lem_5150]; ring
  have h_le_hyp_2206 : |∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, IsAbsLePred176 f X m q.1 q.2 -
        wittSubspaceDef_256 * wittSubspaceDef_632 f m * X ^ ((5 : ℝ) / 6))| ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) :=
    calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, |∑ q ∈ U, IsAbsLePred176 f X m q.1 q.2 -
            wittSubspaceDef_256 * wittSubspaceDef_632 f m * X ^ ((5 : ℝ) / 6)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, 48 * (m : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun m hm => h_step_hyp_8074 f hf m X (Finset.mem_Icc.1 hm).1 ?_ U h_mem_hyp_2680
            (h_step_hyp_2584 m hm)
          exact (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
            ((Nat.floor_le (by linarith)).trans hYX)
      _ = 48 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13) * X ^ ((2 : ℝ) / 3) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) := by
          gcongr
          exact sum_le_lem_1360 (by linarith)
  have hsplit : (S.card : ℝ) -
      wittSubspaceDef_256 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, wittSubspaceDef_632 f m) * X ^ ((5 : ℝ) / 6) =
      ∑ q ∈ U, (wittSubspaceDef_934 (IsPrimeDvdPred4 q.1 q.2 ∧ (wittSubspaceDef_542 f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, IsAbsLePred176 f X m q.1 q.2) +
      ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, IsAbsLePred176 f X m q.1 q.2 -
        wittSubspaceDef_256 * wittSubspaceDef_632 f m * X ^ ((5 : ℝ) / 6)) := by
    rw [hcard, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := U),
      Finset.mul_sum, Finset.sum_mul]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end Corollaries.ConductorCount
