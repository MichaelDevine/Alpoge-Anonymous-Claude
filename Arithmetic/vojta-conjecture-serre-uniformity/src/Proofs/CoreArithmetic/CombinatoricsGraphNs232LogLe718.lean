import Proofs.CoreArithmetic.ECoreArithmeticLePart3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CombinatoricsGraphNs232
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.CombinatoricsGraphNs786 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650.CoreArithmeticWindowsNs

theorem log_le_lem_718 : IsLogEqPred12 := by
  classical
  intro A d c₀ n b C J hA hB IsAbsExistsPred204
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.prop_fld_270.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have polynomial_rings_le_lem_24 : 3 ≤ Real.log J := by linarith
  have matrix_eq_zero_lem_168 : (20 : ℝ) ≤ J := hB.combinatorics_graph_le_lem_480
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.prop_fld_530
  obtain ⟨hη, val_fld_128⟩ := log_le_lem_1144 polynomial_rings_le_lem_24
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * IsConvexMeasureLePred J < 1 - 1 / 2 := by
    have e1 : IsConvexMeasureLePred J ≤ 1 / 400 := by
      rw [IsConvexMeasureLePred, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := core_arithmetic_prop_of_inj_lem_46 (1 / 2) (IsConvexMeasureLePred J) (Real.log J ^ b) with hΛ
  have mem := combinatorics_graph_le_lem_624 h0 h1 hη val_fld_128 hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := IsAbsExistsPred204 Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (combinatorics_graph_le_lem_764 h0 hη val_fld_128 hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.prop_fld_18
    have core_arithmetic_ne_zero_lem_70 : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  choose ζ' coreArithmeticDef_1396 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    core_arithmetic_exists_of_prime_card_lem (hKN P h.1 h.2).2 hη.le (core_arithmetic_eq_lem_16658 h0 h1 hη val_fld_128 hL small)
      (core_arithmetic_mem_lem_1272 h0 h1 hη val_fld_128 low (high.trans h.1)) (prime_card_le_lem_6 h0 h1 hη val_fld_128) (lam := IsConvexMeasureLePred94 b J)
      fun l hl => (mem l hl).2.trans convex_measure_le_lem_3932
  let ζ : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then absDef_114 (𝒥 P h.1 h.2) else fun _ _ => 0
  let h_step_hyp_42650 : ∀ P : Nat.Primes, SchemesCurvesNs758 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have val_fld_4452 : ConvexMeasureNs1294 d b C J Λ ζ := ⟨polynomial_rings_le_lem_24, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (card_sum_le_lem_120 h0 h1 hη val_fld_128).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [IsConvexMeasureLePred, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have h_step_hyp_34114 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
      ConvexMeasureNs1612 (IsConvexMeasureLePred J) Λ (IsConvexMeasureLePred94 b J) (h_step_hyp_42650 P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (coreArithmeticDef_1396 P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, h_step_hyp_42650, val_fld_4452, h_step_hyp_34114⟩, rfl, rfl, rfl, rfl⟩

end Arithmetic2.E.CombinatoricsGraphNs232
