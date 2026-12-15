module
public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem combinatorics_graph_le_lem_1562 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) :
    IsProdLePred24 A B ≤ wittSubspaceDef_542 f A B :=
  Nat.le_mul_of_pos_left _ (by positivity)

private theorem combinatorics_graph_finite_of_card_lem {s : Set (ℤ × ℤ)} (c : ℝ)
    (h : ∀ t : Finset (ℤ × ℤ), ↑t ⊆ s → (t.card : ℝ) ≤ c) : s.Finite := by
  by_contra hs
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := Set.Infinite.exists_subset_card_eq hs (⌊c⌋₊ + 1)
  have hc := h t primeSpectrumIdealPrimeDef
  rw [ht] at hc
  push_cast at hc
  linarith [Nat.lt_floor_add_one c]

private theorem combinatorics_graph_eq_lem_3246 {X : ℝ} (hX : 0 < X) :
    (X ^ ((1 : ℝ) / 90)) ^ 14 * X ^ ((2 : ℝ) / 3) = X ^ ((37 : ℝ) / 45) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
  norm_num

private theorem combinatorics_graph_eq_lem_3826 {X : ℝ} (hX : 0 ≤ X) :
    (X ^ ((1 : ℝ) / 90)) ^ (-(1 : ℝ) / 36) = X ^ (-(1 : ℝ) / 3240) := by
  rw [← Real.rpow_mul hX]
  norm_num

theorem combinatorics_graph_lt_lem_584 : IsCoreArithmeticEqPred2808 := by
  intro h_step_hyp_16146 h_step_hyp_32798 C₁ C₂ h_step_hyp_59878 h_step_hyp_5954 h_step_hyp_45806 f hf n X hX
  classical
  have h_step_hyp_40824 : (0 : ℝ) < X := by linarith
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hsub : ∀ q ∈ IsAbsNeZeroPred46 f X, IsPrimeDvdPred4 q.1 q.2 ∧ wittSubspaceDef_222 q.1 q.2 ≠ 0 ∧
      (IsProdLePred24 q.1 q.2 : ℝ) ≤ X := fun q ⟨hr, hd, hc⟩ =>
    ⟨hr, hd, le_trans (by exact_mod_cast combinatorics_graph_le_lem_1562 f q.1 q.2) hc⟩
  have hfin : (IsAbsNeZeroPred46 f X).Finite :=
    combinatorics_graph_finite_of_card_lem _ fun t ht => h_step_hyp_59878 0 X hX t fun q hq => hsub q (ht hq)
  refine ⟨hfin, ?_⟩
  let low : ℤ × ℤ → Prop := fun q => ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2
  have hcard : ((IsAbsNeZeroPred46 f X).ncard : ℝ) =
      (hfin.toFinset.filter low).card + (hfin.toFinset.filter fun q => ¬ low q).card := by
    rw [Set.ncard_eq_toFinset_card _ hfin,
      ← Finset.card_filter_add_card_filter_not (s := hfin.toFinset) low]
    push_cast
    rfl
  set Y : ℝ := X ^ ((1 : ℝ) / 90) with h_step_hyp_54166
  have hY : 1 ≤ Y := Real.one_le_rpow hX (by norm_num)
  have hYX : Y ≤ X :=
    (Real.rpow_le_rpow_of_exponent_le hX (by norm_num : (1 : ℝ) / 90 ≤ 1)).trans_eq
      (Real.rpow_one X)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_45806 f hf (3 * n + 2) X Y hY hYX (hfin.toFinset.filter low) fun q => by
    simp [low]
  have h_step_hyp_34514 := h_step_hyp_5954 n X hX (hfin.toFinset.filter fun q => ¬ low q) fun q hq => by
    obtain ⟨h_mem_hyp_2486, hq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, hd, hc⟩ := hsub q (hfin.mem_toFinset.mp h_mem_hyp_2486)
    exact ⟨hr, hd, hc, not_le.mp hq⟩
  have htail := (h_step_hyp_16146 f hf).2 Y hY
  obtain ⟨-, hA₁, h_step_hyp_42466, -⟩ := h_step_hyp_32798 1 (Or.inl rfl)
  obtain ⟨-, hA₂, h_step_hyp_12468, -⟩ := h_step_hyp_32798 (-1) (Or.inr rfl)
  have matrix_linear_eq_lem_5150 : (5 : ℝ) / 6 + 3 / (((3 * n + 2 : ℕ) : ℝ) + 1) = 5 / 6 + 1 / ((n : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  set E : ℝ := X ^ ((5 : ℝ) / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1))
  have hle : ∀ a : ℝ, a ≤ 5 / 6 - 1 / 3240 + 1 / ((n : ℝ) + 1) → X ^ a ≤ E :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hX ha
  have h_step_hyp_6094 : Y ^ 14 * X ^ ((2 : ℝ) / 3) ≤ E := by
    rw [h_step_hyp_54166, combinatorics_graph_eq_lem_3246 h_step_hyp_40824]
    exact hle _ (by linarith)
  have h_val_hyp_232 : X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) = E := by
    rw [h_step_hyp_54166, combinatorics_graph_eq_lem_3826 h_step_hyp_40824.le, ← Real.rpow_add h_step_hyp_40824]
    congr 1
    ring
  have hhead : Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6) ≤ E := by
    rw [h_step_hyp_54166, combinatorics_graph_eq_lem_3826 h_step_hyp_40824.le, ← Real.rpow_add h_step_hyp_40824]
    exact hle _ (by linarith)
  have h_eq_hyp_4572 : X ^ ((2 : ℝ) / 3 + 1 / ((n : ℝ) + 1)) ≤ E := hle _ (by linarith)
  rw [matrix_linear_eq_lem_5150, mul_assoc _ (X ^ _) (Y ^ _), h_val_hyp_232] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hmid : |wittSubspaceDef_256 * ((∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, wittSubspaceDef_632 f m) -
      ∏' p : Nat.Primes, polynomialRingsDef_60 f p) * X ^ ((5 : ℝ) / 6)| ≤ 2 * wittSubspaceDef_176 * E := by
    have hT : 0 ≤ wittSubspaceDef_256 := by unfold wittSubspaceDef_256; linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hT, abs_of_nonneg (Real.rpow_nonneg h_step_hyp_40824.le _)]
    calc wittSubspaceDef_256 * |(∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, wittSubspaceDef_632 f m) -
          ∏' p : Nat.Primes, polynomialRingsDef_60 f p| * X ^ ((5 : ℝ) / 6)
        ≤ 2 * (wittSubspaceDef_176 * Y ^ (-(1 : ℝ) / 36)) * X ^ ((5 : ℝ) / 6) := by
          gcongr
          unfold wittSubspaceDef_256
          linarith
      _ = 2 * wittSubspaceDef_176 * (Y ^ (-(1 : ℝ) / 36) * X ^ ((5 : ℝ) / 6)) := by ring
      _ ≤ 2 * wittSubspaceDef_176 * E := mul_le_mul_of_nonneg_left hhead (by positivity)
  have h_eq_hyp_6966 := h_step_hyp_34514.trans (mul_le_mul_of_nonneg_left h_eq_hyp_4572 (by positivity))
  rw [hcard, IsSeparableAbsEqZeroPred]
  push_cast [wittSubspaceDef_334]
  rw [abs_le] at polynomial_rings_le_of_mvpoly_poly_lem_152 hmid ⊢
  constructor <;> nlinarith [polynomial_rings_le_of_mvpoly_poly_lem_152.1, polynomial_rings_le_of_mvpoly_poly_lem_152.2, hmid.1, hmid.2, h_eq_hyp_6966, h_step_hyp_6094,
    (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((Finset.filter (fun q => ¬ low q) hfin.toFinset).card : ℝ))]

end Corollaries.ConductorCount
