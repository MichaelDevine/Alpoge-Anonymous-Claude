module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_eq_lem_2232 (P : AbelianHeightsNs136) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (fun j k => f (P j k)) h η = fun j μ => f (P.convex_measure_eq_lem_2594 h η j μ) := by
  funext j μ
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  split_ifs <;> simp [hf]

theorem convex_measure_exists_lem_294 {P : AbelianHeightsNs136} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.ConvexMeasureSitesNs2 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : AbelianHeightsNs136.ConvexMeasureSitesNs2 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k hjk => h4 j k fun h0 => hjk (by simp [h0, hf])⟩

theorem log_le_lem_794 {σ : Type} {T lo U : ℝ} (hT : 10 ≤ T) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (h_mem_hyp_3974 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q₀ Q₂ : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q₂ α) ∧ (∀ α, q α ≤ Q₀ α) ∧
      (∀ α, (Q₀ α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have val_fld_2864 : 0 < T := by linarith
  have h_norm_hyp_30 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have h_le_hyp_12202 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_mem_hyp_2086 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast (NeZero.pos (q α))
  have h_step_hyp_45578 : ∀ α, (q α : ℝ) ≤ Real.exp (U - 30 * Real.log T) := fun α => by
    rw [← Real.exp_log (h_mem_hyp_2086 α)]
    exact Real.exp_le_exp.mpr (by linarith [h_mem_hyp_3974 α])
  have h_le_hyp_9194 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.mpr (by linarith)
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  set N : ℕ := ⌈T ^ 10⌉₊ with hN
  have hN1 : (T ^ 10 : ℝ) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * T ^ 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ T ^ 10 by positivity)
    linarith
  have h_le_hyp_1950 : (0 : ℝ) < N := by linarith
  refine ⟨fun α => max (q α) ⌈Real.exp lo⌉₊, fun α => max (q α) ⌈Real.exp lo⌉₊ * N, fun α => ?_, fun α => ?_,
    fun α => le_max_left _ _, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact lt_of_lt_of_le (NeZero.pos (q α)) (le_max_left _ _)
  · exact Nat.mul_pos (lt_of_lt_of_le (NeZero.pos (q α)) (le_max_left _ _)) (by exact_mod_cast h_le_hyp_1950)
  · push_cast
    exact mul_le_mul_of_nonneg_left hN1 (by positivity)
  all_goals
    have hB1 : 1 ≤ Real.exp (U - 30 * Real.log T) :=
      le_trans (by exact_mod_cast NeZero.one_le) (h_step_hyp_45578 α)
    have hc : (⌈Real.exp lo⌉₊ : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      have := Nat.ceil_lt_add_one (Real.exp_pos lo).le
      linarith
    have hM : ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      push_cast
      exact max_le (by linarith [h_step_hyp_45578 α]) hc
    have h_lt_hyp_2154 : (0 : ℝ) < ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) :=
      lt_of_lt_of_le (h_mem_hyp_2086 α) (by exact_mod_cast le_max_left _ _)
    have h_step_hyp_56588 : lo ≤ Real.log ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) := by
      calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos lo)
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
    have mvpoly_poly_ideal_exists_lem_42 : Real.log ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) ≤ Real.log 2 + (U - 30 * Real.log T) := by
      calc _ ≤ Real.log (2 * Real.exp (U - 30 * Real.log T)) := Real.log_le_log h_lt_hyp_2154 hM
        _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  · exact ⟨h_step_hyp_56588, by linarith⟩
  · have mvpoly_poly_tot_deg_le_lem_206 : Real.log (((max (q α) ⌈Real.exp lo⌉₊ * N : ℕ)) : ℝ) =
        Real.log ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) + Real.log N := by
      rw [Nat.cast_mul, Real.log_mul h_lt_hyp_2154.ne' h_le_hyp_1950.ne']
    have h_log_ne_zero_hyp : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have h_log_le_hyp_326 : Real.log N ≤ Real.log 2 + 10 * Real.log T := by
      calc Real.log N ≤ Real.log (2 * T ^ 10) := Real.log_le_log h_le_hyp_1950 hN2
        _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rw [mvpoly_poly_tot_deg_le_lem_206]
    exact ⟨by linarith, by linarith⟩

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986
