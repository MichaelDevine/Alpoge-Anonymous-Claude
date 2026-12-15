module
public import Proofs.PolynomialRings.AbelianHeightsNs378NcardLePred2
public import Proofs.AbelianHeights.AbelianHeightsNs378FinrankLt100
public import Proofs.CoreArithmetic.CorollariesDiscrCardLe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField Module Height AbcStatement

private theorem artin_galois_eq_of_finrank_lem_2 {K : Type} [Field K] [NumberField K]
    (hK : finrank ℚ K = 2) {y : K} (hy : ∀ q : ℚ, y ≠ q) :
    IntermediateField.adjoin ℚ ({y} : Set K) = ⊤ := by
  have : IsSimpleOrder (IntermediateField ℚ K) :=
    IntermediateField.isSimpleOrder_of_finrank_prime ℚ K (hK ▸ Nat.prime_two)
  refine (eq_bot_or_eq_top (IntermediateField.adjoin ℚ ({y} : Set K))).resolve_left fun h => ?_
  have hmem : y ∈ (⊥ : IntermediateField ℚ K) := h ▸ IntermediateField.mem_adjoin_simple_self ℚ y
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem
  exact hy q (by simpa using hq.symm)

theorem artin_galois_eq_lem_1948 : IsPolynomialRingsEqPred1188 := by
  intro hS K _ _ x hK hx
  obtain ⟨h_step_hyp_7268, D, hD, hint, h_le_hyp_12488⟩ := hS K x
  set H := mulHeight₁ x with h_step_hyp_47006
  have hH : 1 ≤ H := one_le_mulHeight₁ x
  have hy : ∀ q : ℚ, (D : K) * x ≠ q := by
    intro q hq
    refine hx (q / D) ?_
    rw [Rat.cast_div, Rat.cast_natCast, eq_div_iff (by exact_mod_cast hD.ne'), mul_comm, hq]
  have hbound : ∀ φ : K →+* ℂ, ‖φ ((D : K) * x)‖ ≤ H ^ 2 := by
    intro φ
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, sq]
    exact mul_le_mul h_le_hyp_12488 ((norm_embedding_le_house x φ).trans h_step_hyp_7268) (norm_nonneg _)
      (by linarith)
  have hdisc := core_arithmetic_eq_lem_13104 K _ (H ^ 2) (one_le_pow₀ hH) hint
    (artin_galois_eq_of_finrank_lem_2 hK hy) hbound
  have h_log_hyp_368 : Real.log H = 2 * ht x := by
    rw [h_step_hyp_47006, log_height_finrank_exp_eq_lem, hK, Real.log_exp]
    norm_num
  have h_log_hyp_270 : Real.log (2 * H ^ 2) = Real.log 2 + 2 * Real.log H := by
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_pow]
    norm_num
  rw [hK, h_log_hyp_270, h_log_hyp_368, show ((2 : ℕ) : ℝ) * ((2 : ℕ) - 1) = 2 by norm_num] at hdisc
  linarith [Real.log_two_lt_d9]

end Corollaries.AbelianHeightsNs378
