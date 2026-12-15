module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart15
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart8

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem prime_spectrum_discr_exists_of_log_prime_lem_2 (h_eq_hyp_2758 : IdealNormIdealDiscrStruct) {K : Type} [Field K] [NumberField K]
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) (hp : p.Prime) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ K * wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h *
      (h + log p ^ 3) ∨
    (1000 ≤ p ∧ ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ wittSubspaceDef_546 (finrank ℚ K) |(discr K : ℝ)| h ∧ (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) ∧
      Ideal.absNorm q.asIdeal = l ∧ ∀ k, valPrimeSpectrumDef_6 q (x k) = 0) := by
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hcast]
  have hp2 := hp.two_le
  by_cases h_le_hyp_14906 : p < 1000
  · exact Or.inl (core_arithmetic_le_lem_144 _ _ h p hd hD hh hp2 h_le_hyp_14906)
  replace h_le_hyp_14906 := not_lt.mp h_le_hyp_14906
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpp : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = p := Real.rpow_one _
  rcases prime_spectrum_ideal_norm_exists_of_log_sum_lem_2 h_eq_hyp_2758 x hx h hh hsum p with
    h_step_hyp_24618 | ⟨l, q, hl, h_mem_hyp_1610, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_244, h_log_le_hyp_1098, matrix_linear_lt_lem_254, hunit⟩
  · rw [← hcast] at h_step_hyp_24618
    left
    apply core_arithmetic_le_lem_6496 _ _ h p hd hD hh hp2
    linarith
  · rw [← hcast] at h_log_le_hyp_1098
    by_cases h3 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * l
    · left
      apply core_arithmetic_le_lem_6496 _ _ h p hd hD hh hp2
      linarith
    · replace h3 := not_le.mp h3
      exact Or.inr ⟨h_le_hyp_14906, l, q, hl, h_mem_hyp_1610, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_244, h_log_le_hyp_1098, h3, matrix_linear_lt_lem_254, hunit⟩

end Corollaries
