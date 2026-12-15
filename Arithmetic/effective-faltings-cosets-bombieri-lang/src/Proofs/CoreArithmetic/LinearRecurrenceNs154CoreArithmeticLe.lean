module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceExistsPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

private lemma core_arithmetic_le_lem_5322 (m : ℕ) : (1 : ℝ) ≤ (AbcStatement.naturalRadical m : ℝ) := by
  have h : 0 < AbcStatement.naturalRadical m := by
    unfold AbcStatement.naturalRadical
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

private lemma abs_le_lem_2000 (a b : ℤ) (hb : b ≠ 0) : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  have h : (1 : ℝ) ≤ |(b : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb
  exact le_max_of_le_right h

private lemma core_arithmetic_le_lem_1464 (ε : ℝ) (hε : 0 < ε) : 1 / ((⌈1 / ε⌉₊ : ℝ) + 1) ≤ ε := by
  have ht : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ (⌈1 / ε⌉₊ : ℝ) * ε := (div_le_iff₀ hε).mp ht
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma log_le_lem_1352 (H : ℝ) (hH : 2 ≤ H) : 1 + Real.log H ≤ (1 + 1 / Real.log 2) * Real.log H := by
  have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ Real.log H := Real.log_le_log (by norm_num) hH
  have h : 1 ≤ Real.log H / Real.log 2 := (one_le_div h_log_eq_hyp_6).mpr hle
  have e : (1 + 1 / Real.log 2) * Real.log H = Real.log H + Real.log H / Real.log 2 := by ring
  rw [e]
  linarith

theorem abs_ne_zero_lem_188 : IsCoprimeSeparableCoeffExistsPred2 := by
  intro core_arithmetic_eq_lem_7230 q ε hε
  rcases lt_or_ge q 2 with hq | hq
  · refine ⟨0, ?_⟩
    intro f _ _ H _ _ a b _ coeff_ne_zero_of_val_lem
    have hb : b ≠ 0 := left_ne_zero_of_mul coeff_ne_zero_of_val_lem
    have matrix_linear_eq_lem_5150 : (q : ℝ) - 1 - ε ≤ 0 := by
      have : (q : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hq
      linarith
    calc max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (abs_le_lem_2000 a b hb) matrix_linear_eq_lem_5150
      _ ≤ H ^ (0 : ℝ) * (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ) := by
          rw [Real.rpow_zero, one_mul]
          exact core_arithmetic_le_lem_5322 _
  · obtain ⟨A', hA', h_step_hyp_45128⟩ := core_arithmetic_eq_lem_7230 q ⌈1 / ε⌉₊ hq
    refine ⟨q * A' * (1 + 1 / Real.log 2), ?_⟩
    intro f hsep IsPolyCoeffNatDegLePred6 H hH hcoeff a b hab coeff_ne_zero_of_val_lem
    have hb : b ≠ 0 := left_ne_zero_of_mul coeff_ne_zero_of_val_lem
    have hM := abs_le_lem_2000 a b hb
    have h_integral_hyp_2 := core_arithmetic_le_lem_5322 (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs
    have h_le_hyp_7184 := core_arithmetic_le_lem_1464 ε hε
    set M := max |(a : ℝ)| |(b : ℝ)|
    set δ := 1 / ((⌈1 / ε⌉₊ : ℝ) + 1)
    set A := (q : ℝ) * A' * (1 + 1 / Real.log 2) with h_step_hyp_60346
    set R := (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 f a b).natAbs : ℝ)
    have prop_fld_1244 : 0 ≤ δ := by positivity
    have h_le_hyp_3986 : 0 ≤ Real.log M := Real.log_nonneg hM
    have h_log_eq_hyp_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_log_hyp_368 : 0 ≤ Real.log H := (Real.log_pos (by linarith)).le
    have h_step_hyp_37910 : 0 ≤ Real.log R := Real.log_nonneg h_integral_hyp_2
    have h_ne_zero_hyp_1368 : 0 ≤ A := by positivity
    have hB : ∀ i, Real.log (max 1 |(f.coeff i : ℝ)|) ≤ Real.log H := fun i =>
      Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (by linarith) (hcoeff i))
    have key : ((q : ℝ) - 1 - ε) * Real.log M ≤ A * Real.log H + Real.log R := by
      have hs : ((q : ℝ) - 1 - ε) * Real.log M ≤ ((q : ℝ) - 1 - δ) * Real.log M :=
        mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_3986
      have h_le_hyp_2816 : 0 ≤ A * Real.log H := mul_nonneg h_ne_zero_hyp_1368 h_log_hyp_368
      rcases le_or_gt (A' * (1 + Real.log H)) (Real.log M) with h_eq_hyp_6070 | h_step_hyp_47216
      · have h := h_step_hyp_45128 f IsPolyCoeffNatDegLePred6 hsep (Real.log H) hB a b hab coeff_ne_zero_of_val_lem h_eq_hyp_6070
        linarith
      · have h1 : ((q : ℝ) - 1 - δ) * Real.log M ≤ q * Real.log M :=
          mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_3986
        have h2 : (q : ℝ) * Real.log M ≤ q * (A' * (1 + Real.log H)) :=
          mul_le_mul_of_nonneg_left h_step_hyp_47216.le (Nat.cast_nonneg q)
        have h3 : (q : ℝ) * A' * (1 + Real.log H) ≤ (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) :=
          mul_le_mul_of_nonneg_left (log_le_lem_1352 H hH) (mul_nonneg (Nat.cast_nonneg q) hA')
        have e1 : (q : ℝ) * (A' * (1 + Real.log H)) = (q : ℝ) * A' * (1 + Real.log H) := by ring
        have e2 : (q : ℝ) * A' * ((1 + 1 / Real.log 2) * Real.log H) = A * Real.log H := by
          rw [h_step_hyp_60346]; ring
        linarith
    have h_lt_hyp_2154 : 0 < M := by linarith
    have h_norm_lt_hyp_74 : 0 < H := by linarith
    have h_lt_hyp_346 : 0 < R := by linarith
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos h_lt_hyp_2154 _) (mul_pos (Real.rpow_pos_of_pos h_norm_lt_hyp_74 _) h_lt_hyp_346),
      Real.log_rpow h_lt_hyp_2154, Real.log_mul (Real.rpow_pos_of_pos h_norm_lt_hyp_74 _).ne' h_lt_hyp_346.ne', Real.log_rpow h_norm_lt_hyp_74]
    exact key

end Arithmetic2.LinearRecurrenceNs154
