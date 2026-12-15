module
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeffPart4
public import Proofs.LinearRecurrence.CorollariesLinearRecurrenceExists

@[expose] public section

namespace Corollaries

open Real Polynomial AbcStatement NumberField

private lemma combinatorics_graph_le_lem_2510 {m : ℕ} (hm : 0 < m) : naturalRadical m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma core_arithmetic_le_lem_1516 {b F : ℤ} (h : b * F ≠ 0) :
    (naturalRadical (b * F).natAbs : ℝ) ≤ |(b : ℝ)| * |(F : ℝ)| := by
  have h1 : naturalRadical (b * F).natAbs ≤ (b * F).natAbs := combinatorics_graph_le_lem_2510 (Int.natAbs_pos.2 h)
  have h2 : ((b * F).natAbs : ℝ) = |(b : ℝ)| * |(F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
  rw [← h2]
  exact_mod_cast h1

def IsCoprimeSeparableCoeffNeZeroPred4 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = n →
    ∀ IsDiffOnDiffNormMemPred : ℕ, 2 ≤ IsDiffOnDiffNormMemPred → (∀ i, |f.coeff i| ≤ (IsDiffOnDiffNormMemPred : ℤ)) → ∀ a b : ℤ, IsCoprime a b →
      coeffNatDegSumDef_18 f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (IsDiffOnDiffNormMemPred : ℝ) ^ A n j * |(coeffNatDegSumDef_18 f a b : ℝ)|

def linearRecurrenceDef_66 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ := M n j

theorem linear_recurrence_prop_lem_176 {M : ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred M) :
    IsCoprimeSeparableCoeffNeZeroPred4 (linearRecurrenceDef_66 M) := by
  intro n j f hsep IsPolyCoeffNatDegLePred6 IsDiffOnDiffNormMemPred h_eq_hyp_2402 h_step_hyp_40776 a b hab hF
  subst IsPolyCoeffNatDegLePred6
  have h_le_hyp_11526 : (2 : ℝ) ≤ IsDiffOnDiffNormMemPred := by exact_mod_cast h_eq_hyp_2402
  have h_nat_deg_le_hyp_62 : (1 : ℝ) ≤ (IsDiffOnDiffNormMemPred : ℝ) ^ linearRecurrenceDef_66 M f.natDegree j :=
    one_le_pow₀ (by linarith)
  have h_abs_le_hyp_208 : 1 ≤ |(coeffNatDegSumDef_18 f a b : ℝ)| := by
    have : (1 : ℤ) ≤ |coeffNatDegSumDef_18 f a b| := Int.one_le_abs hF
    exact_mod_cast this
  by_cases hb : b = 0
  · subst hb
    have ha : IsUnit a := isCoprime_zero_right.1 hab
    have polynomial_rings_lt_lem_106 : |(a : ℝ)| = 1 := by
      rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
    rw [polynomial_rings_lt_lem_106, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le h_nat_deg_le_hyp_62 h_abs_le_hyp_208
  · set H := max |(a : ℝ)| |(b : ℝ)| with hH
    have hbF : b * coeffNatDegSumDef_18 f a b ≠ 0 := mul_ne_zero hb hF
    have h1 := h f hsep IsDiffOnDiffNormMemPred j h_eq_hyp_2402 h_step_hyp_40776 a b hab hbF
    have hb1 : 1 ≤ |(b : ℝ)| := by
      have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      exact_mod_cast this
    have h_mem_hyp_2858 : |(b : ℝ)| ≤ H := le_max_right _ _
    have h_ne_zero_hyp_280 : 0 < H := by linarith
    have h_integral_hyp_2 := core_arithmetic_le_lem_1516 hbF
    have h2 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (IsDiffOnDiffNormMemPred : ℝ) ^ linearRecurrenceDef_66 M f.natDegree j * |(coeffNatDegSumDef_18 f a b : ℝ)| * H := by
      calc H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1))
          ≤ (IsDiffOnDiffNormMemPred : ℝ) ^ M f.natDegree j * (naturalRadical (b * coeffNatDegSumDef_18 f a b).natAbs : ℝ) := h1
        _ ≤ (IsDiffOnDiffNormMemPred : ℝ) ^ M f.natDegree j * (|(b : ℝ)| * |(coeffNatDegSumDef_18 f a b : ℝ)|) := by
          gcongr
        _ ≤ (IsDiffOnDiffNormMemPred : ℝ) ^ M f.natDegree j * (H * |(coeffNatDegSumDef_18 f a b : ℝ)|) := by
          gcongr
        _ = (IsDiffOnDiffNormMemPred : ℝ) ^ linearRecurrenceDef_66 M f.natDegree j * |(coeffNatDegSumDef_18 f a b : ℝ)| * H := by
          rw [linearRecurrenceDef_66]; ring
    have h3 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) =
        H ^ ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) * H := by
      rw [show (f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
          ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) + 1 by ring, Real.rpow_add h_ne_zero_hyp_280, Real.rpow_one]
    rw [h3] at h2
    exact le_of_mul_le_mul_right h2 h_ne_zero_hyp_280

theorem computable_prop_lem_124 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (linearRecurrenceDef_66 M) := by
  exact hM

theorem linear_recurrence_le_lem_108 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) (n j : ℕ) :
    linearRecurrenceDef_66 M n j ≤ linearRecurrenceDef_66 M' n j := by
  exact hMM' n j

theorem linear_recurrence_prop_lem_40 {A : ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred4 A) :
    IsCoprimeSeparableCoeffExistsPred := by
  intro n ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep IsPolyCoeffNatDegLePred6 IsDiffOnDiffNormMemPred h_eq_hyp_2402 h_step_hyp_40776 a b hab hF
  set N : ℕ := ⌈IsDiffOnDiffNormMemPred⌉₊ with hN
  have h_le_hyp_2924 : IsDiffOnDiffNormMemPred ≤ N := Nat.le_ceil IsDiffOnDiffNormMemPred
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := le_trans h_eq_hyp_2402 h_le_hyp_2924
    exact_mod_cast this
  have h_step_hyp_51910 : ∀ i, |f.coeff i| ≤ (N : ℤ) := by
    intro i
    have : |(f.coeff i : ℝ)| ≤ (N : ℝ) := le_trans (h_step_hyp_40776 i) h_le_hyp_2924
    exact_mod_cast this
  have h1 := h n j f hsep IsPolyCoeffNatDegLePred6 N hN2 h_step_hyp_51910 a b hab hF
  have h_le_hyp_1782 : 1 ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases hb : b = 0
    · subst hb
      have ha : IsUnit a := isCoprime_zero_right.1 hab
      have polynomial_rings_lt_lem_106 : |(a : ℝ)| = 1 := by
        rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
      rw [polynomial_rings_lt_lem_106]
      exact le_max_left _ _
    · have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast this
      exact le_trans this (le_max_right _ _)
  have matrix_linear_eq_lem_5150 : (n : ℝ) - 2 - ε ≤ (n : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
    have : 1 / ((j : ℝ) + 1) < ε := hj
    linarith
  have h_abs_le_hyp_192 : (N : ℝ) ≤ IsDiffOnDiffNormMemPred ^ (2 : ℝ) := by
    have hlt : (N : ℝ) < IsDiffOnDiffNormMemPred + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Real.rpow_two]
    nlinarith
  have h_exp_hyp_102 : (N : ℝ) ^ A n j ≤ IsDiffOnDiffNormMemPred ^ (2 * (A n j : ℝ)) := by
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_abs_le_hyp_192 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le h_le_hyp_1782 matrix_linear_eq_lem_5150
    _ ≤ (N : ℝ) ^ A n j * |(coeffNatDegSumDef_18 f a b : ℝ)| := h1
    _ ≤ IsDiffOnDiffNormMemPred ^ (2 * (A n j : ℝ)) * |(coeffNatDegSumDef_18 f a b : ℝ)| := by
      gcongr

end Corollaries
