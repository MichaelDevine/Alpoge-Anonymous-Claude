module
public import Proofs.LinearRecurrence.CorollariesCombinatoricsGraphLe
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeffPart2

@[expose] public section

namespace Corollaries

open Real Polynomial AbcStatement NumberField

def IsCoprimeSeparableCoeffNeZeroPred8 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree ≤ n →
    n ≤ f.natDegree + 1 → ∀ IsDiffOnDiffNormMemPred : ℕ, 2 ≤ IsDiffOnDiffNormMemPred → (∀ i, |f.coeff i| ≤ (IsDiffOnDiffNormMemPred : ℤ)) →
      ∀ a b : ℤ, IsCoprime a b → coeffSumDef_4 n f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (IsDiffOnDiffNormMemPred : ℝ) ^ A n j * |((coeffSumDef_4 n f a b : ℤ) : ℝ)|

def IsAbsNeZeroPred44 (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ :=
  linearRecurrenceDef_66 M n j + M (n - 1) j

private lemma abs_le_lem_1418 {F : ℤ} (h : F ≠ 0) : (naturalRadical F.natAbs : ℝ) ≤ |(F : ℝ)| := by
  have h1 : naturalRadical F.natAbs ≤ F.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 h) (Nat.prod_primeFactors_dvd _)
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast h1

private lemma nat_deg_eq_lem_54 (f : ℤ[X]) (a b : ℤ) :
    coeffSumDef_4 f.natDegree f a b = coeffNatDegSumDef_18 f a b := rfl

private lemma nat_deg_eq_lem_100 (f : ℤ[X]) (a b : ℤ) :
    coeffSumDef_4 (f.natDegree + 1) f a b = b * coeffNatDegSumDef_18 f a b := by
  rw [coeffSumDef_4, coeffNatDegSumDef_18, Finset.sum_range_succ _ (f.natDegree + 1),
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), Finset.mul_sum]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.sub_add_comm hi', pow_succ]
  ring

theorem linear_recurrence_prop_lem_142 {M : ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred M) :
    IsCoprimeSeparableCoeffNeZeroPred8 (IsAbsNeZeroPred44 M) := by
  intro n j f hsep h1 h2 IsDiffOnDiffNormMemPred h_eq_hyp_2402 h_step_hyp_40776 a b hab hF
  have h_nat_deg_le_hyp_62 : (1 : ℝ) ≤ IsDiffOnDiffNormMemPred := by exact_mod_cast (by omega : 1 ≤ IsDiffOnDiffNormMemPred)
  rcases (by omega : n = f.natDegree ∨ n = f.natDegree + 1) with hn | hn
  · subst hn
    rw [nat_deg_eq_lem_54] at hF ⊢
    have hT := linear_recurrence_prop_lem_176 h f.natDegree j f hsep rfl IsDiffOnDiffNormMemPred h_eq_hyp_2402 h_step_hyp_40776
      a b hab hF
    refine hT.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact pow_le_pow_right₀ h_nat_deg_le_hyp_62 (Nat.le_add_right _ _)
  · subst hn
    rw [nat_deg_eq_lem_100] at hF ⊢
    have hR := h f hsep IsDiffOnDiffNormMemPred j h_eq_hyp_2402 h_step_hyp_40776 a b hab hF
    have matrix_linear_eq_lem_5150 : ((f.natDegree : ℕ) : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
        ((f.natDegree + 1 : ℕ) : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
      push_cast; ring
    rw [matrix_linear_eq_lem_5150] at hR
    refine hR.trans (mul_le_mul ?_ (abs_le_lem_1418 hF) (Nat.cast_nonneg _)
      (pow_nonneg (by positivity) _))
    refine pow_le_pow_right₀ h_nat_deg_le_hyp_62 ?_
    simp only [IsAbsNeZeroPred44, Nat.add_sub_cancel]
    exact Nat.le_add_left _ _

theorem computable_prop_lem_134 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (IsAbsNeZeroPred44 M) := by
  have hsub : Computable₂ fun n _ : ℕ => n - 1 :=
    (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)).to_comp
  have hpred : Computable₂ fun n j : ℕ => M (n - 1) j := hM.comp₂ hsub Computable.snd
  exact (Primrec.nat_add.to_comp : Computable₂ (· + · : ℕ → ℕ → ℕ)).comp₂ hM hpred

theorem linear_recurrence_le_lem_16 {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n)
    (n j : ℕ) : IsAbsNeZeroPred44 M n j ≤ IsAbsNeZeroPred44 M' n j :=
  Nat.add_le_add (hMM' n j) (hMM' (n - 1) j)

theorem linear_recurrence_prop_lem_172 {A : ℕ → ℕ → ℕ}
    (h : IsCoprimeSeparableCoeffNeZeroPred8 A) : IsCoprimeSeparableCoeffExistsPred6 := by
  intro n ε hε
  set j := ⌈1 / ε⌉₊ with hj
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep h1 h2 IsDiffOnDiffNormMemPred h_eq_hyp_2402 h_step_hyp_40776 a b hab hF
  set H := ⌈IsDiffOnDiffNormMemPred⌉₊ with hH
  have h_le_hyp_6018 : IsDiffOnDiffNormMemPred ≤ H := Nat.le_ceil IsDiffOnDiffNormMemPred
  have h_step_hyp_49376 : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have h_coeff_abs_le_hyp_2 : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    have : ((|f.coeff i| : ℤ) : ℝ) ≤ ((H : ℤ) : ℝ) := by
      push_cast; exact (h_step_hyp_40776 i).trans h_le_hyp_6018
    exact_mod_cast this
  have hW := h n j f hsep h1 h2 H h_step_hyp_49376 h_coeff_abs_le_hyp_2 a b hab hF
  have hmax : (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases ha : a = 0
    · subst ha
      have hb : IsUnit b := isCoprime_zero_left.1 hab
      rcases Int.isUnit_iff.1 hb with rfl | rfl <;> simp
    · exact le_max_of_le_left (by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha)
  have h_le_hyp_13486 : 1 / ((j : ℝ) + 1) ≤ ε := by
    have hcj : 1 / ε ≤ j := Nat.le_ceil _
    rw [div_le_iff₀ hε] at hcj
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hpowle : (H : ℝ) ^ A n j ≤ IsDiffOnDiffNormMemPred ^ (2 * (A n j : ℝ)) := by
    have h_le_hyp_1782 : (H : ℝ) ≤ IsDiffOnDiffNormMemPred ^ 2 := by
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ IsDiffOnDiffNormMemPred)
      nlinarith
    rw [Real.rpow_mul (by linarith), Real.rpow_two, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_le_hyp_1782 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hmax (by linarith)
    _ ≤ (H : ℝ) ^ A n j * |((coeffSumDef_4 n f a b : ℤ) : ℝ)| := hW
    _ ≤ IsDiffOnDiffNormMemPred ^ (2 * (A n j : ℝ)) * |((coeffSumDef_4 n f a b : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_right hpowle (abs_nonneg _)

end Corollaries
