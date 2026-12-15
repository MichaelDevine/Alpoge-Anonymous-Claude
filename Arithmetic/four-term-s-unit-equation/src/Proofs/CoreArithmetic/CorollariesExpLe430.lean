module
public import Proofs.LinearRecurrence.CorollariesCoprimeSeparableCoeff

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private lemma exp_le_lem_430 (m : ℕ) : 1 ≤ naturalRadical m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma abelian_heights_le_lem_140 {m : ℕ} (hm : m ≠ 0) : naturalRadical m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

private lemma coprime_abs_le_lem_2 {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) : naturalRadical (m * k) ≤ naturalRadical m * naturalRadical k := by
  unfold naturalRadical
  rw [Nat.primeFactors_mul hm hk, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma abs_eq_of_coprime_lem_2 {a : ℤ} (hab : IsCoprime a 0) :
    max |(a : ℝ)| |((0 : ℤ) : ℝ)| = 1 := by
  have ha : |a| = 1 := by
    rcases Int.isUnit_iff.1 (isCoprime_zero_right.1 hab) with h | h <;> simp [h]
  simp only [Int.cast_zero, abs_zero]
  rw [← Int.cast_abs, ha]
  simp

private lemma abs_le_of_coprime_lem_4 {a b : ℤ} (hab : IsCoprime a b) :
    (1 : ℝ) ≤ max |(a : ℝ)| |(b : ℝ)| := by
  by_cases hb : b = 0
  · subst hb
    exact (abs_eq_of_coprime_lem_2 hab).ge
  · refine le_max_of_le_right ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hb

private lemma det_abs_le_lem_10 (f : ℤ[X]) : ∃ H : ℕ, ∀ i, |f.coeff i| ≤ (H : ℤ) := by
  refine ⟨∑ j ∈ Finset.range (f.natDegree + 1), (f.coeff j).natAbs, fun i => ?_⟩
  by_cases hi : i ≤ f.natDegree
  · rw [← Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), abs_zero]
    positivity

private lemma core_arithmetic_le_lem_864 {M x y K r : ℝ} (hM : 1 ≤ M) (hxy : x ≤ y) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (h : M ^ y ≤ K * r) : 1 / (K + 1) * M ^ x ≤ r := by
  have h1 : M ^ x ≤ (K + 1) * r := by
    nlinarith [Real.rpow_le_rpow_of_exponent_le hM hxy]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
  linarith

private lemma core_arithmetic_eq_lem_23878 (f : ℤ[X]) (m : ℤ) : coeffNatDegSumDef_18 f m 1 = f.eval m := by
  simp only [coeffNatDegSumDef_18, one_pow, mul_one, eval_eq_sum_range]

theorem core_arithmetic_eq_lem_1728 {K : ℕ → ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred10 K) :
    IsCoprimeSeparableCoeffNeZeroPred2 (fun e H n => K e H n + 1) := by
  intro f hf H n hH a b hab hF
  beta_reduce
  push_cast
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  set d : ℝ := (f.natDegree : ℝ)
  set k : ℝ := (K f.natDegree H n : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have h_discr_le_hyp_2 : (1 : ℝ) ≤ naturalRadical (coeffNatDegSumDef_18 f a b).natAbs := by exact_mod_cast exp_le_lem_430 _
  by_cases hb : b = 0
  · subst hb
    rw [abs_eq_of_coprime_lem_2 hab, Real.one_rpow]
    nlinarith
  set M : ℝ := max |(a : ℝ)| |(b : ℝ)|
  have prop_fld_1538 : 0 < M := one_pos.trans_le (abs_le_of_coprime_lem_4 hab)
  have hF' : (coeffNatDegSumDef_18 f a b).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hF
  have core_arithmetic_prop_lem_3428 : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
  have h1 := h f hf H n hH a b hab (mul_ne_zero hb hF)
  have h2 : (naturalRadical (b * coeffNatDegSumDef_18 f a b).natAbs : ℝ) ≤ M * naturalRadical (coeffNatDegSumDef_18 f a b).natAbs := by
    rw [Int.natAbs_mul]
    have matrix_linear_eq_lem_9940 : ((naturalRadical (b.natAbs * (coeffNatDegSumDef_18 f a b).natAbs) : ℕ) : ℝ) ≤
        (b.natAbs : ℝ) * naturalRadical (coeffNatDegSumDef_18 f a b).natAbs := by
      exact_mod_cast (coprime_abs_le_lem_2 core_arithmetic_prop_lem_3428 hF').trans (Nat.mul_le_mul_right _ (abelian_heights_le_lem_140 core_arithmetic_prop_lem_3428))
    refine matrix_linear_eq_lem_9940.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact le_max_right _ _
  have h3 : M ^ (d - 1 - ε) = M ^ (d - 2 - ε) * M := by
    rw [show d - 1 - ε = (d - 2 - ε) + 1 by ring, Real.rpow_add prop_fld_1538, Real.rpow_one]
  have h4 : M ^ (d - 2 - ε) * M ≤ k * naturalRadical (coeffNatDegSumDef_18 f a b).natAbs * M := by
    rw [← h3, mul_assoc, mul_comm _ M]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hk)
  have h5 := le_of_mul_le_mul_right h4 prop_fld_1538
  nlinarith

theorem core_arithmetic_prop_lem_3056 {K : ℕ → ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred10 K) :
    IsSeparableCoeffNatDegNeZeroPred2 K := by
  intro f hf H n hH m hm hfm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : coeffNatDegSumDef_18 f m 1 = f.eval m := core_arithmetic_eq_lem_23878 f m
  have hmax : max |(m : ℝ)| |((1 : ℤ) : ℝ)| = |(m : ℝ)| := by
    rw [Int.cast_one, abs_one, max_eq_left]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_le]
    exact Int.one_le_abs hm
  have key := h f hf H n hH m 1 isCoprime_one_right (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, one_mul]; exact hfm)
  rwa [hmax, matrix_linear_eq_of_mvpoly_poly_lem_12, one_mul] at key

theorem core_arithmetic_eq_lem_22352 {K : ℕ → ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred10 K) : IsCoprimeSeparableNatDegExistsPred := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := det_abs_le_lem_10 f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact core_arithmetic_le_lem_864 (abs_le_of_coprime_lem_4 hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem core_arithmetic_prop_lem_1590 {K : ℕ → ℕ → ℕ → ℕ} (h : IsCoprimeSeparableCoeffNeZeroPred2 K) :
    IsCoprimeSeparableNatDegExistsPred8 := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := det_abs_le_lem_10 f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun a b hab hF => ?_⟩
  exact core_arithmetic_le_lem_864 (abs_le_of_coprime_lem_4 hab) (by linarith) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (h f hf H n hH a b hab hF)

theorem core_arithmetic_prop_lem_1942 {K : ℕ → ℕ → ℕ → ℕ} (h : IsSeparableCoeffNatDegNeZeroPred2 K) :
    IsSeparableNatDegAbsExistsPred8 := by
  intro f hf ε hε
  obtain ⟨H, hH⟩ := det_abs_le_lem_10 f
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨1 / ((K f.natDegree H n : ℝ) + 1), by positivity, fun m hm hfm => ?_⟩
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact core_arithmetic_le_lem_864 hm1 (by linarith) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (h f hf H n hH m hm hfm)

end Corollaries
