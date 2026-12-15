module
public import Proofs.CoreArithmetic.WittSubspaceNs648CoreArithmeticNs3874Part2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
def coeffAbsSumDef (m : ℕ) : ℚ_[p] := (sumDef_376 p (fun _ => (1 : ℚ_[p])) m).coeff m

variable (p) in
def absSumDef_22 : ℕ → ℚ_[p]
  | 0 => 1
  | n + 1 => (∑ i : Fin (n + 1), absSumDef_22 i * coeffAbsSumDef p (n + 1 - i)) / (n + 1)
decreasing_by exact i.2

theorem witt_subspace_eq_zero_lem_100 : absSumDef_22 p 0 = 1 := by simp [absSumDef_22]

theorem witt_subspace_eq_zero_lem_262 : coeffAbsSumDef p 0 = 0 := by rw [coeffAbsSumDef, coeff_eq_zero_lem_64 hp.out.ne_zero]

theorem witt_subspace_eq_lem_1512 : coeffAbsSumDef p 1 = 1 := by
  rw [coeffAbsSumDef, sumDef_376, Finset.sum_range_one]
  simp

theorem coeff_eq_lem_442 {m J : ℕ} (h : m < p ^ J) :
    (sumDef_376 p (fun _ => (1 : ℚ_[p])) J).coeff m = coeffAbsSumDef p m := by
  obtain ⟨q, hq⟩ := core_arithmetic_dvd_lem_182 (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)
  rw [coeffAbsSumDef, ← sub_eq_zero, ← coeff_sub, hq, coeff_X_pow_mul']
  simp

theorem abs_sum_le_lem_186 (m : ℕ) : m * absSumDef_22 p m = ∑ i ∈ Finset.range (m + 1), absSumDef_22 p i * coeffAbsSumDef p (m - i) := by
  rcases m with _ | n
  · simp [witt_subspace_eq_zero_lem_262]
  have hn : (n : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
  rw [Finset.sum_range_succ, Nat.sub_self, witt_subspace_eq_zero_lem_262, mul_zero, add_zero, Finset.sum_range, absSumDef_22]
  push_cast
  exact mul_div_cancel₀ _ hn

theorem coeff_lt_lem_18 : absSumDef_22 p 1 = 1 := by
  simpa [Finset.sum_range_succ, witt_subspace_eq_zero_lem_100, witt_subspace_eq_zero_lem_262, witt_subspace_eq_lem_1512] using abs_sum_le_lem_186 (p := p) 1

theorem coeff_eq_lem_146 {N J : ℕ} (h : N ≤ p ^ J) : CoreArithmeticNs3874 N (core_arithmetic_prop_lem_2 (absSumDef_22 p) N) (sumDef_376 p (fun _ => 1) J) :=
  core_arithmetic_prop_of_coeff_sum_lem_6 fun m hm => by
    rw [abs_sum_le_lem_186, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun i _ => by rw [coeff_eq_lem_442 (by omega)]

theorem witt_subspace_eq_lem_1170 (N : ℕ) :
    CoreArithmeticNs3874 N (core_arithmetic_prop_lem_2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine core_arithmetic_prop_of_coeff_sum_lem_6 fun m _ => ?_
  rcases m with _ | m
  · simp
  rw [Finset.sum_eq_single_of_mem (m, 1) (by simp)]
  · have hf : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    rw [coeff_natCast_mul, coeff_X_one, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rintro ⟨i, j⟩ hij coeff_ne_zero_of_val_lem
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [coeff_natCast_mul, coeff_X, if_neg, mul_zero, mul_zero]
    rintro rfl
    exact coeff_ne_zero_of_val_lem (by simp only [Prod.mk.injEq, and_true]; omega)

theorem witt_subspace_eq_lem_1480 (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  have hf : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have hp0 : (p : ℚ_[p]) ^ n ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.out.ne_zero)
  have core_arithmetic_eq_lem_15176 : padicValNat p (n + 1).factorial < n + 1 :=
    padicValNat_factorial_lt_of_ne_zero p n.succ_ne_zero
  refine ⟨⟨(p : ℚ_[p]) ^ n / (n + 1).factorial, ?_⟩, rfl⟩
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul hp0 (inv_ne_zero hf),
    Padic.valuation_inv, Padic.valuation_pow, Padic.valuation_p, Padic.valuation_natCast]
  omega

theorem witt_subspace_eq_lem_1674 (N : ℕ) : ∃ E : ℤ_[p][X],
    core_arithmetic_prop_lem_2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) =
      1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  choose e he using witt_subspace_eq_lem_1480 (p := p)
  refine ⟨∑ i ∈ Finset.range N, C (e i) * X ^ (i + 1), ?_⟩
  rw [core_arithmetic_prop_lem_2, Finset.sum_range_succ', Polynomial.map_sum, Finset.mul_sum, add_comm]
  congr 1
  · simp
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, PadicInt.algebraMap_apply, he,
    ← C_eq_natCast, ← mul_assoc, ← C_mul, ← mul_div_assoc, ← pow_succ']

theorem witt_subspace_dvd_lem_10 (N : ℕ) : X ^ (N + 1) ∣ core_arithmetic_prop_lem_2 (absSumDef_22 p) (N + 1) ^ p -
    expand ℚ_[p] p (core_arithmetic_prop_lem_2 (absSumDef_22 p) (N + 1)) * core_arithmetic_prop_lem_2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have h0 : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have h1 : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have hS : (p : ℚ_[p][X]) * (sumDef_376 p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) +
      (p : ℚ_[p][X]) * X = (p : ℚ_[p][X]) * sumDef_376 p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [sumDef_376, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp,
      ← pow_mul, ← pow_succ', pow_zero, pow_one, mul_add]
  have hR := ((coeff_eq_lem_146 h0).comp 1 hp.out.ne_zero).mul (witt_subspace_eq_lem_1170 (p := p) (N + 1))
  rw [hS, map_one, one_mul, ← expand_eq_comp_X_pow] at hR
  refine ((coeff_eq_lem_146 h1).pow p).convex_measure_mem_lem_14 hR ?_ ?_
  · simp only [coeff_zero_eq_eval_zero, eval_pow, eval_mul, expand_eval, zero_pow hp.out.ne_zero]
    simp [← coeff_zero_eq_eval_zero, coeff_eq_lem_946 _ (by omega : 0 < N + 1), witt_subspace_eq_zero_lem_100]
  · simp [coeff_eq_zero_lem_64 hp.out.ne_zero]

theorem witt_subspace_dvd_lem (B : ℤ_[p][X]) :
    ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  obtain ⟨D, hD⟩ : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand,
      ZMod.expand_card, sub_self, coeff_zero]
  refine ⟨D, ?_⟩
  rw [← C_eq_natCast, ← hD]
  ring

theorem witt_subspace_eq_lem_3260 (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = absSumDef_22 p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = absSumDef_22 p (n + 1) := by
  obtain ⟨E, hE⟩ := witt_subspace_eq_lem_1674 (p := p) (n + 1)
  obtain ⟨D, hD⟩ := witt_subspace_dvd_lem (core_arithmetic_prop_lem_2 b (n + 1))
  set a := absSumDef_22 p (n + 1)
  set B : ℚ_[p][X] := core_arithmetic_prop_lem_2 (absSumDef_22 p) (n + 1) with hB
  have val_fld_3706 : (core_arithmetic_prop_lem_2 b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [poly_eq_lem_128]
    exact Finset.sum_congr rfl fun i hi => by
      beta_reduce
      rw [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hF : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_natCast, map_expand, val_fld_3706] using
      congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
  have hT : X ^ (n + 2) ∣
      (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_pow, ← coeff_zero_eq_eval_zero, hB,
        coeff_eq_lem_946 _ n.succ_pos, witt_subspace_eq_zero_lem_100]
      simp
    refine ⟨(p : ℚ_[p][X]) * C a * B' + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have hX : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul]
    exact (pow_dvd_pow X (by nlinarith [hp.out.two_le])).mul_left _
  have hA := witt_subspace_dvd_lem_10 (p := p) (n + 1)
  rw [hE, coeff_sum_lt_lem_12, map_add, ← hB] at hA
  have hP : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (core_arithmetic_prop_lem_2 b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert (dvd_sub hA hT).add (hX.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap _ _)))
      using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, val_fld_3706, hF]
    ring
  have hc := X_pow_dvd_iff.1 hP (n + 1) (by omega)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one,
    mul_eq_zero] at hc
  exact ⟨_, (sub_eq_zero.1 (hc.resolve_left (by exact_mod_cast hp.out.ne_zero))).symm⟩

theorem abs_exists_lem_92 (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = absSumDef_22 p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨1, by rw [witt_subspace_eq_zero_lem_100, PadicInt.coe_one]⟩
    choose! b hb using ih
    exact witt_subspace_eq_lem_3260 n b hb

variable (p) in
theorem witt_subspace_eq_lem_3004 : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, CoreArithmeticNs3874 (p ^ J) (core_arithmetic_prop_lem_2 b (p ^ J)) (sumDef_376 p (fun _ => 1) J) := by
  choose b hb using abs_exists_lem_92 (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans witt_subspace_eq_zero_lem_100), Subtype.ext ((hb 1).trans coeff_lt_lem_18), fun J => ?_⟩
  refine CoreArithmeticNs3874.matrix_linear_prop_of_mvpoly_poly_lem (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [poly_eq_lem_128, core_arithmetic_eq_lem_25404, map_one, PadicInt.algebraMap_apply, hb] using
    coeff_eq_lem_146 (le_refl (p ^ J))

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648
