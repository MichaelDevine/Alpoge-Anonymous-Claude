module
public import Proofs.CoreArithmetic.WittSubspaceNs648CoreArithmeticNs3874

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

theorem witt_subspace_eq_zero_lem_100 : absSumDef_22 p 0 = 1 := by rw [absSumDef_22]

theorem witt_subspace_eq_zero_lem_262 : coeffAbsSumDef p 0 = 0 := coeff_eq_zero_lem_64 hp.out.ne_zero _ _

theorem witt_subspace_eq_lem_1512 : coeffAbsSumDef p 1 = 1 := by simp [coeffAbsSumDef, sumDef_376]

theorem coeff_lt_lem_18 : absSumDef_22 p 1 = 1 := by
  rw [absSumDef_22]
  simp [witt_subspace_eq_zero_lem_100, witt_subspace_eq_lem_1512]

theorem coeff_eq_lem_442 {m J : ℕ} (h : m < p ^ J) : (sumDef_376 p (fun _ => (1 : ℚ_[p])) J).coeff m = coeffAbsSumDef p m := by
  have := X_pow_dvd_iff.1 (core_arithmetic_dvd_lem_182 (N := m + 1) hp.out.ne_zero (fun _ => (1 : ℚ_[p])) h
    (Nat.lt_pow_self hp.out.one_lt)) m (Nat.lt_succ_self m)
  rwa [coeff_sub, sub_eq_zero] at this

theorem abs_sum_le_lem_186 (m : ℕ) : m * absSumDef_22 p m = ∑ i ∈ Finset.range (m + 1), absSumDef_22 p i * coeffAbsSumDef p (m - i) := by
  rw [Finset.sum_range_succ, Nat.sub_self, witt_subspace_eq_zero_lem_262, mul_zero, add_zero]
  cases m with
  | zero => simp
  | succ n =>
    rw [absSumDef_22, Finset.sum_range (fun i => absSumDef_22 p i * coeffAbsSumDef p (n + 1 - i))]
    push_cast
    exact mul_div_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

theorem coeff_eq_lem_146 {N J : ℕ} (h : N ≤ p ^ J) : CoreArithmeticNs3874 N (core_arithmetic_prop_lem_2 (absSumDef_22 p) N) (sumDef_376 p (fun _ => 1) J) := by
  refine core_arithmetic_prop_of_coeff_sum_lem_6 fun m hm => ?_
  rw [abs_sum_le_lem_186, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => absSumDef_22 p i * (sumDef_376 p (fun _ => (1 : ℚ_[p])) J).coeff j)]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_eq_lem_442 (by omega)]

theorem witt_subspace_eq_lem_1170 (N : ℕ) :
    CoreArithmeticNs3874 N (core_arithmetic_prop_lem_2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) N) ((p : ℚ_[p][X]) * X) := by
  refine core_arithmetic_prop_of_coeff_sum_lem_6 fun m _ => ?_
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single (m, 1)]
    · have h1 : (m.factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      have h2 : (m : ℚ_[p]) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [Nat.factorial_succ, coeff_natCast_mul, coeff_X_one]
      push_cast
      field_simp
      ring
    · rintro ⟨i, j⟩ hij coeff_ne_zero_of_val_lem
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
      have h2 : 1 ≠ j := by
        rintro rfl
        exact coeff_ne_zero_of_val_lem (by simp at h1 ⊢; omega)
      simp [coeff_natCast_mul, coeff_X, h2]
    · simp

theorem witt_subspace_eq_lem_1480 (n : ℕ) :
    ∃ e : ℤ_[p], (e : ℚ_[p]) = (p : ℚ_[p]) ^ n / (n + 1).factorial := by
  refine ⟨⟨_, ?_⟩, rfl⟩
  have h1 : ((n + 1).factorial : ℚ_[p]) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  have h2 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h3 := padicValNat_factorial_lt_of_ne_zero p (Nat.succ_ne_zero n)
  rw [Padic.norm_le_one_iff_val_nonneg, div_eq_mul_inv, Padic.valuation_mul (pow_ne_zero n h2) (inv_ne_zero h1),
    Padic.valuation_pow, Padic.valuation_inv, Padic.valuation_p, Padic.valuation_natCast]
  simp only [Nat.succ_eq_add_one] at h3
  omega

theorem witt_subspace_eq_lem_1674 (N : ℕ) : ∃ E : ℤ_[p][X],
    core_arithmetic_prop_lem_2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) = 1 + p * E.map (algebraMap ℤ_[p] ℚ_[p]) := by
  induction N with
  | zero => exact ⟨0, by simp [core_arithmetic_prop_lem_2]⟩
  | succ N ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨e, he⟩ := witt_subspace_eq_lem_1480 (p := p) N
    refine ⟨E + C e * X ^ (N + 1), ?_⟩
    have h1 : (p : ℚ_[p]) ^ (N + 1) / (N + 1).factorial = p * e := by rw [he]; ring
    rw [coeff_sum_lt_lem_12, hE, h1]
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, map_mul, map_natCast,
      PadicInt.algebraMap_apply]
    ring

theorem witt_subspace_dvd_lem_10 (N : ℕ) : X ^ (N + 1) ∣ core_arithmetic_prop_lem_2 (absSumDef_22 p) (N + 1) ^ p -
    expand ℚ_[p] p (core_arithmetic_prop_lem_2 (absSumDef_22 p) (N + 1)) * core_arithmetic_prop_lem_2 (fun i => (p : ℚ_[p]) ^ i / i.factorial) (N + 1) := by
  have hN : N + 1 ≤ p ^ N := Nat.lt_pow_self hp.out.one_lt
  have hN' : N + 1 ≤ p ^ (N + 1) := (Nat.lt_pow_self hp.out.one_lt).le
  have h1 := (coeff_eq_lem_146 hN').pow p
  have h2 := ((coeff_eq_lem_146 hN).comp 1 hp.out.ne_zero).mul (witt_subspace_eq_lem_1170 (p := p) (N + 1))
  have e : (p : ℚ_[p][X]) * (sumDef_376 p (fun _ => (1 : ℚ_[p])) N).comp (C 1 * X ^ p) + (p : ℚ_[p][X]) * X =
      (p : ℚ_[p][X]) * sumDef_376 p (fun _ => (1 : ℚ_[p])) (N + 1) := by
    simp only [sumDef_376, Finset.sum_range_succ', sum_comp, map_one, one_mul, pow_comp, X_comp, ← pow_mul, ← pow_succ',
      pow_zero, pow_one, mul_add]
  rw [e, map_one, one_mul, ← expand_eq_comp_X_pow] at h2
  refine h1.convex_measure_mem_lem_14 h2 ?_ ?_
  · rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
    simp [coeff_expand hp.out.pos, coeff_eq_lem_946, witt_subspace_eq_zero_lem_100]
  · rw [coeff_natCast_mul, coeff_eq_zero_lem_64 hp.out.ne_zero, mul_zero]

theorem witt_subspace_dvd_lem (B : ℤ_[p][X]) : ∃ D : ℤ_[p][X], B ^ p = expand ℤ_[p] p B + p * D := by
  have h : C (p : ℤ_[p]) ∣ B ^ p - expand ℤ_[p] p B := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      ← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand, ZMod.expand_card, sub_self, coeff_zero]
  obtain ⟨D, hD⟩ := h
  exact ⟨D, by rw [← map_natCast C, ← hD]; ring⟩

theorem witt_subspace_eq_lem_3260 (n : ℕ) (b : ℕ → ℤ_[p]) (hb : ∀ i < n + 1, (b i : ℚ_[p]) = absSumDef_22 p i) :
    ∃ c : ℤ_[p], (c : ℚ_[p]) = absSumDef_22 p (n + 1) := by
  obtain ⟨E, hE⟩ := witt_subspace_eq_lem_1674 (p := p) (n + 1)
  obtain ⟨D, hD⟩ := witt_subspace_dvd_lem (core_arithmetic_prop_lem_2 b (n + 1))
  set B : ℚ_[p][X] := core_arithmetic_prop_lem_2 (absSumDef_22 p) (n + 1) with hB
  have mvpoly_poly_coeff_eq_lem_106 : (core_arithmetic_prop_lem_2 b (n + 1)).map (algebraMap ℤ_[p] ℚ_[p]) = B := by
    rw [poly_eq_lem_128]
    exact Finset.sum_congr rfl fun i hi => by
      simp only [PadicInt.algebraMap_apply, hb i (Finset.mem_range.1 hi)]
  have hD' : B ^ p = expand ℚ_[p] p B + p * D.map (algebraMap ℤ_[p] ℚ_[p]) := by
    have := congrArg (Polynomial.map (algebraMap ℤ_[p] ℚ_[p])) hD
    simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast, map_expand,
      mvpoly_poly_coeff_eq_lem_106] using this
  set a := absSumDef_22 p (n + 1)
  have h1 : X ^ (n + 2) ∣ (B + C a * X ^ (n + 1)) ^ p - (B ^ p + (p : ℚ_[p][X]) * (C a * X ^ (n + 1))) := by
    obtain ⟨k, hk⟩ := powAddExpansion B (C a * X ^ (n + 1)) p
    obtain ⟨B', hB'⟩ : X ∣ B ^ (p - 1) - 1 := by
      rw [X_dvd_iff, coeff_sub, ← constantCoeff_apply, map_pow, constantCoeff_apply, hB,
        coeff_eq_lem_946 _ (Nat.succ_pos n), witt_subspace_eq_zero_lem_100, one_pow, coeff_one_zero, sub_self]
    refine ⟨(p : ℚ_[p][X]) * B' * C a + k * C a ^ 2 * X ^ n, ?_⟩
    rw [hk]
    linear_combination ((p : ℚ_[p][X]) * C a * X ^ (n + 1)) * hB'
  have h2 : X ^ (n + 2) ∣ expand ℚ_[p] p (C a * X ^ (n + 1)) := by
    rw [map_mul, map_pow, expand_X, ← pow_mul]
    exact Dvd.dvd.mul_left (pow_dvd_pow X (by have := hp.out.two_le; nlinarith)) _
  have h3 := witt_subspace_dvd_lem_10 (p := p) (n + 1)
  rw [hE, coeff_sum_lt_lem_12, map_add, ← hB] at h3
  have h4 : X ^ (n + 2) ∣ (p : ℚ_[p][X]) * (C a * X ^ (n + 1) -
      (expand ℤ_[p] p (core_arithmetic_prop_lem_2 b (n + 1)) * E - D).map (algebraMap ℤ_[p] ℚ_[p])) := by
    convert dvd_add (dvd_sub h3 h1)
      (h2.mul_right (1 + (p : ℚ_[p][X]) * E.map (algebraMap ℤ_[p] ℚ_[p]))) using 1
    rw [Polynomial.map_sub, Polynomial.map_mul, map_expand, mvpoly_poly_coeff_eq_lem_106, hD']
    ring
  have h5 := X_pow_dvd_iff.1 h4 (n + 1) (Nat.lt_succ_self _)
  rw [coeff_natCast_mul, coeff_sub, coeff_map, coeff_C_mul, coeff_X_pow_self, mul_one, mul_eq_zero] at h5
  refine ⟨_, (sub_eq_zero.1 (h5.resolve_left ?_)).symm⟩
  exact_mod_cast hp.out.ne_zero

theorem abs_exists_lem_92 (n : ℕ) : ∃ c : ℤ_[p], (c : ℚ_[p]) = absSumDef_22 p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1, by simp [witt_subspace_eq_zero_lem_100]⟩
    | succ n =>
      choose! b hb using ih
      exact witt_subspace_eq_lem_3260 n b hb

variable (p) in
theorem witt_subspace_eq_lem_3004 : ∃ b : ℕ → ℤ_[p], b 0 = 1 ∧ b 1 = 1 ∧
    ∀ J : ℕ, CoreArithmeticNs3874 (p ^ J) (core_arithmetic_prop_lem_2 b (p ^ J)) (sumDef_376 p (fun _ => 1) J) := by
  choose b hb using abs_exists_lem_92 (p := p)
  refine ⟨b, Subtype.ext ((hb 0).trans witt_subspace_eq_zero_lem_100), Subtype.ext ((hb 1).trans coeff_lt_lem_18), fun J => ?_⟩
  refine CoreArithmeticNs3874.matrix_linear_prop_of_mvpoly_poly_lem (algebraMap ℤ_[p] ℚ_[p]) Subtype.val_injective ?_
  simpa only [poly_eq_lem_128, core_arithmetic_eq_lem_25404, map_one, PadicInt.algebraMap_apply, hb] using coeff_eq_lem_146 (le_refl (p ^ J))

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs648
