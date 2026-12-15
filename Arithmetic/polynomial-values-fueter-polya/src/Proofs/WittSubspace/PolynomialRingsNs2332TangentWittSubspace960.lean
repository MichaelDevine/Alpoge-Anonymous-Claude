module

public import Proofs.PolynomialRings.PolynomialRingsNs2332PolynomialRings548

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
open MvPolynomial Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Arithmetic2.TorusFourierNs28.Frames2

namespace WittSubspaceTangentNs


def wittSubspaceDef_960 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![4, 5, 6] i)

def wittSubspaceDef_352 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![1, 2, 3] i)

def wittSubspaceDef_964 (i : Fin 3) : Fin 2 ⊕ Fin 10 := .inr (![7, 8, 9] i)

def mvpolyPolyMvpolyDef (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) : ℚ := d 0 i * d 1 j - d 0 j * d 1 i

theorem witt_subspace_lt_lem_160 (c : Fin 3) (t : Fin 2) : mvpolyPolyWeightedHomogDef_2 c (polynomialRingsDef_548 c t) = .inl t := by
  fin_cases c <;> fin_cases t <;> rfl

theorem witt_subspace_lt_lem_36 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : polynomialRingsDef_914 c x x₀ (mvpolyPolyWeightedHomogDef_2 c i) = x i := by
  fin_cases c <;> fin_cases i <;> simp [polynomialRingsDef_914, mvpolyPolyWeightedHomogDef_2, polynomialRingsDef_548]

theorem witt_subspace_lt_lem_34 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : polynomialRingsDef_914 c x x₀ (wittSubspaceDef_960 i) = x i + 1 := by
  fin_cases i <;> simp [polynomialRingsDef_914, wittSubspaceDef_960]

theorem witt_subspace_lt_lem_116 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) : polynomialRingsDef_914 c x x₀ (wittSubspaceDef_352 i) = x i - x₀ i := by
  fin_cases i <;> simp [polynomialRingsDef_914, wittSubspaceDef_352]

theorem witt_subspace_eq_lem_1518 (c i : Fin 3) (x x₀ : Fin 3 → ℤ) :
    polynomialRingsDef_914 c x x₀ (wittSubspaceDef_964 i) = x i - x₀ i + 1 := by
  fin_cases i <;> simp [polynomialRingsDef_914, wittSubspaceDef_964]

section Tangent
variable {c : Fin 3} {z : Fin 4 → ℚ} {X : Fin 2 ⊕ Fin 10 → ℚ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ}

theorem witt_subspace_eq_lem_592 (h : IsMatrixLinearEqZeroPred40 (mvpolyPolyDef_1378 c) z X v) (s : Fin 2) (i : Fin 3) :
    v s (wittSubspaceDef_960 i) = v s (mvpolyPolyWeightedHomogDef_2 c i) ∧ v s (wittSubspaceDef_352 i) = v s (mvpolyPolyWeightedHomogDef_2 c i) ∧
      v s (wittSubspaceDef_964 i) = v s (mvpolyPolyWeightedHomogDef_2 c i) := by
  have e1 := h.2.2.2 s 1; have e2 := h.2.2.2 s 2; have matrix_linear_eq_lem_9940 := h.2.2.2 s 3
  have matrix_linear_eq_lem_662 := h.2.2.2 s 4; have matrix_linear_eq_lem_8308 := h.2.2.2 s 5; have core_arithmetic_eq_lem_18972 := h.2.2.2 s 6
  have h_eq_hyp_5750 := h.2.2.2 s 7; have witt_subspace_eq_lem_2668 := h.2.2.2 s 8; have core_arithmetic_eq_lem_2660 := h.2.2.2 s 9
  simp [mvpolyPolyDef_1378, pderiv_X, Pi.single_apply, mul_sub, Finset.sum_sub_distrib] at e1 e2 matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662 matrix_linear_eq_lem_8308 core_arithmetic_eq_lem_18972 h_eq_hyp_5750 witt_subspace_eq_lem_2668 core_arithmetic_eq_lem_2660
  fin_cases i <;> simp [wittSubspaceDef_960, wittSubspaceDef_352, wittSubspaceDef_964] <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem deriv_sum_eq_zero_lem_2 (h : IsMatrixLinearEqZeroPred40 (mvpolyPolyDef_1378 c) z X v) (s : Fin 2) :
    ∑ i, X (mvpolyPolyWeightedHomogDef_2 c i) * v s (mvpolyPolyWeightedHomogDef_2 c i) = 0 := by
  have := h.2.2.2 s 0
  fin_cases c <;> simp [mvpolyPolyDef_1378, mvpolyPolyWeightedHomogDef_2, pderiv_X, Pi.single_apply, Fintype.sum_sum_type,
    Fin.sum_univ_succ] at this ⊢ <;> linarith

end Tangent

theorem witt_subspace_eq_of_sum_lem_10 (c : Fin 3) (y : Fin 3 → ℚ) (d : Fin 2 → Fin 3 → ℚ)
    (h_supp_mem_hyp_54 : ∀ s t, d s (polynomialRingsDef_548 c t) = if s = t then 1 else 0) (hsum : ∀ s, ∑ i, y i * d s i = 0) (k : Fin 3) :
    mvpolyPolyMvpolyDef d (polynomialRingsDef_548 k 0) (polynomialRingsDef_548 k 1) * y c = y k ∨ mvpolyPolyMvpolyDef d (polynomialRingsDef_548 k 0) (polynomialRingsDef_548 k 1) * y c = -y k := by
  have h0 := hsum 0
  have h1 := hsum 1
  have complex_analytic_eq_lem_176 := h_supp_mem_hyp_54 0 0
  have core_arithmetic_eq_zero_lem_560 := h_supp_mem_hyp_54 0 1
  have complex_analytic_eq_lem_314 := h_supp_mem_hyp_54 1 0
  have h_step_hyp_35508 := h_supp_mem_hyp_54 1 1
  simp only [Fin.sum_univ_three] at h0 h1
  fin_cases c <;> fin_cases k <;> simp [polynomialRingsDef_548] at complex_analytic_eq_lem_176 core_arithmetic_eq_zero_lem_560 complex_analytic_eq_lem_314 h_step_hyp_35508 ⊢ <;>
    simp only [mvpolyPolyMvpolyDef, complex_analytic_eq_lem_176, core_arithmetic_eq_zero_lem_560, complex_analytic_eq_lem_314, h_step_hyp_35508] at h0 h1 ⊢ <;>
    first
    | (left; linear_combination h0) | (left; linear_combination -h0) | (left; linear_combination h1)
    | (left; linear_combination -h1) | (right; linear_combination h0) | (right; linear_combination -h0)
    | (right; linear_combination h1) | (right; linear_combination -h1) | (left; ring)

theorem witt_subspace_eq_lem_3126 (X : Fin 2 ⊕ Fin 10 → ℚ) (v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ) (p q : Fin 2 ⊕ Fin 10)
    (d : Fin 2 → Fin 3 → ℚ) (i j : Fin 3) (hp : ∀ s, v s p = d s i) (hq : ∀ s, v s q = d s j) :
    matrixDetDef_4 X v ![p, q] = mvpolyPolyMvpolyDef d i j / (X p * X q) := by
  simp [matrixDetDef_4, Matrix.det_fin_two, hp, hq, mvpolyPolyMvpolyDef]
  ring



theorem padic_norm_log_eq_of_prime_lem_2 {n : ℤ} (hn : n ≠ 0) (q : Nat.Primes) :
    -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = (n.natAbs.factorization q : ℝ) * Real.log q := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), Rat.cast_zpow, Rat.cast_natCast, Real.log_zpow,
    padicValRat.of_int, padicValInt, Nat.factorization_def _ q.2]
  push_cast
  simp only [padicValRat.of_nat, Int.cast_natCast]
  ring

theorem padic_norm_log_eq_of_sum_lem {n : ℤ} (hn : n ≠ 0) :
    ∑ᶠ q : Nat.Primes, -Real.log ((padicNorm q (n : ℚ) : ℚ) : ℝ) = Real.log |(n : ℝ)| := by
  rw [finsum_congr (padic_norm_log_eq_of_prime_lem_2 hn)]
  set F : ℕ → ℝ := fun p => (n.natAbs.factorization p : ℝ) * Real.log p with hF
  have hprimes : ∑ᶠ q : Nat.Primes, F q = ∑ᶠ p : ℕ, F p := by
    rw [show (∑ᶠ q : Nat.Primes, F q) = ∑ᶠ q : {p : ℕ | p.Prime}, F q from rfl, finsum_subtype_eq_finsum_cond]
    refine finsum_congr fun p => ?_
    by_cases hp : p.Prime
    · simp [hp]
    · simp [hp, hF, Nat.factorization_eq_zero_of_not_prime _ hp]
  have diff_on_diff_exists_lem_8 : Real.log (n.natAbs : ℝ) = ∑ᶠ p : ℕ, F p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum,
      finsum_eq_sum_of_support_subset _ (s := n.natAbs.factorization.support)]
    intro p hp
    simp only [Function.mem_support, ne_eq, hF] at hp
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h
    exact hp (by simp [h])
  rw [hprimes, ← diff_on_diff_exists_lem_8, Nat.cast_natAbs, Int.cast_abs]

theorem log_abs_le_lem_108 (x : Fin 3 → ℤ) (c : Fin 3) (m : ℕ) (hm : 0 < m) (hnorm : coreArithmeticDef_812 x = m)
    (hmax : ∀ i, |x i| ≤ |x c|) (hc : x c ≠ 0) : Real.log m / 2 - 1 ≤ Real.log |(x c : ℝ)| := by
  have hsq : (m : ℤ) ≤ 3 * x c ^ 2 := by
    have h0 := sq_le_sq.mpr (hmax 0)
    have h1 := sq_le_sq.mpr (hmax 1)
    have h2 := sq_le_sq.mpr (hmax 2)
    simp only [coreArithmeticDef_812, dotProduct, Fin.sum_univ_three] at hnorm
    nlinarith
  have h_le_hyp_10182 : (m : ℝ) ≤ 3 * |(x c : ℝ)| ^ 2 := by
    rw [sq_abs]
    exact_mod_cast hsq
  have habs : 0 < |(x c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have diff_on_diff_exists_lem_8 := Real.log_le_log (by exact_mod_cast hm) h_le_hyp_10182
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at diff_on_diff_exists_lem_8
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  push_cast at diff_on_diff_exists_lem_8
  linarith


theorem log_abs_exists_lem {c : Fin 3} {x x₀ : Fin 3 → ℤ} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (h_eq_hyp_3334 : ∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (hcols : ∀ s i, v s (wittSubspaceDef_352 i) = d s i ∧ v s (wittSubspaceDef_964 i) = d s i) {i j : Fin 3}
    (hD : mvpolyPolyMvpolyDef d i j = 1 ∨ mvpolyPolyMvpolyDef d i j = -1) :
    ∃ I, matrixDetDef_4 (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v I ≠ 0 ∧
      -(2 * Real.log ρ) ≤ Real.log |((matrixDetDef_4 (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v I : ℚ) : ℝ)| := by
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ (polynomialRingsDef_914 c x x₀ p : ℚ) ≠ 0 ∧
      |((polynomialRingsDef_914 c x x₀ p : ℚ) : ℝ)| ≤ ρ := by
    intro i
    by_cases h : x i - x₀ i = 0
    · refine ⟨wittSubspaceDef_964 i, fun s => (hcols s i).2, ?_, ?_⟩
      · rw [witt_subspace_eq_lem_1518, h]; norm_num
      · rw [witt_subspace_eq_lem_1518, h]; norm_num; exact hρ
    · refine ⟨wittSubspaceDef_352 i, fun s => (hcols s i).1, ?_, ?_⟩
      · rw [witt_subspace_lt_lem_116]; exact_mod_cast h
      · rw [witt_subspace_lt_lem_116, Rat.cast_intCast]; exact h_eq_hyp_3334 i
  obtain ⟨p, hp, hp0, h_step_hyp_24210⟩ := entry i
  obtain ⟨p', hp', h_le_hyp_9426, h_step_hyp_34104⟩ := entry j
  refine ⟨![p, p'], ?_, ?_⟩
  · rw [witt_subspace_eq_lem_3126 _ _ p p' d i j hp hp']
    refine div_ne_zero ?_ (mul_ne_zero hp0 h_le_hyp_9426)
    rcases hD with h | h <;> rw [h] <;> norm_num
  · rw [witt_subspace_eq_lem_3126 _ _ p p' d i j hp hp', Rat.cast_div, Rat.cast_mul, abs_div, abs_mul]
    have hm : |((mvpolyPolyMvpolyDef d i j : ℚ) : ℝ)| = 1 := by rcases hD with h | h <;> rw [h] <;> norm_num
    have ha : 0 < |((polynomialRingsDef_914 c x x₀ p : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast hp0)
    have hb : 0 < |((polynomialRingsDef_914 c x x₀ p' : ℚ) : ℝ)| := abs_pos.mpr (by exact_mod_cast h_le_hyp_9426)
    rw [hm, one_div, Real.log_inv, neg_le_neg_iff]
    calc Real.log (|((polynomialRingsDef_914 c x x₀ p : ℚ) : ℝ)| * |((polynomialRingsDef_914 c x x₀ p' : ℚ) : ℝ)|)
        ≤ Real.log (ρ * ρ) := Real.log_le_log (mul_pos ha hb) (mul_le_mul h_step_hyp_24210 h_step_hyp_34104 hb.le (by linarith))
      _ = 2 * Real.log ρ := by rw [Real.log_mul (by positivity) (by positivity)]; ring

theorem padic_norm_exists_of_prime_lem {c : Fin 3} {x x₀ : Fin 3 → ℤ} {v : Fin 2 → Fin 2 ⊕ Fin 10 → ℚ} {d : Fin 2 → Fin 3 → ℚ}
    (q : Nat.Primes) (hcols : ∀ s i, v s (mvpolyPolyWeightedHomogDef_2 c i) = d s i ∧ v s (wittSubspaceDef_960 i) = d s i) {i j k : Fin 3}
    (hk : ¬ (q : ℤ) ∣ x k) (hD : mvpolyPolyMvpolyDef d i j * x c = x k ∨ mvpolyPolyMvpolyDef d i j * x c = -x k) :
    ∃ J, matrixDetDef_4 (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (polynomialRingsDef_914 c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (matrixDetDef_4 (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have entry : ∀ i, ∃ p : Fin 2 ⊕ Fin 10, (∀ s, v s p = d s i) ∧ padicNorm q (polynomialRingsDef_914 c x x₀ p : ℚ) = 1 := by
    intro i
    by_cases h : (q : ℤ) ∣ x i
    · refine ⟨wittSubspaceDef_960 i, fun s => (hcols s i).2, ?_⟩
      rw [witt_subspace_lt_lem_34, padicNorm.int_eq_one_iff]
      intro h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) ((Int.dvd_add_right h).mp h1)
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    · exact ⟨mvpolyPolyWeightedHomogDef_2 c i, fun s => (hcols s i).1, by rw [witt_subspace_lt_lem_36, padicNorm.int_eq_one_iff]; exact h⟩
  have coeff_ne_zero_of_val_lem : ∀ r : ℚ, padicNorm q r = 1 → r ≠ 0 := fun r hr h0 => by simp [h0] at hr
  have schemes_curves_mem_lem_272 : padicNorm q (x k : ℚ) = 1 := (padicNorm.int_eq_one_iff _).mpr hk
  have h_step_hyp_22058 : padicNorm q (mvpolyPolyMvpolyDef d i j) * padicNorm q (x c : ℚ) = 1 := by
    rw [← padicNorm.mul]
    rcases hD with h | h <;> rw [h]
    · exact schemes_curves_mem_lem_272
    · rw [padicNorm.neg]; exact schemes_curves_mem_lem_272
  have hm0 : mvpolyPolyMvpolyDef d i j ≠ 0 := fun h0 => by simp [h0] at h_step_hyp_22058
  obtain ⟨p, hp, hp1⟩ := entry i
  obtain ⟨p', hp', h_step_hyp_40202⟩ := entry j
  refine ⟨![p, p'], ?_, ?_, ?_⟩
  · rw [witt_subspace_eq_lem_3126 _ _ p p' d i j hp hp']
    exact div_ne_zero hm0 (mul_ne_zero (coeff_ne_zero_of_val_lem _ hp1) (coeff_ne_zero_of_val_lem _ h_step_hyp_40202))
  · intro s
    fin_cases s
    · exact hp1
    · exact h_step_hyp_40202
  · rw [witt_subspace_eq_lem_3126 _ _ p p' d i j hp hp', padicNorm.div, padicNorm.mul, hp1, h_step_hyp_40202, mul_one, div_one]
    exact h_step_hyp_22058

theorem padic_norm_log_eq_of_prime_lem (q : Nat.Primes) {a b : ℚ} (hb : b ≠ 0) (h : padicNorm q a * padicNorm q b = 1) :
    Real.log ((padicNorm q a : ℚ) : ℝ) = -Real.log ((padicNorm q b : ℚ) : ℝ) := by
  have : Fact (q : ℕ).Prime := ⟨q.2⟩
  have ha : ((padicNorm q a : ℚ) : ℝ) ≠ 0 := by
    intro h0
    have : padicNorm q a = 0 := by exact_mod_cast h0
    simp [this] at h
  have hb' : ((padicNorm q b : ℚ) : ℝ) ≠ 0 := by
    have : padicNorm q b ≠ 0 := fun h0 => hb (padicNorm.zero_of_padicNorm_eq_zero h0)
    exact_mod_cast this
  rw [eq_neg_iff_add_eq_zero, ← Real.log_mul ha hb', ← Rat.cast_mul, h, Rat.cast_one, Real.log_one]

end WittSubspaceTangentNs

open WittSubspaceTangentNs in
theorem witt_subspace_eq_lem_1520 : WittSubspaceTangentNs := by
  intro c m x x₀ ρ hm hρ hnorm hcont hmax h_eq_hyp_3334 v core_arithmetic_eq_lem_15176
  set d : Fin 2 → Fin 3 → ℚ := fun s i => v s (mvpolyPolyWeightedHomogDef_2 c i) with hd
  have h_supp_mem_hyp_54 : ∀ s t, d s (polynomialRingsDef_548 c t) = if s = t then 1 else 0 := fun s t => by
    simp only [hd, witt_subspace_lt_lem_160]
    exact core_arithmetic_eq_lem_15176.2.2.1 s t
  have hsum : ∀ s, ∑ i, (x i : ℚ) * d s i = 0 := fun s => by
    simpa [hd, witt_subspace_lt_lem_36] using deriv_sum_eq_zero_lem_2 core_arithmetic_eq_lem_15176 s
  have hc : x c ≠ 0 := by
    intro h0
    have hz : ∀ i, x i = 0 := fun i => abs_nonpos_iff.mp (by simpa [h0] using hmax i)
    simp [coreArithmeticDef_812, dotProduct, hz] at hnorm
    omega
  have hcols : ∀ s i, v s (mvpolyPolyWeightedHomogDef_2 c i) = d s i ∧ v s (wittSubspaceDef_960 i) = d s i ∧ v s (wittSubspaceDef_352 i) = d s i ∧
      v s (wittSubspaceDef_964 i) = d s i := fun s i => by
    obtain ⟨h1, h2, h3⟩ := witt_subspace_eq_lem_592 core_arithmetic_eq_lem_15176 s i
    exact ⟨rfl, h1, h2, h3⟩
  have h_step_hyp_3686 := witt_subspace_eq_of_sum_lem_10 c (fun i => (x i : ℚ)) d h_supp_mem_hyp_54 hsum c
  have hc' : (x c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hD1 : mvpolyPolyMvpolyDef d (polynomialRingsDef_548 c 0) (polynomialRingsDef_548 c 1) = 1 ∨ mvpolyPolyMvpolyDef d (polynomialRingsDef_548 c 0) (polynomialRingsDef_548 c 1) = -1 := by
    rcases h_step_hyp_3686 with h | h
    · exact Or.inl ((mul_eq_right₀ hc').mp h)
    · exact Or.inr (mul_right_cancel₀ hc' (by rw [h]; ring))
  obtain ⟨I, hI0, hI⟩ := log_abs_exists_lem hρ h_eq_hyp_3334 (fun s i => ⟨(hcols s i).2.2.1, (hcols s i).2.2.2⟩) hD1
  have hprime : ∀ q : Nat.Primes, ∃ J, matrixDetDef_4 (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v J ≠ 0 ∧
      (∀ s, padicNorm q (polynomialRingsDef_914 c x x₀ (J s) : ℚ) = 1) ∧
      padicNorm q (matrixDetDef_4 (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v J) * padicNorm q (x c : ℚ) = 1 := by
    intro q
    obtain ⟨k, hk⟩ : ∃ k, ¬ (q : ℤ) ∣ x k := by
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      have h1 : (q : ℤ) ∣ coreArithmeticDef_150 x := Finset.dvd_gcd fun k _ => core_arithmetic_eq_lem_7230 k
      rw [hcont] at h1
      have h2 : (q : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h1
      exact q.2.one_lt.ne' (by exact_mod_cast h2)
    have hD := witt_subspace_eq_of_sum_lem_10 c (fun i => (x i : ℚ)) d h_supp_mem_hyp_54 hsum k
    exact padic_norm_exists_of_prime_lem q (fun s i => ⟨(hcols s i).1, (hcols s i).2.1⟩) hk hD
  choose b polynomial_rings_eq_lem_496 h_step_hyp_16606 h_step_hyp_60170 using hprime
  refine ⟨I, b, hI0, polynomial_rings_eq_lem_496, ?_⟩
  have hnot : ∀ q : Nat.Primes, ¬ ∃ s, padicNorm q (polynomialRingsDef_914 c x x₀ (b q s) : ℚ) ≠ 1 :=
    fun q ⟨s, hs⟩ => hs (h_step_hyp_16606 q s)
  have h_abs_hyp_36 : ∀ q : Nat.Primes, Real.log ((padicNorm q (matrixDetDef_4 (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v (b q))
      : ℚ) : ℝ) = -Real.log ((padicNorm q (x c : ℚ) : ℚ) : ℝ) := fun q => padic_norm_log_eq_of_prime_lem q hc' (h_step_hyp_60170 q)
  simp only [IsPadicNormLogPrimeExistsPred, hnot, and_false, ite_false, sub_zero, h_abs_hyp_36]
  rw [padic_norm_log_eq_of_sum_lem hc]
  have := log_abs_le_lem_108 x c m hm hnorm hmax hc
  linarith

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
