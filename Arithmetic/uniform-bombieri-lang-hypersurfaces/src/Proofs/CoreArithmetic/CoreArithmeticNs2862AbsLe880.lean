module
public import Proofs.AbelianHeights.CoreArithmeticNs2862Zmod362

public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

open AbcStatement

namespace CoreArithmeticNs2524

lemma abs_le_lem_880 {B : ℤ} (hB : B ≠ 0) : (1 : ℝ) ≤ (B : ℝ) ^ 2 := by
  have h : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
  nlinarith [sq_abs (B : ℝ), abs_nonneg (B : ℝ)]

lemma core_arithmetic_ne_zero_lem_746 {A : ℤ} (hA : Odd A) : A ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk⟩ := hA
  omega

lemma combinatorics_graph_le_lem_2540 {x y : ℝ} (h1 : 1 ≤ x ^ 2 + y ^ 2) (h2 : |x| ≤ 1 / 2) :
    x ^ 2 ≤ 1 / 4 ∧ 3 / 4 ≤ y ^ 2 := by
  have hx : x ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg x, sq_abs x]
  exact ⟨hx, by linarith⟩

lemma core_arithmetic_lt_of_abs_lem {x y : ℝ} {A B : ℤ} (h1 : 1 ≤ x ^ 2 + y ^ 2) (h2 : |x| ≤ 1 / 2)
    (hA : Odd A) : 1 / 4 < (A + B * x) ^ 2 + (B * y) ^ 2 := by
  obtain ⟨-, hy⟩ := combinatorics_graph_le_lem_2540 h1 h2
  by_cases hB : B = 0
  · subst hB
    have hA1 := abs_le_lem_880 (core_arithmetic_ne_zero_lem_746 hA)
    simp only [Int.cast_zero, zero_mul, add_zero]
    nlinarith
  · have hB1 := abs_le_lem_880 hB
    have h_step_hyp_22250 : y ^ 2 ≤ (B : ℝ) ^ 2 * y ^ 2 := le_mul_of_one_le_left (sq_nonneg y) hB1
    nlinarith [sq_nonneg ((A : ℝ) + B * x)]

lemma core_arithmetic_lt_of_abs_lem_4 {x y : ℝ} {A B : ℤ} (h1 : 1 ≤ x ^ 2 + y ^ 2) (h2 : |x| ≤ 1 / 2)
    (hB : Odd B) : (x ^ 2 + y ^ 2) / 4 < (A + B * x) ^ 2 + (B * y) ^ 2 := by
  obtain ⟨hx, hy⟩ := combinatorics_graph_le_lem_2540 h1 h2
  have hB1 := abs_le_lem_880 (core_arithmetic_ne_zero_lem_746 hB)
  have h_step_hyp_22250 : y ^ 2 ≤ (B : ℝ) ^ 2 * y ^ 2 := le_mul_of_one_le_left (sq_nonneg y) hB1
  nlinarith [sq_nonneg ((A : ℝ) + B * x)]

lemma core_arithmetic_eq_lem_3346 (A B : ℤ) (τ : ℂ) :
    Complex.normSq ((A : ℂ) + B * τ) = (A + B * τ.re) ^ 2 + (B * τ.im) ^ 2 := by
  rw [Complex.normSq_apply]
  simp
  ring

lemma abs_le_lem_2436 {Λ : PeriodPair} (h : ArtinGaloisNs2306 Λ) (h0 : Λ.ω₁ ≠ 0) :
    1 ≤ (Λ.ω₂ / Λ.ω₁).re ^ 2 + (Λ.ω₂ / Λ.ω₁).im ^ 2 ∧ |(Λ.ω₂ / Λ.ω₁).re| ≤ 1 / 2 := by
  refine ⟨?_, h.2⟩
  have hn : 1 ≤ ‖Λ.ω₂ / Λ.ω₁‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr h0), one_mul]
    exact h.1
  have hsq := Complex.sq_norm (Λ.ω₂ / Λ.ω₁)
  rw [Complex.normSq_apply] at hsq
  nlinarith [norm_nonneg (Λ.ω₂ / Λ.ω₁)]

lemma core_arithmetic_eq_lem_1730 {p : ℂ} (hp : p ≠ 0) {ω ω₁ ω₂ u c₀ c₁ m n : ℂ}
    (e : m * ω₁ + n * ω₂ = ω / 2 + u * ω / p + (c₀ * ω₁ + c₁ * ω₂) / p) :
    2 * u * ω = (2 * p * m - 2 * c₀) * ω₁ + (2 * p * n - 2 * c₁) * ω₂ - p * ω := by
  have h : 2 * u * ω =
      2 * p * (ω / 2 + u * ω / p + (c₀ * ω₁ + c₁ * ω₂) / p) - p * ω - 2 * (c₀ * ω₁ + c₁ * ω₂) := by
    field_simp
    ring
  rw [h, ← e]
  ring

end CoreArithmeticNs2524

theorem core_arithmetic_eq_lem_954 : CoreArithmeticNs2524 := by
  intro p _ Λ i u a hp h_step_hyp_26672 hu hmem
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.mp hmem
  unfold polynomialRingsDef_88 at e
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h0 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have key := CoreArithmeticNs2524.core_arithmetic_eq_lem_1730 hp0 e
  obtain ⟨h1, h2⟩ := CoreArithmeticNs2524.abs_le_lem_2436 h_step_hyp_26672 h0
  have hω₂ : Λ.ω₂ = Λ.ω₂ / Λ.ω₁ * Λ.ω₁ := by field_simp
  generalize Λ.ω₂ / Λ.ω₁ = τ at h1 h2 hω₂
  have hu2 : Complex.normSq u ≤ 1 / 16 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg u]
  obtain ⟨k, hk⟩ := hp
  have hk' : (p : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero] at key
    have hA : Odd (2 * p * m - 2 * ((a 0).val : ℤ) - p) :=
      ⟨p * m - (a 0).val - k - 1, by linear_combination (-1 : ℤ) * hk'⟩
    have hw : 2 * u = ((2 * p * m - 2 * ((a 0).val : ℤ) - p : ℤ) : ℂ) +
        ((2 * p * n - 2 * ((a 1).val : ℤ) : ℤ) : ℂ) * τ := by
      apply mul_right_cancel₀ h0
      rw [add_mul, mul_assoc _ τ, ← hω₂]
      push_cast
      linear_combination key
    have h4 : Complex.normSq (2 * u) = 4 * Complex.normSq u := by
      simp [Complex.normSq_apply]
      ring
    rw [hw, CoreArithmeticNs2524.core_arithmetic_eq_lem_3346] at h4
    have := CoreArithmeticNs2524.core_arithmetic_lt_of_abs_lem (B := 2 * p * n - 2 * ((a 1).val : ℤ)) h1 h2 hA
    linarith
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at key
    have hB : Odd (2 * p * n - 2 * ((a 1).val : ℤ) - p) :=
      ⟨p * n - (a 1).val - k - 1, by linear_combination (-1 : ℤ) * hk'⟩
    have hw : 2 * u * τ = ((2 * p * m - 2 * ((a 0).val : ℤ) : ℤ) : ℂ) +
        ((2 * p * n - 2 * ((a 1).val : ℤ) - p : ℤ) : ℂ) * τ := by
      apply mul_right_cancel₀ h0
      rw [add_mul, mul_assoc _ τ, mul_assoc _ τ, ← hω₂]
      push_cast
      linear_combination key
    have h4 : Complex.normSq (2 * u * τ) = 4 * Complex.normSq u * Complex.normSq τ := by
      simp [Complex.normSq_apply]
      ring
    have hτ : Complex.normSq τ = τ.re ^ 2 + τ.im ^ 2 := by
      rw [Complex.normSq_apply]
      ring
    rw [hw, CoreArithmeticNs2524.core_arithmetic_eq_lem_3346] at h4
    have := CoreArithmeticNs2524.core_arithmetic_lt_of_abs_lem_4 (A := 2 * p * m - 2 * ((a 0).val : ℤ)) h1 h2 hB
    have hmul := mul_le_mul_of_nonneg_right hu2 (Complex.normSq_nonneg τ)
    nlinarith

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862
