module
public import Proofs.Weierstrass.WeierstrassPrimeNorm

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma norm_lt_lem_7 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (Padic.nonarchimedean a b).trans_lt (max_lt ha hb)

private lemma norm_lt_lem_21 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 :=
  sub_eq_add_neg a b ▸ norm_lt_lem_7 ha (by rwa [norm_neg])

private lemma norm_lt_lem_14 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans_lt hb

private lemma aux_le_lem_9835 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb

private lemma norm_le_lem_7 (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) n

private lemma norm_lt_lem_2 {a : ℚ_[p]} (ha : ‖a‖ < 1) : ‖a ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg a) ha two_ne_zero

private lemma iff_of_weierstrass_lem (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) :
    (W.baseChange ℚ_[p]).toAffine.Equation x y ↔
      y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  simp [Affine.equation_iff, baseChange, PadicInt.algebraMap_apply]

theorem aux_lem_5720 : weierstrassPrimeNormDef_5 := by
  intro p _ W x₀ y₀ x y h₀ h hs hX
  rw [iff_of_weierstrass_lem] at h₀ h
  obtain ⟨hx₀, h_step_16711, h_step_36299⟩ := hs
  have h₁ : ‖(W.a₁ : ℚ_[p])‖ ≤ 1 := W.a₁.norm_le_one
  have h₂ : ‖(W.a₂ : ℚ_[p])‖ ≤ 1 := W.a₂.norm_le_one
  have hA : ‖(W.a₂ : ℚ_[p]) + 3 * x₀‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (max_le h₂ (aux_le_lem_9835 (norm_le_lem_7 3) hx₀))
  have hc : ‖(W.a₁ : ℚ_[p]) * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃)‖ < 1 :=
    norm_lt_lem_7 (norm_lt_lem_14 h₁ hX) h_step_16711
  have hY : ‖y - y₀‖ < 1 := by
    by_contra hY
    replace hY := not_lt.1 hY
    have hsum : ‖y - y₀ + (W.a₁ * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃))‖ = ‖y - y₀‖ := by
      rw [Padic.add_eq_max_of_ne (hc.trans_le hY).ne', max_eq_left (hc.trans_le hY).le]
    have hrhs : ‖(x - x₀) * ((x - x₀) ^ 2 + (W.a₂ + 3 * x₀) * (x - x₀) -
        (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)))‖ < 1 := by
      rw [mul_comm]
      exact norm_lt_lem_14
        (norm_lt_lem_21 (norm_lt_lem_7 (norm_lt_lem_2 hX) (norm_lt_lem_14 hA hX)) h_step_36299).le hX
    have hlhs : (y - y₀) * (y - y₀ + (W.a₁ * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃))) =
        (x - x₀) * ((x - x₀) ^ 2 + (W.a₂ + 3 * x₀) * (x - x₀) -
          (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄))) := by
      linear_combination h - h₀
    rw [← hlhs, norm_mul, hsum] at hrhs
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_add_cancel x x₀]
    exact (Padic.nonarchimedean _ _).trans (max_le hX.le hx₀)
  · rw [show 2 * y + W.a₁ * x + W.a₃ =
        (2 * y₀ + W.a₁ * x₀ + W.a₃) + (2 * (y - y₀) + W.a₁ * (x - x₀)) by ring]
    exact norm_lt_lem_7 h_step_16711
      (norm_lt_lem_7 (norm_lt_lem_14 (norm_le_lem_7 2) hY) (norm_lt_lem_14 h₁ hX))
  · rw [show W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) =
        (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) + (W.a₁ * (y - y₀) -
          2 * ((W.a₂ + 3 * x₀) * (x - x₀)) - 3 * (x - x₀) ^ 2) by ring]
    refine norm_lt_lem_7 h_step_36299 (norm_lt_lem_21 (norm_lt_lem_21 (norm_lt_lem_14 h₁ hY) ?_) ?_)
    · exact norm_lt_lem_14 (norm_le_lem_7 2) (norm_lt_lem_14 hA hX)
    · exact norm_lt_lem_14 (norm_le_lem_7 3) (norm_lt_lem_2 hX)

end AuxNs3019
