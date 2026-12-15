module
public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma norm_lt_lem_20 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (Padic.nonarchimedean a b).trans_lt (max_lt ha hb)

private lemma norm_le_lem_698 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 :=
  sub_eq_add_neg a b ▸ norm_lt_lem_20 ha (by rwa [norm_neg])

private lemma norm_le_lem_548 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans_lt hb

private lemma padic_norm_le_lem_14 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb

private lemma norm_le_lem_14 (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) n

private lemma norm_iff_lem_8 {a : ℚ_[p]} (ha : ‖a‖ < 1) : ‖a ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg a) ha two_ne_zero

private lemma abelian_heights_iff_lem_2 (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) :
    (W.baseChange ℚ_[p]).toAffine.Equation x y ↔
      y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  simp [Affine.equation_iff, baseChange, PadicInt.algebraMap_apply]

theorem abelian_heights_eq_lem_538 : IsPrimeNormLtPred4 := by
  intro p _ W x₀ y₀ x y h₀ h hs hX
  rw [abelian_heights_iff_lem_2] at h₀ h
  obtain ⟨hx₀, h_lt_hyp_644, h_ne_zero_hyp_1302⟩ := hs
  have h₁ : ‖(W.a₁ : ℚ_[p])‖ ≤ 1 := W.a₁.norm_le_one
  have h₂ : ‖(W.a₂ : ℚ_[p])‖ ≤ 1 := W.a₂.norm_le_one
  have hA : ‖(W.a₂ : ℚ_[p]) + 3 * x₀‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (max_le h₂ (padic_norm_le_lem_14 (norm_le_lem_14 3) hx₀))
  have hc : ‖(W.a₁ : ℚ_[p]) * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃)‖ < 1 :=
    norm_lt_lem_20 (norm_le_lem_548 h₁ hX) h_lt_hyp_644
  have hY : ‖y - y₀‖ < 1 := by
    by_contra hY
    replace hY := not_lt.1 hY
    have hsum : ‖y - y₀ + (W.a₁ * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃))‖ = ‖y - y₀‖ := by
      rw [Padic.add_eq_max_of_ne (hc.trans_le hY).ne', max_eq_left (hc.trans_le hY).le]
    have hrhs : ‖(x - x₀) * ((x - x₀) ^ 2 + (W.a₂ + 3 * x₀) * (x - x₀) -
        (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)))‖ < 1 := by
      rw [mul_comm]
      exact norm_le_lem_548
        (norm_le_lem_698 (norm_lt_lem_20 (norm_iff_lem_8 hX) (norm_le_lem_548 hA hX)) h_ne_zero_hyp_1302).le hX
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
    exact norm_lt_lem_20 h_lt_hyp_644
      (norm_lt_lem_20 (norm_le_lem_548 (norm_le_lem_14 2) hY) (norm_le_lem_548 h₁ hX))
  · rw [show W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) =
        (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) + (W.a₁ * (y - y₀) -
          2 * ((W.a₂ + 3 * x₀) * (x - x₀)) - 3 * (x - x₀) ^ 2) by ring]
    refine norm_lt_lem_20 h_ne_zero_hyp_1302 (norm_le_lem_698 (norm_le_lem_698 (norm_le_lem_548 h₁ hY) ?_) ?_)
    · exact norm_le_lem_548 (norm_le_lem_14 2) (norm_le_lem_548 hA hX)
    · exact norm_le_lem_548 (norm_le_lem_14 3) (norm_iff_lem_8 hX)

end Corollaries
