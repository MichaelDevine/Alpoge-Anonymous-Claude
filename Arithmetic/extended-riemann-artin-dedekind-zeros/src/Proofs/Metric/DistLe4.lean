module

public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs3964.AuxNs1747

open aux_sym_4249 aux_sym_10020

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_le_lem_270 {x₁ x₂ Φ R : X} {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (h₁ : aux_sym_2804 x₁ ≤ s + ε)
    (h₂ : aux_sym_2804 x₂ ≤ s + ε) (hΦ : dist Φ R ≤ s + ε) (h₁' : s ^ 2 - ε ≤ aux_sym_6129 Φ x₁) (h₂' : s ^ 2 - ε ≤ aux_sym_6129 Φ x₂)
    (hR : aux_sym_6129 R (x₁ ⊞₂ x₂) ≤ aux_sym_2804 (x₁ ⊞₂ x₂) * ε) : dist x₁ x₂ ^ 2 ≤ 8 * ε * (3 * s + 2 * ε + 1) := by
  have hb := aux_lem_27896 Φ x₁ x₂
  have hl : aux_sym_6129 (x₁ ⊞₂ x₂) Φ - aux_sym_6129 (x₁ ⊞₂ x₂) R ≤ aux_sym_2804 (x₁ ⊞₂ x₂) * dist Φ R := dist_le_lem_5 _ _ _
  rw [aux_sym_876 (x₁ ⊞₂ x₂) Φ, aux_sym_876 (x₁ ⊞₂ x₂) R] at hl
  have hn := aux_sym_6881 (x₁ ⊞₂ x₂)
  have hn₁ := aux_sym_6881 x₁
  have hn₂ := aux_sym_6881 x₂
  have key : 2 * (s ^ 2 - ε) ≤ aux_sym_2804 (x₁ ⊞₂ x₂) * (s + 2 * ε) := by nlinarith
  have hd : dist x₁ x₂ ^ 2 = 2 * (aux_sym_2804 x₁ ^ 2 + aux_sym_2804 x₂ ^ 2) - aux_sym_2804 (x₁ ⊞₂ x₂) ^ 2 := by
    rw [dist_lem, aux_eq_lem_15214]; ring
  have hsq : aux_sym_2804 x₁ ^ 2 + aux_sym_2804 x₂ ^ 2 ≤ 2 * (s + ε) ^ 2 := by nlinarith
  rw [hd]
  rcases le_or_gt (s ^ 2) ε with aux_sym_7598 | aux_sym_7598
  · nlinarith
  · have hpos : 0 < s + 2 * ε := by nlinarith
    have aux_sym_969 : (2 * (s ^ 2 - ε)) ^ 2 ≤ (aux_sym_2804 (x₁ ⊞₂ x₂) * (s + 2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) key 2
    have aux_sym_8159 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
        (2 * (s ^ 2 - ε)) ^ 2 := by
      nlinarith [mul_nonneg hε hs, mul_nonneg (mul_nonneg hε hs) hs, mul_nonneg (mul_nonneg hε hε) hs,
        mul_nonneg hε (mul_nonneg hε hε)]
    have hq : 4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1) ≤ aux_sym_2804 (x₁ ⊞₂ x₂) ^ 2 := by
      have h3 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
          aux_sym_2804 (x₁ ⊞₂ x₂) ^ 2 * (s + 2 * ε) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    nlinarith

end aux_sym_10207.AuxNs3964.AuxNs1747

end
