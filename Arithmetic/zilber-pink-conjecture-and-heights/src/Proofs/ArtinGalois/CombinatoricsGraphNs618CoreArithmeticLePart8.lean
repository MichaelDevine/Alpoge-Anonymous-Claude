module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs208

theorem core_arithmetic_le_lem_6044 (a b : L) : NumberField.house (a - b) ≤ NumberField.house a + NumberField.house b := by
  rw [sub_eq_add_neg]
  refine (NumberField.house_add_le _ _).trans ?_
  have h2 := NumberField.house_mul_le ((-1 : ℤ) : L) b
  rw [NumberField.house_intCast] at h2
  norm_num at h2
  linarith

theorem artin_galois_le_of_matrix_lem_12 {g g' : Matrix (Fin 2) (Fin 2) (𝓞 L)} {H : ℝ}
    (hg : ∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ H) (hg' : ∀ i j, NumberField.house ((g' i j : 𝓞 L) : L) ≤ H) :
    NumberField.house (((g 0 0 * g' 0 1 - g 0 1 * g' 0 0 : 𝓞 L)) : L) ≤ 2 * H ^ 2 := by
  have e : (((g 0 0 * g' 0 1 - g 0 1 * g' 0 0 : 𝓞 L)) : L) =
      ((g 0 0 : 𝓞 L) : L) * ((g' 0 1 : 𝓞 L) : L) - ((g 0 1 : 𝓞 L) : L) * ((g' 0 0 : 𝓞 L) : L) := by
    push_cast; ring
  rw [e]
  refine (core_arithmetic_le_lem_6044 _ _).trans ?_
  have m1 := NumberField.house_mul_le ((g 0 0 : 𝓞 L) : L) ((g' 0 1 : 𝓞 L) : L)
  have log_sum_prod_exists_lem := NumberField.house_mul_le ((g 0 1 : 𝓞 L) : L) ((g' 0 0 : 𝓞 L) : L)
  have n1 := NumberField.house_nonneg ((g 0 0 : 𝓞 L) : L)
  have polynomial_rings_not_lem_24 := NumberField.house_nonneg ((g 0 1 : 𝓞 L) : L)
  have p1 : NumberField.house ((g 0 0 : 𝓞 L) : L) * NumberField.house ((g' 0 1 : 𝓞 L) : L) ≤ H * H :=
    mul_le_mul (hg 0 0) (hg' 0 1) (NumberField.house_nonneg _) (n1.trans (hg 0 0))
  have p2 : NumberField.house ((g 0 1 : 𝓞 L) : L) * NumberField.house ((g' 0 0 : 𝓞 L) : L) ≤ H * H :=
    mul_le_mul (hg 0 1) (hg' 0 0) (NumberField.house_nonneg _) (polynomial_rings_not_lem_24.trans (hg 0 1))
  nlinarith

theorem log_le_lem_1602 {c k t ρ₀ h_step_hyp_17918 Hn : ℝ} {h_step_hyp_38022 : ℕ} (hc : 0 ≤ c) (hk : 1 ≤ k) (ht : 1 ≤ t) (h_le_hyp_2296 : 1 ≤ ρ₀)
    (h_step_hyp_18228 : 0 ≤ h_step_hyp_17918) (h_le_hyp_10888 : 1 ≤ Hn) (hlo : t * ρ₀ + 2 ≤ h_step_hyp_38022) (hhi : (h_step_hyp_38022 : ℝ) ≤ 2 * t * (ρ₀ + 1)) :
    c * (k * h_step_hyp_38022) ^ 2 * Real.log (2 * Hn) + c * k * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) * Real.log (24 * k * h_step_hyp_38022) ≤
      4 * c * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
        c * (k * t) * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  have h_norm_lt_hyp_54 : 1 ≤ t * ρ₀ := one_le_mul_of_one_le_of_one_le ht h_le_hyp_2296
  have h_le_hyp_2268 : (1 : ℝ) ≤ h_step_hyp_38022 := by linarith
  have h_step_hyp_39216 : k * (h_step_hyp_38022 : ℝ) ≤ 2 * (k * t * (ρ₀ + 1)) := by
    have := mul_le_mul_of_nonneg_left hhi core_arithmetic_exists_lem_758.le
    linarith
  have hL : 0 ≤ Real.log (2 * Hn) := Real.log_nonneg (by linarith)
  have hsq : (k * (h_step_hyp_38022 : ℝ)) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
    have h0 : 0 ≤ k * (h_step_hyp_38022 : ℝ) := by positivity
    calc (k * (h_step_hyp_38022 : ℝ)) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 h_step_hyp_39216 2
      _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
  have h2 : c * (k * h_step_hyp_38022) ^ 2 * Real.log (2 * Hn) ≤ 4 * c * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hc) hL
    linarith
  have hpos : (0 : ℝ) < 24 * k * h_step_hyp_38022 := by positivity
  have h_log_hyp_282 : Real.log (24 * k * h_step_hyp_38022) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
    Real.log_le_log hpos (by linarith)
  have h_log_le_hyp_998 : 0 ≤ Real.log (24 * k * h_step_hyp_38022) := Real.log_nonneg (by nlinarith)
  have hb : k * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) ≤ k * t * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) := by linarith
  have h3 : c * k * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) * Real.log (24 * k * h_step_hyp_38022) ≤
      c * (k * t) * (h_step_hyp_17918 + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    have ha : 0 ≤ k * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) := by positivity
    calc c * k * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022) * Real.log (24 * k * h_step_hyp_38022)
        = c * ((k * (t * h_step_hyp_17918 + 4 * h_step_hyp_38022)) * Real.log (24 * k * h_step_hyp_38022)) := by ring
      _ ≤ c * ((k * t * (h_step_hyp_17918 + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hb h_log_hyp_282 h_log_le_hyp_998 (by positivity)) hc
      _ = _ := by ring
  linarith

theorem convex_measure_le_lem_1280 {S δ Λ a X d : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hΛ : S ^ 20 ≤ Λ)
    (ha0 : 0 < a) (ha : a ≤ S) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ S) (hX : X ≤ 5 * S ^ 4) :
    d * (2 * a * X) / (δ ^ 2 / (4 * a) * Λ) ≤ δ / 3 := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_le_hyp_6056 : 1 ≤ δ * S := by
    rw [div_le_iff₀ hS0] at hδ
    linarith
  have h1 : d * (2 * a * X) * (12 * a) ≤ 120 * S ^ 7 := by
    have e : d * (2 * a * X) * (12 * a) = 24 * (d * a ^ 2) * X := by ring
    rw [e]
    have hda : d * a ^ 2 ≤ S * S ^ 2 := mul_le_mul hd (pow_le_pow_left₀ ha0.le ha 2) (by positivity) hS0.le
    have h_le_hyp_2186 : 0 ≤ d * a ^ 2 := by positivity
    calc 24 * (d * a ^ 2) * X ≤ 24 * (d * a ^ 2) * (5 * S ^ 4) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ ≤ 24 * (S * S ^ 2) * (5 * S ^ 4) := by gcongr
      _ = 120 * S ^ 7 := by ring
  have h2 : 120 * S ^ 7 ≤ δ ^ 3 * Λ := by
    have h3 : 1 ≤ (δ * S) ^ 3 := one_le_pow₀ h_le_hyp_6056
    have h_step_hyp_48100 : S ^ 2 ≤ S ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h4 : 120 * S ^ 7 ≤ S ^ 17 := by
      have e : S ^ 17 = S ^ 10 * S ^ 7 := by ring
      have h7 : 0 < S ^ 7 := pow_pos hS0 7
      have : 120 ≤ S ^ 10 := by nlinarith
      rw [e]
      nlinarith
    calc 120 * S ^ 7 ≤ S ^ 17 := h4
      _ ≤ (δ * S) ^ 3 * S ^ 17 := le_mul_of_one_le_left (by positivity) h3
      _ = δ ^ 3 * S ^ 20 := by ring
      _ ≤ δ ^ 3 * Λ := by gcongr
  have key : d * (2 * a * X) / (δ ^ 2 / (4 * a) * Λ) = d * (2 * a * X) * (12 * a) / (3 * (δ ^ 2 * Λ)) := by
    field_simp
    ring
  rw [key, div_le_div_iff₀ (by positivity) (by norm_num)]
  have e : δ * (3 * (δ ^ 2 * Λ)) = 3 * (δ ^ 3 * Λ) := by ring
  rw [e]
  linarith

end ArtinGaloisNs208

end AnalyticZeroFree.Field.Quantitative
