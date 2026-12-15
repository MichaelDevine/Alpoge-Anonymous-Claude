module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExistsPred6
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogCardLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrimePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

set_option maxHeartbeats 800000 in
theorem measurable_log_le_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (S G CoreArithmeticNs428 l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    w.ConvexMeasureNs2052 ω S G → w.artinGaloisDef_1328 ≤ CoreArithmeticNs428 → 2 ≤ CoreArithmeticNs428 → Real.log S ≤ CoreArithmeticNs428 → (∀ P ∈ ω.S, Real.log P ≤ CoreArithmeticNs428) →
    CoreArithmeticNs428 ^ c ≤ S → 100 * CoreArithmeticNs428 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ CoreArithmeticNs428 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    w.ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U) β (fun _ => q₁) (l * CoreArithmeticNs428 ^ c₀) (200 / S) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => (IsLogExistsPred6 η (μ / l)).toNNReal) β
      (fun _ => q) (l * CoreArithmeticNs428 ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := CombinatoricsGraphNs232.log_card_le_of_galois_lem_2 L c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω β S G CoreArithmeticNs428 l η q q₁ _ _ U hreg prop_fld_2202 hL val_fld_5846 hPL hLc h_finrank_le_hyp_28 h_step_hyp_18126 h_eq_hyp_7112 h_step_hyp_9194 h_step_hyp_51094 hη h_le_hyp_12678 h_step_hyp_50598 hl hP h_eq_hyp_5914 h_norm_le_hyp_42
    hq₁ h_step_hyp_16730 val_fld_4958 h_eq_hyp_8038 h
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have val_fld_5668 : (1 : ℝ) ≤ CoreArithmeticNs428 := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have h_le_hyp_13752 : 10000 * CoreArithmeticNs428 ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have h_step_hyp_43654 : CoreArithmeticNs428 ≤ S := by nlinarith
  have h_le_hyp_126 : CoreArithmeticNs428 ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ val_fld_5668 (by omega)) hLc
  have h_le_hyp_1956 : (1 : ℝ) ≤ CoreArithmeticNs428 ^ c₁ := one_le_pow₀ val_fld_5668
  have h_le_hyp_14602 : 2 * S ^ 30 ≤ l := by
    have h_le_hyp_10858 : (2 : ℝ) ≤ S ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * S ^ 30 ≤ S ^ 30 * S ^ 30 := by nlinarith
      _ = S ^ 60 := by ring
      _ ≤ l := h_step_hyp_18126
  have h_eq_hyp_5664 : (q₁ : ℝ) = q * ⌈S ^ 20⌉₊ := by rw [hq₁]; push_cast; ring
  have h_step_hyp_62604 : (q : ℝ) * S ^ 20 ≤ q₁ := by
    rw [h_eq_hyp_5664]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have h_mem_hyp_2040 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁ := by
    intro P hP'
    have h1 := h_norm_le_hyp_42 P hP'
    have h_le_hyp_11598 : (0 : ℝ) ≤ S ^ 20 := by positivity
    calc 100 * (P : ℝ) * S ^ 60 = 100 * (P : ℝ) * S ^ 40 * S ^ 20 := by ring
      _ ≤ q * S ^ 20 := mul_le_mul_of_nonneg_right h1 h_le_hyp_11598
      _ ≤ q₁ := h_step_hyp_62604
  obtain ⟨f, hfm, hfb, hf, h_eq_hyp_4096⟩ := hc₁ w ω β S G CoreArithmeticNs428 l η q₁ U hreg prop_fld_2202 hL val_fld_5846 hPL h_le_hyp_126 h_finrank_le_hyp_28 h_step_hyp_18126 h_eq_hyp_7112 h_step_hyp_9194 h_step_hyp_51094
    hη h_le_hyp_12678 h_step_hyp_50598 hl hP h_mem_hyp_2040 h_step_hyp_16730 val_fld_4958 h_eq_hyp_8038 h
  have h_mem_hyp_4296 : 1 / η ≤ S := h_step_hyp_50598.trans h_step_hyp_43654
  have diff_on_diff_exists_lem_8 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_step_hyp_43654
  have h_step_hyp_45774 : w.ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_step_hyp_51094, fun P hP' => ?_⟩
    have := h_mem_hyp_2040 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_le_hyp_11598 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := by linarith
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 h_ne_zero_hyp_608
  have h_mem_hyp_2646 : l * CoreArithmeticNs428 ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left h_le_hyp_126 h_ne_zero_hyp_608
  have hB : l * CoreArithmeticNs428 ^ c₁ ≤ G := by nlinarith
  have hB' : l * CoreArithmeticNs428 ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have h_finrank_le_hyp_46 : CoreArithmeticNs428 ≤ CoreArithmeticNs428 ^ 2 := by nlinarith
  have h_le_hyp_13638 : 702 * CoreArithmeticNs428 ≤ S := by linarith [h_le_hyp_13752, h_finrank_le_hyp_46, sq_nonneg CoreArithmeticNs428]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have h_step_hyp_35342 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have matrix_linear_eq_zero_lem_1192 : 700 / S + 2 / S ≤ 1 := by rw [h_step_hyp_35342, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [h_step_hyp_35342]
    have h1 : 1 / η * (702 / S) ≤ CoreArithmeticNs428 * (702 / S) := by
      apply mul_le_mul_of_nonneg_right h_step_hyp_50598; positivity
    have h2 : CoreArithmeticNs428 * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := CombinatoricsGraphNs232.convex_measure_prop_of_measurable_log_lem_8 (l := l) hreg hη h_le_hyp_12678 h_mem_hyp_4296 diff_on_diff_exists_lem_8 h_eq_hyp_5914 h_step_hyp_45774 h_step_hyp_62604 hfm hfb hf hB hB' he matrix_linear_eq_zero_lem_1192
    hce h_eq_hyp_4096
  have matrix_linear_exists_lem_288 : (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => (IsLogExistsPred6 η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => (IsConvexMeasureLePred134 η (μ / l)).toNNReal := rfl
  rw [matrix_linear_exists_lem_288]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ CoreArithmeticNs428 ^ 2 := by nlinarith
    have h_step_hyp_61424 : (0 : ℝ) ≤ l * CoreArithmeticNs428 ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * CoreArithmeticNs428 ^ c₁ := le_trans h_le_hyp_14602 (le_mul_of_one_le_right h_ne_zero_hyp_608 h_le_hyp_1956)
    have h2 : l * CoreArithmeticNs428 ^ c₁ * 2 ≤ l * CoreArithmeticNs428 ^ c₁ * CoreArithmeticNs428 ^ 2 := mul_le_mul_of_nonneg_left hL2 h_step_hyp_61424
    have h3 : l * CoreArithmeticNs428 ^ c₁ + 2 * S ^ 30 ≤ l * CoreArithmeticNs428 ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * CoreArithmeticNs428 ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * CoreArithmeticNs428 ^ (c₁ + 2)) := by gcongr
      _ = l * CoreArithmeticNs428 ^ (c₁ + 2) / η := by ring
  · have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    have h_eq_hyp_32 : (702 : ℝ) + η ≤ 900 := by linarith only [h_le_hyp_12678]
    have h_le_hyp_3428 : (0 : ℝ) ≤ η * S := mul_nonneg hη.le hS0.le
    exact div_le_div_of_nonneg_right h_eq_hyp_32 h_le_hyp_3428

end AnalyticZeroFree.Field.Quantitative
