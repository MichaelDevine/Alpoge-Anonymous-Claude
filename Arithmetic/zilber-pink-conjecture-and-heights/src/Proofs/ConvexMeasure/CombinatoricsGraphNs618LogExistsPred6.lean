module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLePrime
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart18
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrimePart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogCardLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def IsLogExistsPred6 (η x : ℝ) : ℝ := max (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0 / η

theorem measurable_log_le_lem (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232) (ω : ConvexMeasureNs10) (S G L l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    ConvexMeasureNs2052 ω S G → 2 ≤ L → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    L ^ c ≤ S → 100 * L ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G → Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ L → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 U) (fun _ => q₁) (l * L ^ c₀) (200 / S) →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => (IsLogExistsPred6 η (μ / l)).toNNReal)
      (fun _ => q) (l * L ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := CombinatoricsGraphNs232.log_card_le_of_galois_lem_2 c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω S G L l η q q₁ _ _ U hreg hL val_fld_5846 hPL hLc h_finrank_le_hyp_28 h_step_hyp_18126 h_eq_hyp_7112 h_step_hyp_9194 h_step_hyp_51094 hη h_le_hyp_12678 h_step_hyp_50598 hl hP h_eq_hyp_5914 h_norm_le_hyp_42 hq₁
    h_step_hyp_16730 val_fld_4958 h_eq_hyp_8038 h
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := hreg.1
  have hS0 : (0 : ℝ) < S := by linarith
  have val_fld_5668 : (1 : ℝ) ≤ L := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have h_le_hyp_13752 : 10000 * L ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have h_step_hyp_43654 : L ≤ S := by nlinarith
  have h_le_hyp_126 : L ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ val_fld_5668 (by omega)) hLc
  have h_le_hyp_1956 : (1 : ℝ) ≤ L ^ c₁ := one_le_pow₀ val_fld_5668
  have h_le_hyp_15398 : S ≤ l := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_step_hyp_18126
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
  obtain ⟨f, hfm, hfb, hf, h_eq_hyp_4096⟩ := hc₁ w ω S G L l η q₁ U hreg hL val_fld_5846 hPL h_le_hyp_126 h_finrank_le_hyp_28 h_step_hyp_18126 h_eq_hyp_7112 h_step_hyp_9194 h_step_hyp_51094 hη h_le_hyp_12678
    h_step_hyp_50598 hl hP h_mem_hyp_2040 h_step_hyp_16730 val_fld_4958 h_eq_hyp_8038 h
  have h_mem_hyp_4296 : 1 / η ≤ S := h_step_hyp_50598.trans h_step_hyp_43654
  have diff_on_diff_exists_lem_8 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_step_hyp_43654
  have h_step_hyp_45774 : ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_step_hyp_51094, fun P hP' => ?_⟩
    have := h_mem_hyp_2040 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_le_hyp_11598 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : l ^ 2 ≤ G := h_eq_hyp_7112
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ l := by linarith
  have h_mem_hyp_2646 : l * L ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left h_le_hyp_126 h_ne_zero_hyp_608
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 h_ne_zero_hyp_608
  have hB : l * L ^ c₁ ≤ G := by nlinarith
  have hB' : l * L ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have h_finrank_le_hyp_46 : L ≤ L ^ 2 := by nlinarith
  have h_le_hyp_13638 : 702 * L ≤ S := by linarith [h_le_hyp_13752, h_finrank_le_hyp_46, sq_nonneg L]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have h_step_hyp_35342 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have matrix_linear_eq_zero_lem_1192 : 700 / S + 2 / S ≤ 1 := by rw [h_step_hyp_35342, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [h_step_hyp_35342]
    have h1 : 1 / η * (702 / S) ≤ L * (702 / S) := by
      apply mul_le_mul_of_nonneg_right h_step_hyp_50598; positivity
    have h2 : L * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := CombinatoricsGraphNs232.convex_measure_prop_of_measurable_log_lem_8 (l := l) hreg hη h_le_hyp_12678 h_mem_hyp_4296 diff_on_diff_exists_lem_8 h_eq_hyp_5914 h_step_hyp_45774 h_step_hyp_62604 hfm hfb hf hB hB' he matrix_linear_eq_zero_lem_1192 hce
    h_eq_hyp_4096
  have matrix_linear_exists_lem_288 : (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => (IsLogExistsPred6 η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => (IsConvexMeasureLePred134 η (μ / l)).toNNReal := rfl
  rw [matrix_linear_exists_lem_288]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ L ^ 2 := by nlinarith
    have h_step_hyp_61424 : (0 : ℝ) ≤ l * L ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * L ^ c₁ := le_trans h_le_hyp_14602 (le_mul_of_one_le_right h_ne_zero_hyp_608 h_le_hyp_1956)
    have h2 : l * L ^ c₁ * 2 ≤ l * L ^ c₁ * L ^ 2 := mul_le_mul_of_nonneg_left hL2 h_step_hyp_61424
    have h3 : l * L ^ c₁ + 2 * S ^ 30 ≤ l * L ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * L ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * L ^ (c₁ + 2)) := by gcongr
      _ = l * L ^ (c₁ + 2) / η := by ring
  · have h_lt_hyp_1032 : 0 < η := hη
    have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end AnalyticZeroFree
