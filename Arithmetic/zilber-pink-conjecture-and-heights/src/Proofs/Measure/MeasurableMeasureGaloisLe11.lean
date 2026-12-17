module
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasurableMeasureLog6
public import Proofs.Measure.MeasurableMeasureGaloisLe10
public import Proofs.Measure.MeasurableMeasureGalois16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

set_option maxHeartbeats 800000 in
theorem measurable_log_le_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (ω : AuxNs26) (β : L ≃ₐ[ℚ] L) (S G aux_sym_899 l η : ℝ) (q q₁ : ℕ) [NeZero q]
    [NeZero q₁] (U : ℝ → ℝ≥0),
    w.AuxNs6363 ω S G → w.aux_sym_9065 ≤ aux_sym_899 → 2 ≤ aux_sym_899 → Real.log S ≤ aux_sym_899 → (∀ P ∈ ω.S, Real.log P ≤ aux_sym_899) →
    aux_sym_899 ^ c ≤ S → 100 * aux_sym_899 ≤ √S → S ^ 60 ≤ l → l ^ 2 ≤ G → l ^ 4 ≤ G →
    (Fintype.card w.D : ℝ) * Real.log q₁ ≤ S →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ aux_sym_899 → 2 ≤ l → (∀ P ∈ ω.S, 7 ≤ (P : ℕ) ∧ 2 * l ≤ P) →
    w.AuxNs2627 ω S 1 (fun _ : Unit => q) → (∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 40 ≤ q) → q₁ = q * ⌈S ^ 20⌉₊ →
    Measurable U → (∀ μ, U μ ≤ 1) → (∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 U) β (fun _ => q₁) (l * aux_sym_899 ^ c₀) (200 / S) →
    w.AuxNs346 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => (auxDef_1085 η (μ / l)).toNNReal) β
      (fun _ => q) (l * aux_sym_899 ^ c / η) (900 / (η * S)) := by
  obtain ⟨c₁, hc₁⟩ := AuxNs1686.measurable_log_le_lem_2 L c₀
  refine ⟨c₁ + 2, ?_⟩
  intro w ω β S G aux_sym_899 l η q q₁ _ _ U hreg aux_sym_10160 hL aux_sym_9614 hPL hLc h_step_8232 h_step_16026 h_step_40934 h_step_8090 h_step_45244 hη h_step_45508 h_step_44797 hl hP h_step_34073 h_step_12614
    hq₁ h_step_14736 aux_sym_8118 h_step_46199 h
  have h_step_4953 : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have aux_sym_9303 : (1 : ℝ) ≤ aux_sym_899 := by linarith
  have hsq : √S ^ 2 = S := Real.sq_sqrt hS0.le
  have h_step_49816 : 10000 * aux_sym_899 ^ 2 ≤ S := by nlinarith [Real.sqrt_nonneg S]
  have h_step_38552 : aux_sym_899 ≤ S := by nlinarith
  have h_step_516 : aux_sym_899 ^ c₁ ≤ S := le_trans (pow_le_pow_right₀ aux_sym_9303 (by omega)) hLc
  have h_step_7218 : (1 : ℝ) ≤ aux_sym_899 ^ c₁ := one_le_pow₀ aux_sym_9303
  have h_step_52864 : 2 * S ^ 30 ≤ l := by
    have h_step_38790 : (2 : ℝ) ≤ S ^ 30 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
    calc 2 * S ^ 30 ≤ S ^ 30 * S ^ 30 := by nlinarith
      _ = S ^ 60 := by ring
      _ ≤ l := h_step_16026
  have h_step_32559 : (q₁ : ℝ) = q * ⌈S ^ 20⌉₊ := by rw [hq₁]; push_cast; ring
  have h_step_55426 : (q : ℝ) * S ^ 20 ≤ q₁ := by
    rw [h_step_32559]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have h_step_26360 : ∀ P ∈ ω.S, 100 * (P : ℝ) * S ^ 60 ≤ q₁ := by
    intro P hP'
    have h1 := h_step_12614 P hP'
    have h_step_41701 : (0 : ℝ) ≤ S ^ 20 := by positivity
    calc 100 * (P : ℝ) * S ^ 60 = 100 * (P : ℝ) * S ^ 40 * S ^ 20 := by ring
      _ ≤ q * S ^ 20 := mul_le_mul_of_nonneg_right h1 h_step_41701
      _ ≤ q₁ := h_step_55426
  obtain ⟨f, hfm, hfb, hf, h_step_23195⟩ := hc₁ w ω β S G aux_sym_899 l η q₁ U hreg aux_sym_10160 hL aux_sym_9614 hPL h_step_516 h_step_8232 h_step_16026 h_step_40934 h_step_8090 h_step_45244
    hη h_step_45508 h_step_44797 hl hP h_step_26360 h_step_14736 aux_sym_8118 h_step_46199 h
  have h_step_55228 : 1 / η ≤ S := h_step_44797.trans h_step_38552
  have aux_sym_5417 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP' => (hPL P hP').trans h_step_38552
  have h_step_40412 : w.AuxNs2627 ω S 1 (fun _ : Unit => q₁) := by
    intro _
    refine ⟨h_step_45244, fun P hP' => ?_⟩
    have := h_step_26360 P hP'
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have h_step_41701 : S ^ 20 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    simp only [pow_one]
    nlinarith
  have h_step_17229 : (0 : ℝ) ≤ l := by linarith
  have hS2 : S + 1 ≤ l := by
    have : S ^ 2 ≤ S ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have hll : l * (S + 1) ≤ l * l := mul_le_mul_of_nonneg_left hS2 h_step_17229
  have h_step_34078 : l * aux_sym_899 ^ c₁ ≤ l * S := mul_le_mul_of_nonneg_left h_step_516 h_step_17229
  have hB : l * aux_sym_899 ^ c₁ ≤ G := by nlinarith
  have hB' : l * aux_sym_899 ^ c₁ + 2 * S ^ 30 ≤ G := by nlinarith
  have h_step_14446 : aux_sym_899 ≤ aux_sym_899 ^ 2 := by nlinarith
  have h_step_49368 : 702 * aux_sym_899 ≤ S := by linarith [h_step_49816, h_step_14446, sq_nonneg aux_sym_899]
  have he : 700 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have h_step_31156 : (700 : ℝ) / S + 2 / S = 702 / S := by ring
  have aux_sym_7719 : 700 / S + 2 / S ≤ 1 := by rw [h_step_31156, div_le_one hS0]; linarith
  have hce : 1 / η * (700 / S + 2 / S) ≤ 1 := by
    rw [h_step_31156]
    have h1 : 1 / η * (702 / S) ≤ aux_sym_899 * (702 / S) := by
      apply mul_le_mul_of_nonneg_right h_step_44797; positivity
    have h2 : aux_sym_899 * (702 / S) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hS0]; linarith
    linarith
  have key := AuxNs1686.of_measurable_log_lem_4 (l := l) hreg hη h_step_45508 h_step_55228 aux_sym_5417 h_step_34073 h_step_40412 h_step_55426 hfm hfb hf hB hB' he aux_sym_7719
    hce h_step_23195
  have aux_sym_2202 : (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => (auxDef_1085 η (μ / l)).toNNReal) =
      fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => (auxDef_12793 η (μ / l)).toNNReal := rfl
  rw [aux_sym_2202]
  refine key.mono' ?_ ?_
  · have hL2 : (2 : ℝ) ≤ aux_sym_899 ^ 2 := by nlinarith
    have h_step_54353 : (0 : ℝ) ≤ l * aux_sym_899 ^ c₁ := by positivity
    have h1 : 2 * S ^ 30 ≤ l * aux_sym_899 ^ c₁ := le_trans h_step_52864 (le_mul_of_one_le_right h_step_17229 h_step_7218)
    have h2 : l * aux_sym_899 ^ c₁ * 2 ≤ l * aux_sym_899 ^ c₁ * aux_sym_899 ^ 2 := mul_le_mul_of_nonneg_left hL2 h_step_54353
    have h3 : l * aux_sym_899 ^ c₁ + 2 * S ^ 30 ≤ l * aux_sym_899 ^ (c₁ + 2) := by
      rw [pow_add, ← mul_assoc]
      linarith
    calc 1 / η * (l * aux_sym_899 ^ c₁ + 2 * S ^ 30) ≤ 1 / η * (l * aux_sym_899 ^ (c₁ + 2)) := by gcongr
      _ = l * aux_sym_899 ^ (c₁ + 2) / η := by ring
  · have e1 : 1 / η * (700 / S + 2 / S) + 1 / S = (702 + η) / (η * S) := by
      field_simp
      ring
    rw [e1]
    have h_step_256 : (702 : ℝ) + η ≤ 900 := by linarith only [h_step_45508]
    have h_step_12485 : (0 : ℝ) ≤ η * S := mul_nonneg hη.le hS0.le
    exact div_le_div_of_nonneg_right h_step_256 h_step_12485

end aux_sym_9833.Field.AuxNs305
