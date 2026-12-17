module
public import Proofs.Measure.MeasurableMeasureIntegrable153
public import Proofs.Measure.MeasurableMeasureIntegrable171
public import Proofs.Measure.MeasurableMeasureIntegrable158

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs6429
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_9833.Cone

variable {p n : ℕ} {A C : ℕ → ℝ → ℝ≥0}

theorem aux_le_lem_5850 {u τ t δ μ B P : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (aux_sym_9449 : 0 ≤ t) (h_step_41871 : t ≤ τ)
    (he : τ - t ≤ δ * μ) (aux_sym_6035 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hμ : μ ≤ P) (hμ0 : 0 ≤ μ) (h_step_10938 : τ ≤ B) :
    (t - u * t - τ) ^ 2 + (u * t) ^ 2 ≤ 2 * u ^ 2 * τ ^ 2 + δ * (2 * P * B + P ^ 2) := by
  have he0 : 0 ≤ τ - t := by linarith
  have hut : u * t ≤ u * τ := mul_le_mul_of_nonneg_left h_step_41871 hu
  have h_step_30638 : 0 ≤ u * t := mul_nonneg hu aux_sym_9449
  have h_step_31128 : 0 ≤ τ := by linarith
  have h1 : (t - u * t - τ) ^ 2 ≤ ((τ - t) + u * τ) ^ 2 := by
    have e : (t - u * t - τ) ^ 2 = ((τ - t) + u * t) ^ 2 := by ring
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (u * t) ^ 2 ≤ (u * τ) ^ 2 := pow_le_pow_left₀ h_step_30638 hut 2
  have hP0 : 0 ≤ P := by linarith
  have h_step_54643 : τ - t ≤ δ * P := he.trans (mul_le_mul_of_nonneg_left hμ aux_sym_6035)
  have h3 : (τ - t) ^ 2 ≤ δ * P ^ 2 := by
    have h : (τ - t) ^ 2 ≤ (δ * P) ^ 2 := pow_le_pow_left₀ he0 h_step_54643 2
    have h' : δ * δ ≤ δ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h' (sq_nonneg P)]
  have huB : u * τ ≤ B := by nlinarith
  have h4 : (τ - t) * (u * τ) ≤ (δ * P) * B := mul_le_mul h_step_54643 huB (by positivity) (by positivity)
  nlinarith [h1, h2, h3, h4]

theorem aux_lem_8530 {f : ℝ → ℝ} (hf : AuxNs1532.aux_sym_10922 f) : AuxNs1532.aux_sym_10922 (fun μ => f μ ^ 2) := by
  obtain ⟨hm, B, hB⟩ := hf
  refine ⟨hm.pow_const 2, B ^ 2, fun μ => ?_⟩
  calc |f μ ^ 2| = |f μ| ^ 2 := abs_pow _ _
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB μ) 2

theorem of_measurable_nnreal_lem_21 (hA : AuxNs5949 n A) (hC : AuxNs5949 n C)
    (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {t : ℕ → ℝ → ℝ≥0} (htm : ∀ m, Measurable (t m))
    (h_step_37723 : ∀ m μ, t m μ ≤ A m μ - C m μ) (h_step_44223 : ∀ m μ, μ ∉ aux_decl_165 p → t m μ = 0) (aux_sym_1982 : ∀ m, n ≤ m → t m = 0)
    {s : ℝ≥0} (hs : s ≤ 1) : AuxNs5949 n (fun m μ => C m μ + s * t m μ) := by
  obtain ⟨aux_sym_10051, ⟨aux_sym_8415, hBC⟩, h_step_43722, h_step_30659⟩ := hC
  obtain ⟨-, ⟨aux_sym_4949, hBA⟩, -, -⟩ := hA
  refine ⟨fun m => (aux_sym_10051 m).add (measurable_const.mul (htm m)), ⟨aux_sym_8415 + aux_sym_4949, fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · exact add_le_add (hBC m μ)
      ((mul_le_of_le_one_left zero_le hs).trans ((h_step_37723 m μ).trans (tsub_le_self.trans (hBA m μ))))
  · by_cases hμ : μ ∈ aux_decl_165 p
    · calc C (m + 1) μ + s * t (m + 1) μ ≤ C (m + 1) μ + t (m + 1) μ :=
            add_le_add le_rfl (mul_le_of_le_one_left zero_le hs)
        _ ≤ C (m + 1) μ + (A (m + 1) μ - C (m + 1) μ) := add_le_add le_rfl (h_step_37723 _ _)
        _ = A (m + 1) μ := add_tsub_cancel_of_le (hAC (m + 1) μ hμ).1
        _ ≤ C m μ := (hAC m μ hμ).2
        _ ≤ C m μ + s * t m μ := le_self_add
    · simp only [h_step_44223 _ _ hμ, mul_zero, add_zero]
      exact h_step_43722 m μ
  · funext μ
    simp [h_step_30659 m hm, aux_sym_1982 m hm]

theorem aux_lem_15404 {j : ℕ} (hj : j ≤ n) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {b : ℝ≥0}
    (hb : ∀ μ, γ μ ≤ b) : AuxNs5949 n (auxDef_5939 j γ) := by
  refine ⟨fun i => ?_, ⟨b, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · unfold auxDef_5939
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold auxDef_5939
    split_ifs
    · exact hb μ
    · simp
  · unfold auxDef_5939
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega) h2
    · simp
    · simp
  · unfold auxDef_5939
    simp [show ¬ i < j by omega]

theorem aux_lem_31717 [Fact p.Prime] {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (i : ℕ) : aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator aux_sym_9833.Cone.measurable_lem_43, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ, hB i μ]
  · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]

end aux_sym_9833.AuxNs6429
