module

public import Proofs.Measure.MeasureGaloisNumberField201
import Proofs.Measure.MeasureGaloisNumberFieldExists18
import Proofs.Measure.MeasureGaloisNumberField244
import Proofs.Measure.MeasureGaloisNumberFieldLe125
import Proofs.Measure.MeasurableMeasureIntegrable76

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs601.MeasureIntegralNs35

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs5072

open Classical

theorem indicator_lt_of_alg_hom_lem (E : AuxNs3964 L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) (μ : ℝ) :
    (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j f) τ' d μ : ℝ) =
      if τ' = τ ∧ d < f ∧ j < E.aux_sym_7328 then (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ else 0 := by
  have h : ∀ j' : ℕ, (if d < AuxNs3964.aux_sym_7240 τ j f τ' j' then (E.aux_sym_3794 j').indicator (1 : ℝ → ℝ≥0) μ
      else 0) = if j' = j then (if τ' = τ ∧ d < f then (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ≥0) μ else 0)
      else 0 := by
    intro j'
    by_cases hj : j' = j
    · subst hj
      by_cases hτ : τ' = τ <;> simp [AuxNs3964.aux_sym_7240, hτ]
    · simp [AuxNs3964.aux_sym_7240, hj]
  simp only [AuxNs3964.aux_sym_205]
  rw [Finset.sum_congr rfl fun j' _ => h j']
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hμ : μ ∈ E.aux_sym_3794 j <;> by_cases hτ : τ' = τ <;> by_cases hd : d < f <;>
    by_cases hj : j < E.aux_sym_7328 <;> simp [hμ, hτ, hd, hj]

theorem aux_le_lem_10519 (E : AuxNs3964 L) : 0 ≤ E.auxDef_5233 := by
  have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
  exact mul_nonneg (by linarith) E.g.fld_2681.le

theorem integral_lt_of_alg_hom_lem (E : AuxNs3964 L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j f) τ' d μ : ℝ) *
        E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j f) τ' d μ / μ =
      if τ' = τ ∧ d < f ∧ j < E.aux_sym_7328 then E.auxDef_5233 else 0 := by
  simp_rw [indicator_lt_of_alg_hom_lem]
  by_cases h : τ' = τ ∧ d < f ∧ j < E.aux_sym_7328
  · simp only [if_pos h]
    have hlo : 0 < E.expDef_32 j := mul_pos E.g.fld_2271 (Real.exp_pos _)
    have e : (fun μ : ℝ => (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ) μ * (E.aux_sym_3794 j).indicator 1 μ / μ) =
        fun μ => (Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233)).indicator (1 : ℝ → ℝ) μ * 1 / μ := by
      funext μ
      rw [AuxNs5117.aux_eq_lem_14158 E j]
      by_cases hμ : μ ∈ Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233) <;> simp [hμ]
    rw [e, AuxNs5117.integral_log_eq_lem_3 hlo
      (le_mul_of_one_le_right hlo.le (Real.one_le_exp (aux_le_lem_10519 E))),
      mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
  · simp only [if_neg h, mul_zero, zero_div, integral_zero]

theorem le_of_alg_hom_lem_74 (E : AuxNs3964 L) (τ : L ≃ₐ[ℚ] L) (j f m : ℕ) :
    aux_sym_10827 m (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j f)) (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j f)) ≤
      f * ((E.N₁ : ℝ) * E.g.η) := by
  have hlen := aux_le_lem_10519 E
  unfold aux_sym_10827 integralNnrealFinsetDef
  simp_rw [integral_lt_of_alg_hom_lem]
  have h_step_12338 : ∀ (τ' : L ≃ₐ[ℚ] L) (d : ℕ), (if τ' = τ ∧ d < f ∧ j < E.aux_sym_7328 then E.auxDef_5233 else 0) ≤
      if τ' = τ then E.auxDef_5233 * (if (d : ℝ) < f then 1 else 0) else 0 := by
    intro τ' d
    by_cases hτ : τ' = τ <;> by_cases hd : d < f <;> by_cases hj : j < E.aux_sym_7328 <;> simp [hτ, hd, hj, hlen]
  have aux_sym_5952 : E.auxDef_5233 ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    exact mul_le_mul_of_nonneg_right (by linarith) E.g.fld_2681.le
  calc ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ ∧ d < f ∧ j < E.aux_sym_7328 then E.auxDef_5233 else 0)
      ≤ ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ then E.auxDef_5233 * (if (d : ℝ) < f then 1 else 0) else 0) :=
        Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun d _ => h_step_12338 τ' d
    _ = E.auxDef_5233 * ∑ d ∈ Finset.range m, (if (d : ℝ) < f then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single τ (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ τ) h)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => if_pos rfl
    _ ≤ E.auxDef_5233 * f := mul_le_mul_of_nonneg_left (AuxNs5117.finset_sum_le_lem_4 m f) hlen
    _ ≤ f * ((E.N₁ : ℝ) * E.g.η) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left aux_sym_5952 (Nat.cast_nonneg _)

end AuxNs5072

theorem alg_hom_le_lem_37 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m q : ℕ) [NeZero q] (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q),
      E.AuxNs2627 m (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j f)) q → AuxNs2909 X →
      aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j f)) q X) ^ 2 ≤
        f * ((E.N₁ : ℝ) * E.g.η) + (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m q _ τ j f X hF hX
  have h_step_8279 : 4 ≤ E.aux_sym_2847 := hE.1
  have aux_sym_514 : 2 ≤ E.aux_sym_2847 := by omega
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j f)) :=
    ⟨hF.1, hF.2.1, E.g, E.aux_sym_7415, E.fld_2971, hF.2.2.2.1⟩
  have h1 := aux_sym_10207.AuxNs205.aux_le_lem_1925 E.ℛ (by omega) aux_sym_514 aux_sym_7163 aux_sym_7163 hF.2.2.2.2 hX
  rw [aux_sym_10020.aux_sym_2604] at h1
  have h_step_48525 := (abs_le.mp h1).2
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_10464 : 0 < E.sc.T ^ 2 := pow_pos (by linarith) 2
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 2)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have hp : E.sc.T ^ 4 ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 h_step_8279
    have h4 : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ := he.trans (inv_anti₀ (pow_pos (by linarith) 4) hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right h4 aux_sym_10464.le
      _ = (E.sc.T ^ 2)⁻¹ := by
          rw [show E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 by ring, mul_inv, mul_assoc, inv_mul_cancel₀ aux_sym_10464.ne',
            mul_one]
  have hg := AuxNs5072.le_of_alg_hom_lem_74 E τ j f m
  linarith

end aux_sym_10207.AuxNs601.MeasureIntegralNs35

end
