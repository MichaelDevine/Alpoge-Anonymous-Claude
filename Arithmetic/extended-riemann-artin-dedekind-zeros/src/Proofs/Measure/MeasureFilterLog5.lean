module
public import Proofs.Measure.MeasureZmodFilterLe2
public import Proofs.Measure.MeasureFilterDistLe20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.AuxNs6680

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem of_log_nnreal_lem_9 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {κ m N C : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hm1 : 1 ≤ m)
    (hC : 8 ≤ C) (h_step_36125 : (C : ℝ) ≤ Θ) (hϖ : 0 < (ϖ : ℝ)) (hR : (ϖ : ℝ) * Θ ^ C ≤ R)
    (hinj : Function.Injective (finsetDef_400 𝓔 N))
    (aux_sym_7917 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) (h_step_33088 : Real.log N ≤ Θ)
    (h_step_8625 : Real.log sc.T ≤ Θ) (v : AuxNs269) :
    AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  have h_step_16459 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_step_17854 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_step_15033 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_step_23845
  have h_step_34344 : 0 ≤ Real.log Θ := Real.log_nonneg (by linarith)
  obtain ⟨A, h_step_53407⟩ : ∃ A : ℝ, A = (N : ℝ) * Θ ^ m * Θ ^ (2 * C) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ Θ ^ m := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ (by linarith)
    rw [h_step_53407]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 h1) h2
  have hR' : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ A + 1 := by
    intro x α
    refine (aux_sym_7917 x α).trans ?_
    have aux_sym_10051 : (C : ℝ) ^ m ≤ Θ ^ m := pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_36125 m
    have h_step_24126 : (κ : ℝ) * m ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul hκ hm (Nat.cast_nonneg _) (by linarith)
    have h_step_19693 : ((κ : ℝ) * m) ^ C ≤ Θ ^ (2 * C) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_step_24126 C
    have : (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C ≤ A := by
      rw [h_step_53407]; gcongr
    linarith
  have h1 : (1 : ℝ) ≤ A + 1 := by linarith
  have h_step_17757 : Real.log (3 * (A + 1)) ≤ 4 * Θ ^ 2 := by
    have e1 : 3 * (A + 1) ≤ 6 * A := by linarith
    have e2 : Real.log (3 * (A + 1)) ≤ Real.log (6 * A) := Real.log_le_log (by positivity) e1
    have aux_sym_7858 : Real.log (6 * A) = Real.log 6 + Real.log N + m * Real.log Θ + (2 * C : ℕ) * Real.log Θ := by
      rw [h_step_53407, show (6 : ℝ) * (N * Θ ^ m * Θ ^ (2 * C)) = 6 * N * Θ ^ m * Θ ^ (2 * C) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have aux_sym_755 : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have aux_sym_6595 : (m : ℝ) * Real.log Θ ≤ Θ * Θ := mul_le_mul hm (by linarith) h_step_34344 (by linarith)
    have aux_sym_8197 : ((2 * C : ℕ) : ℝ) * Real.log Θ ≤ (2 * Θ) * Θ := by
      push_cast; exact mul_le_mul (by linarith) (by linarith) h_step_34344 (by linarith)
    have h_step_33036 : Θ + 5 ≤ Θ ^ 2 := by nlinarith only [hΘ]
    linarith
  obtain ⟨σ, h_step_55035⟩ : ∃ σ : ℝ, σ = 3 * Θ ^ 2 := ⟨_, rfl⟩
  have hσ : 1 ≤ σ := by rw [h_step_55035]; nlinarith only [hΘ]
  have h_step_49230 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ σ ^ 2 := by
    have h_step_17229 : 0 ≤ Real.log (3 * (A + 1)) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * (A + 1)) ≤ Θ * (2 * Θ) * (4 * Θ ^ 2) :=
      mul_le_mul e1 h_step_17757 h_step_17229 (by positivity)
    have aux_sym_7858 : Θ * (2 * Θ) * (4 * Θ ^ 2) ≤ σ ^ 2 := by rw [h_step_55035]; nlinarith only [pow_pos h_step_23845 4]
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr aux_sym_4786
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  obtain ⟨δ, h_step_52427⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_52427]; positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_52427, div_le_one (by positivity)]; linarith
  have h := aux_sym_10207.AuxNs1162.log_of_nnreal_finset_lem (w := w) hinj h1 hR' v (aux_sym_4323 v) hσ h_step_49230 hδ hδ₁
  have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
  have h_step_55678 : (0 : ℝ) ≤ ((aux_sym_4323 v : ℝ≥0) : ℝ) := (aux_sym_4323 v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [h_step_52427]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have h_step_20021 : Real.log σ ≤ 2 + 2 * Θ := by
    rw [h_step_55035, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    push_cast; linarith
  have h_step_2231 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_step_8590 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_step_40054 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_step_37385 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA' : 1 + Real.log (σ / δ) ≤ 8 * Θ := by rw [hL]; linarith
  have hrange : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have aux_sym_5336 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (8 * Θ) :=
      mul_le_mul_of_nonneg_left hA' (by positivity)
    have aux_sym_5555 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (8 * Θ)) :=
      mul_le_mul hm aux_sym_5336 (by rw [hL]; positivity) (by positivity)
    have aux_sym_3657 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (8 * Θ))) :=
      mul_le_mul h_step_19795 aux_sym_5555 (by rw [hL]; positivity) (by norm_num)
    have aux_sym_9236 : 4 * (Θ * (20 * σ * (8 * Θ))) = 1920 * Θ ^ 4 := by rw [h_step_55035]; ring
    have aux_sym_4183 : 1920 * Θ ^ 4 ≤ Θ ^ 8 := by
      have : (1920 : ℝ) ≤ Θ ^ 4 := (by norm_num : (1920 : ℝ) ≤ 100 ^ 4).trans (pow_le_pow_left₀ (by norm_num) hΘ 4)
      have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
      calc 1920 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right this h4
        _ = Θ ^ 8 := by ring
    have aux_sym_7150 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have aux_sym_5406 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right aux_sym_5406 hϖ.le
      linarith
    linarith
  have h_step_1806 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [h_step_52427]; field_simp
    rw [this]
    calc ((aux_sym_4323 v : ℝ≥0) : ℝ) * ((sc.T)⁻¹ / 4) ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul_of_nonneg_right h_step_19795 (by positivity)
      _ = (sc.T)⁻¹ := by ring
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, aux_sym_740.mono hu hrange, hd.trans h_step_1806⟩

end aux_sym_10207.AuxNs77.AuxNs909.AuxNs6680
