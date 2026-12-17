module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureFilterDistLe20

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs969.AuxNs2631

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem log_nnreal_le_lem_22 : ∃ C₀ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl aux_sym_2565 : ℕ) (C : ℕ),
      AuxNs6858 C c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565 → C₀ ≤ C →
    ∀ 𝓔 : Finset (AuxStruct196 κ m → ℤ), Function.Injective (finsetDef_400 𝓔 N) →
    ∀ aux_sym_2776 : ℝ, (∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) → Real.log aux_sym_2776 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → ∀ v : AuxNs269,
      AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) ((R : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨8, 1, ?_⟩
  intro c hc w sc g _ ε Θ r κ m N _ ϖ i₀ kl aux_sym_2565 C h_step_40194 hC 𝓔 hinj aux_sym_2776 h_step_15686 h_step_33487 R hR1 v
  have hΘ : (100 : ℝ) ≤ Θ := h_step_40194.aux_sym_1209
  have hm1 : 1 ≤ m := h_step_40194.fld_1701
  have h_step_16459 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_step_22233 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_40194.fld_1062) h_step_40194.r_le
  have h_step_14765 : (κ : ℝ) ≤ Θ := h_step_40194.fld_2473
  have h_step_17854 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [h_step_40194.exp_fld_16]
    have := g.fld_2271
    positivity
  have h_step_3777 : (8 : ℝ) ≤ C := by exact_mod_cast hC
  have h_step_8625 : Real.log sc.T ≤ Θ := by
    have hε0 : 0 < ε := h_step_40194.ε_pos
    have aux_sym_3785 : ε ≤ 1 / 10 := h_step_40194.aux_sym_4997
    have h_step_21241 : (1 : ℝ) ≤ (C : ℝ) / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ r := one_le_pow₀ h_step_21241
    have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have hN := h_step_40194.aux_sym_3267
    have h_step_37502 : sc.T ≤ (N : ℝ) := by
      have : sc.T ^ c ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by positivity) hp
      linarith
    exact (Real.log_le_log aux_sym_4786 h_step_37502).trans h_step_40194.log_fld_41
  set h_step_51032 : ℝ := max aux_sym_2776 1 with h_step_37462
  have h1 : 1 ≤ h_step_51032 := le_max_right _ _
  have hR' : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ h_step_51032 := fun x α => (h_step_15686 x α).trans (le_max_left _ _)
  set σ : ℝ := 2 * Θ ^ 2 with h_step_55035
  have hσ : 1 ≤ σ := by nlinarith
  have h_step_49230 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_51032) ≤ σ ^ 2 := by
    have h_step_22923 : Real.log h_step_51032 ≤ Θ ^ 2 := by
      rcases le_total aux_sym_2776 1 with h | h
      · rw [h_step_37462, max_eq_right h, Real.log_one]; positivity
      · rw [h_step_37462, max_eq_left h]; exact h_step_33487
    have h_step_27671 : Real.log (3 * h_step_51032) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have h_step_17229 : 0 ≤ Real.log (3 * h_step_51032) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_step_14765 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_51032) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 h_step_27671 h_step_17229 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have aux_sym_7858 : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have aux_sym_755 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [h_step_55035]; ring
    linarith
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr aux_sym_4786
  have he1 : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set δ : ℝ := (sc.T)⁻¹ / (4 * m) with h_step_52427
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_52427, div_le_one (by positivity)]; nlinarith
  have h := aux_sym_10207.AuxNs1162.log_of_nnreal_finset_lem (w := w) hinj h1 hR' v (aux_sym_4323 v) hσ h_step_49230 hδ hδ₁
  have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
  have h_step_55678 : (0 : ℝ) ≤ ((aux_sym_4323 v : ℝ≥0) : ℝ) := (aux_sym_4323 v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + Real.log sc.T := by
    have : σ / δ = σ * (4 * m) / (sc.T)⁻¹ := by rw [h_step_52427]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring
  have h_step_20021 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_step_2231 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_step_8590 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_step_40054 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_step_37385 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [h_step_55035] at h_step_20021; nlinarith
  have hrange : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have aux_sym_5336 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h_step_37854 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
    have aux_sym_5555 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul h_step_22233 aux_sym_5336 (by positivity) (by positivity)
    have aux_sym_3657 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤
        4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul h_step_19795 aux_sym_5555 (by positivity) (by norm_num)
    have aux_sym_9236 : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [h_step_55035]; ring
    have aux_sym_4183 : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have aux_sym_7150 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
      rw [le_div_iff₀ hϖ]
      have aux_sym_5406 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ (by linarith) hC
      have := mul_le_mul_of_nonneg_right aux_sym_5406 hϖ.le
      linarith
    linarith
  have h_step_1806 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * δ) ≤ (sc.T)⁻¹ := by
    have : (m : ℝ) * δ = (sc.T)⁻¹ / 4 := by rw [h_step_52427]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, aux_sym_740.mono hu hrange, hd.trans h_step_1806⟩

end aux_sym_10207.Filter.AuxNs969.AuxNs2631
