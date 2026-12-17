module
public import Proofs.Measure.MeasureZmodFilterLe2
public import Proofs.Measure.MeasureFilterDistLe20
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.AuxNs6680

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem finset_exists_of_log_nnreal_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {κ m aux_sym_10933 C : ℕ} [NeZero aux_sym_10933] {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ}
    (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hC : 8 ≤ C) (hϖ : 0 < (ϖ : ℝ))
    (hR : (ϖ : ℝ) * Θ ^ C ≤ R) (h_step_18338 : Real.log aux_sym_10933 ≤ Θ) (h_step_8625 : Real.log sc.T ≤ Θ) :
    (∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (AuxNs207.nnreal_aux (nnrealDef_215 m 0 v) id
        (auxDef_66 (w := w) 0 v (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933)))) ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    (∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) 0 v (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933)))
        ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    ∃ R₀ : ℕ, AuxNs207.AuxNs5581 (AuxStruct302.aux_sym_8746 (w := w) (Γ := aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933) 1) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  have h_step_17854 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_9666 : sc.T ≠ 0 := aux_sym_4786.ne'
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr aux_sym_4786
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_28855 : (0 : ℝ) < Θ := by linarith
  have hσ : (1 : ℝ) ≤ Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : ∀ X : aux_sym_1797 → aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933, AuxNs2909 X → aux_sym_4249.aux_sym_1256.H X ≤ Θ ^ 2 := by
    intro X hX
    have hcard : Fintype.card (aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933) = aux_sym_10933 ^ κ := by
      simp [aux_sym_8954, AuxStruct196, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have hN1 : (1 : ℝ) ≤ aux_sym_10933 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne aux_sym_10933)
    have h_step_17229 : 0 ≤ Real.log aux_sym_10933 := Real.log_nonneg hN1
    calc aux_sym_4249.aux_sym_1256.H X ≤ Real.log (Fintype.card (aux_sym_8954 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933)) :=
          log_card_le_lem_38 hX.1
      _ = κ * Real.log aux_sym_10933 := by rw [hcard]; push_cast; rw [Real.log_pow]
      _ ≤ Θ * Θ := mul_le_mul hκ h_step_18338 h_step_17229 h_step_23845
      _ = Θ ^ 2 := by ring
  obtain ⟨δ, h_step_52427⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m + 4) := ⟨_, rfl⟩
  have h_step_53195 : (0 : ℝ) < 4 * m + 4 := by linarith
  have hδ : 0 < δ := by rw [h_step_52427]; exact div_pos he0 h_step_53195
  have h_step_50908 : δ ≤ (sc.T)⁻¹ := by
    rw [h_step_52427]; exact div_le_self he0.le (by linarith)
  have hδ₁ : δ ≤ 1 := h_step_50908.trans (inv_le_one_of_one_le₀ (by linarith))
  have h_step_39971 : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
    rw [h_step_52427, mul_div_assoc', div_le_div_iff₀ h_step_53195 (by norm_num)]
    nlinarith
  have hL : Real.log (Θ / δ) = Real.log Θ + Real.log (4 * m + 4) + Real.log sc.T := by
    have : Θ / δ = Θ * (4 * m + 4) / (sc.T)⁻¹ := by rw [h_step_52427]; field_simp
    rw [this, Real.log_div (mul_pos h_step_28855 h_step_53195).ne' he0.ne', Real.log_mul h_step_28855.ne' h_step_53195.ne', Real.log_inv]
    ring
  have h_step_38994 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos h_step_28855
  have h_step_2231 : Real.log (4 * m + 4) ≤ 4 * m + 4 - 1 := Real.log_le_sub_one_of_pos h_step_53195
  have h_step_37854 : 0 ≤ 1 + Real.log (Θ / δ) := by
    rw [hL]
    have := Real.log_nonneg hσ
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * m + 4 by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ sc.T by linarith)
    linarith
  have hA : 1 + Real.log (Θ / δ) ≤ 7 * Θ := by rw [hL]; linarith
  have hr0 : 0 ≤ 20 * Θ * (1 + Real.log (Θ / δ)) := mul_nonneg (by linarith) h_step_37854
  have h_step_48368 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ 140 * Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 20 * Θ)
    nlinarith
  have h_step_5519 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    have aux_sym_5406 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ hσ hC
    have := mul_le_mul_of_nonneg_right aux_sym_5406 hϖ.le
    linarith
  have h_step_35382 : 560 * Θ ^ 3 ≤ Θ ^ 8 := by
    have h5 : (560 : ℝ) ≤ Θ ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 5
      norm_num at this
      linarith
    calc 560 * Θ ^ 3 ≤ Θ ^ 5 * Θ ^ 3 := mul_le_mul_of_nonneg_right h5 (pow_nonneg h_step_23845 3)
      _ = Θ ^ 8 := by ring
  have hr1 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ (R : ℝ) / ϖ := by nlinarith
  have hF : ∀ v, AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) 0 v (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933)))
      ((aux_sym_4323 v : ℝ) * ((0 : ℕ) * (20 * 1 * (1 + Real.log (1 / 1))))) ((aux_sym_4323 v : ℝ) * ((0 : ℕ) * 1)) := fun v =>
    aux_sym_10207.AuxNs1162.log_lem_22 (w := w) (m := 0) v (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933) (aux_sym_4323 v) le_rfl one_pos le_rfl
      (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))
  refine ⟨fun v => ?_, fun v => ?_, ⟨R, ?_⟩⟩
  · intro X hX
    have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
    have hρ : ((nnrealDef_215 m 0 v : ℝ≥0) : ℝ) ≤ m := by cases v <;> simp [nnrealDef_215]
    obtain ⟨u₀, h_step_22970, hd₀⟩ := hF v X hX
    obtain ⟨y, hy, h_step_33282, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 (Z := fun o => id (X o)) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨u₀ ⊞₂ (aux_sym_4323 v) • ((nnrealDef_215 m 0 v) • y), ?_, ?_⟩
    · refine (h_step_22970.box ((hy.range.smul (nnrealDef_215 m 0 v)).smul (aux_sym_4323 v))).mono ?_
      have k : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (((nnrealDef_215 m 0 v : ℝ≥0) : ℝ) * (20 * Θ * (1 + Real.log (Θ / δ)))) ≤
          4 * (Θ * (140 * Θ ^ 2)) :=
        mul_le_mul h_step_19795 (mul_le_mul (hρ.trans hm) h_step_48368 hr0 h_step_23845) (mul_nonneg (nnrealDef_215 m 0 v).2 hr0) (by norm_num)
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      nlinarith
    · show dist _ ((aux_sym_4323 v) • ((auxDef_66 (w := w) 0 v (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933)).Y X ⊞₂
          (nnrealDef_215 m 0 v) • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o))) ≤ _
      rw [aux_sym_10020.aux_sym_7451]
      refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
      have e1 : dist u₀ ((aux_sym_4323 v) • (auxDef_66 (w := w) 0 v (finsetDef_400 ({0} : Finset (AuxStruct196 κ 0 → ℤ)) aux_sym_10933)).Y X) ≤ 0 := by
        have := hd₀
        simp only [Nat.cast_zero, zero_mul, mul_zero] at this
        exact this
      have e2 : dist ((aux_sym_4323 v) • ((nnrealDef_215 m 0 v) • y)) ((aux_sym_4323 v) • ((nnrealDef_215 m 0 v) • aux_sym_9505 w.A.toAuxStruct53 fun o => id (X o))) ≤
          ((aux_sym_4323 v : ℝ≥0) : ℝ) * (((nnrealDef_215 m 0 v : ℝ≥0) : ℝ) * δ) := by
        rw [aux_sym_10020.dist_eq_of_nnreal_lem, aux_sym_10020.dist_eq_of_nnreal_lem]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_33282 (nnrealDef_215 m 0 v).2) (aux_sym_4323 v).2
      have k : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (((nnrealDef_215 m 0 v : ℝ≥0) : ℝ) * δ) ≤ 4 * (m * δ) :=
        mul_le_mul h_step_19795 (mul_le_mul_of_nonneg_right hρ hδ.le) (mul_nonneg (nnrealDef_215 m 0 v).2 hδ.le) (by norm_num)
      linarith
  · intro X hX
    obtain ⟨u, hu, hd⟩ := hF v X hX
    refine ⟨u, hu.mono ?_, hd.trans ?_⟩
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact he0.le
  · intro X hX
    obtain ⟨y, hy, h_step_33282, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 (Z := X) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨(1 : ℝ≥0) • y, (hy.range.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul]; exact hr1
    · show dist _ ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 X) ≤ _
      rw [aux_sym_10020.dist_eq_of_nnreal_lem, NNReal.coe_one, one_mul]
      exact h_step_33282.trans h_step_50908

end aux_sym_10207.AuxNs77.AuxNs909.AuxNs6680
