module
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.General.NnrealEq14
public import Proofs.Measure.MeasureZmodDistDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureLogNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

theorem log_le_lem_374 {S S₁ : ℝ} (hS₁ : 10 ^ 40 ≤ S₁) (hS : S₁ ^ 8 ≤ S) :
    S₁ ^ 7 * Real.log S ≤ S / 10 ^ 12 := by
  have h_step_45509 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have hP0 : 0 < S₁ ^ 7 := pow_pos h_step_45509 7
  have hS0 : 0 < S := lt_of_lt_of_le (pow_pos h_step_45509 8) hS
  have hu1 : 1 ≤ S / S₁ ^ 8 := by rw [le_div_iff₀ (pow_pos h_step_45509 8)]; linarith
  have h_step_13458 : S = S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by field_simp <;> ring
  have h_step_39578 : Real.log S = Real.log (S / S₁ ^ 8) + 8 * Real.log S₁ := by
    rw [Real.log_div hS0.ne' (pow_pos h_step_45509 8).ne', Real.log_pow]; push_cast; ring
  have hlu : Real.log (S / S₁ ^ 8) ≤ S / S₁ ^ 8 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < S / S₁ ^ 8)]
  have hsq := Real.sq_sqrt h_step_45509.le
  have h_step_27875 := Real.sqrt_pos.2 h_step_45509
  have aux_sym_2961 : Real.log S₁ ≤ 2 * Real.sqrt S₁ := by
    have := Real.log_le_sub_one_of_pos h_step_27875
    rw [Real.log_sqrt h_step_45509.le] at this
    linarith
  have h_step_26229 : 10 ^ 20 ≤ Real.sqrt S₁ := by
    have := Real.sqrt_le_sqrt (show ((10 : ℝ) ^ 20) ^ 2 ≤ S₁ by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hC : 32 * 10 ^ 12 * Real.sqrt S₁ ≤ S₁ := by
    have := mul_le_mul_of_nonneg_left h_step_26229 (Real.sqrt_nonneg S₁)
    have h2 : Real.sqrt S₁ * Real.sqrt S₁ = S₁ := Real.mul_self_sqrt h_step_45509.le
    nlinarith
  have f1 : S₁ ^ 7 * Real.log (S / S₁ ^ 8) ≤ S₁ ^ 7 * (S / S₁ ^ 8) := mul_le_mul_of_nonneg_left hlu hP0.le
  have f2 : S₁ ^ 7 * Real.log S₁ ≤ S₁ ^ 7 * (2 * Real.sqrt S₁) := mul_le_mul_of_nonneg_left aux_sym_2961 hP0.le
  have aux_sym_2616 : S₁ ^ 7 * (32 * 10 ^ 12 * Real.sqrt S₁) ≤ S₁ ^ 7 * S₁ := mul_le_mul_of_nonneg_left hC hP0.le
  have aux_sym_9157 : S₁ ^ 7 * S₁ ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by
    have := mul_le_mul_of_nonneg_left hu1 (mul_pos hP0 h_step_45509).le
    linarith
  have aux_sym_3991 : S₁ ^ 7 * (S / S₁ ^ 8) * (2 * 10 ^ 12) ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP0.le (by linarith))
  rw [h_step_39578]
  nth_rewrite 2 [h_step_13458]
  linarith

theorem aux_le_lem_9314 (β : ℝ) (r : ℕ) (l : Fin (aux_sym_637 β r + 1)) : (nnrealDef_89 β r l : ℝ) ≤ 1 := by
  have h : ((aux_sym_637 β r - l + r : ℕ) : ℝ≥0) ≤ (aux_sym_3513 β r : ℝ≥0) := by
    exact_mod_cast (show aux_sym_637 β r - (l : ℕ) + r ≤ aux_sym_3513 β r by unfold aux_sym_3513; omega)
  have := div_le_one_of_le₀ h (by positivity)
  unfold nnrealDef_89
  exact_mod_cast this

theorem sum_le_lem_372 (β : ℝ) (r : ℕ) : ∑ l, (nnrealDef_89 β r l : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by
  refine (Finset.sum_le_sum fun l _ => aux_le_lem_9314 β r l).trans ?_
  simp

theorem aux_le_lem_2403 {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {q : ℕ} [NeZero q] (v : AuxNs269) (q' : ℕ) [NeZero q'] (Y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q)) :
    aux_sym_1607 (aux_sym_9018 (β := β) v q' Y) ≤ aux_sym_1607 Y := by
  have h1 := aux_sym_10207.aux_sym_86.le_of_zmod_nnreal_lem_15 (w := w) (q := fun _ : aux_sym_4585 Φ β r => q) (q' := fun _ : aux_sym_4585 Φ β r => q')
    v (2 * r : ℝ≥0) (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) Y)
  rw [aux_sym_10207.AuxNs259.NnrealNs4.eq_of_nnreal_lem_146] at h1
  unfold aux_sym_9018
  rw [aux_sym_10207.AuxNs259.NnrealNs4.eq_of_nnreal_lem_146]
  have hρ : (0 : ℝ) < (aux_sym_3513 β r : ℝ) := by
    have : 0 < aux_sym_3513 β r := by unfold aux_sym_3513; omega
    exact_mod_cast this
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h2

theorem log_sqrt_le_lem_78 {ρ r' N z R D δ S S₁ W K : ℝ} (hK : 10 ^ 40 ≤ K) (hρ : 2 ≤ ρ) (hr' : 0 ≤ r') (hN : 0 ≤ N)
    (hz : 1 ≤ z) (hR : 0 ≤ R) (h_step_30850 : 0 ≤ W) (aux_sym_6200 : W ≤ r' + 1) (hr : AuxStruct74 S S₁ δ)
    (hS₁ : K * ρ * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁) * (r' + 1) ≤ S₁)
    (hD : ρ * (r' + 1) ^ 2 * D ≤ S / 10 ^ 10) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * D + (r' + 1) * S₁ ^ 6 * Real.log S ≤ S ∧
    1 ≤ Real.sqrt ((r' + 1) * (N * z + 1)) ∧ Real.sqrt ((r' + 1) * (N * z + 1)) ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧
    ρ * ((r' + 1) * (R + δ)) + 20 * (ρ + 1) * Real.sqrt ((r' + 1) * (N * z + 1)) *
      (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) + ρ + 3 ≤ S₁ ∧
    ρ * (W * D + (r' + 1) * S₁ ^ 6 * Real.log S) + (ρ + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 ∧
    Real.sqrt ((r' + 1) * (N * z + 1)) * (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) ≤
      3 * ((r' + 1) * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁)) := by
  have h_step_14824 := hr.fld_2679
  have h_step_32629 := hr.fld_1423
  have hδ1 := hr.fld_2776
  have aux_sym_5782 := hr.fld_780
  have h_step_4953 := hr.fld_1307
  have h_step_45509 : 0 < S₁ := by linarith
  have aux_sym_6035 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr h_step_45509) h_step_32629
  have h_step_28299 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_step_45509]; linarith [Real.exp_one_lt_d9]
  have h_step_39578 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_step_55697 : 0 ≤ N * z := mul_nonneg hN (by linarith)
  set A := Real.sqrt (N * z + 1) with h_step_53407
  have hA1 : 1 ≤ A := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_step_37854 : 0 ≤ A := by linarith
  set X := R + 1 + A * Real.log S₁ with h_step_47152
  have h_step_34477 : A ≤ A * Real.log S₁ := le_mul_of_one_le_right h_step_37854 h_step_28299
  have hX1 : 1 ≤ X := by linarith
  set B := Real.sqrt (r' + 1) with h_step_18648
  have hB1 : 1 ≤ B := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r' + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have h_step_22759 : B ^ 2 = r' + 1 := Real.sq_sqrt (by linarith)
  have h_step_50523 : B ≤ r' + 1 := by
    have : B * 1 ≤ B * B := mul_le_mul_of_nonneg_left hB1 (by linarith)
    linarith
  set σ := Real.sqrt ((r' + 1) * (N * z + 1)) with h_step_55035
  have h_step_10262 : σ = B * A := Real.sqrt_mul (by linarith) _
  have hσ1 : 1 ≤ σ := by rw [h_step_10262]; exact one_le_mul_of_one_le_of_one_le hB1 hA1
  have h_step_50796 : σ ≤ (r' + 1) * A := by rw [h_step_10262]; exact mul_le_mul_of_nonneg_right h_step_50523 h_step_37854
  have h_step_8187 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have hQP : (r' + 1) * X * 1 ≤ (r' + 1) * X * ρ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_1489 : ρ * 1 ≤ ρ * (X * (r' + 1)) :=
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hX1 (by linarith)) (by linarith)
  have hP0 : 0 ≤ ρ * X * (r' + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_step_36931 : (r' + 1) * 1 ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
  have hKP : 10 ^ 40 * (ρ * X * (r' + 1)) ≤ S₁ :=
    le_trans (mul_le_mul_of_nonneg_right hK hP0) (by linarith)
  have h_step_7582 : 10 ^ 40 ≤ S₁ := by linarith
  have hPL := log_le_lem_374 h_step_7582 aux_sym_5782
  have h_step_425 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_step_39578
  have hL : S₁ * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 12 := by
    have : S₁ * (S₁ ^ 6 * Real.log S) = S₁ ^ 7 * Real.log S := by ring
    linarith
  have hρr : ρ * (r' + 1) * 1 ≤ ρ * (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (mul_nonneg (by linarith) (by linarith))
  have g1 : (ρ * (r' + 1)) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_425
  have g2 : (ρ + 3) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_425
  have aux_sym_8244 : (r' + 1) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_425
  have h_step_3241 : (r' + 1) * D ≤ S / 10 ^ 10 ∧ ρ * (W * D) ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · have e1 : W * D ≤ (r' + 1) * D := mul_le_mul_of_nonneg_right aux_sym_6200 hD0
      have e2 : (r' + 1) * D ≤ (ρ * (r' + 1)) * ((r' + 1) * D) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) hD0)
          (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      have aux_sym_7858 : ρ * (W * D) ≤ ρ * ((r' + 1) * D) := mul_le_mul_of_nonneg_left e1 (by linarith)
      have aux_sym_755 : ρ * ((r' + 1) * D) ≤ ρ * ((r' + 1) * ((r' + 1) * D)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg (by linarith) hD0) (by linarith))
          (by linarith)
      constructor <;> linarith
    · have e1 : 0 ≤ W * (-D) := mul_nonneg h_step_30850 (by linarith)
      have e2 : 0 ≤ ρ * (W * (-D)) := mul_nonneg (by linarith) e1
      have aux_sym_7858 : 0 ≤ (r' + 1) * (-D) := mul_nonneg (by linarith) (by linarith)
      constructor <;> linarith
  have h_step_34668 : 1 / δ ≤ S₁ := by
    rw [div_le_iff₀ aux_sym_6035]; rw [div_le_iff₀ h_step_45509] at h_step_32629; linarith
  have h_step_31429 : (r' + 1) * A ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_23319 : σ ≤ S₁ := by linarith
  have h_step_15412 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_eq_mul_one_div, sq]; exact mul_le_mul h_step_23319 h_step_34668 (one_div_pos.mpr aux_sym_6035).le h_step_45509.le
  have h_step_36662 : Real.log (σ / δ) ≤ 2 * Real.log S₁ := by
    have := Real.log_le_log (div_pos (by linarith) aux_sym_6035) h_step_15412
    rw [Real.log_pow] at this; push_cast at this; linarith
  have aux_sym_5336 : σ * (1 + Real.log (σ / δ)) ≤ σ * (3 * Real.log S₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have aux_sym_5555 : σ * Real.log S₁ ≤ (r' + 1) * A * Real.log S₁ := mul_le_mul_of_nonneg_right h_step_50796 (by linarith)
  have aux_sym_3657 : (r' + 1) * (A * Real.log S₁) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_step_36291 : σ * (1 + Real.log (σ / δ)) ≤ 3 * ((r' + 1) * X) := by linarith
  have aux_sym_9236 : (ρ + 1) * (σ * (1 + Real.log (σ / δ))) ≤ (ρ + 1) * (3 * ((r' + 1) * X)) :=
    mul_le_mul_of_nonneg_left h_step_36291 (by linarith)
  have aux_sym_4183 : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
  have aux_sym_7150 : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have aux_sym_9378 : (r' + 1) * (R + 1) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, hσ1, h_step_23319, by linarith, by linarith, by linarith, by linarith, h_step_36291⟩

theorem aux_le_lem_1740 {t K r' X B R δ o R₀ h_step_27737 : ℝ} (ht : 1 ≤ t) (hK : 10 ^ 40 ≤ K) (hr' : 0 ≤ r') (hX1 : 1 ≤ X)
    (hB : 1 ≤ B) (ho : 0 ≤ o) (hδ : δ ≤ 1) (h_step_20630 : R + δ ≤ X) (h_step_36291 : h_step_27737 ≤ 3 * ((r' + 1) * X))
    (hR₀ : t * (K * X * (r' + 1) + K * B * (o + 1)) + 2 ≤ R₀) :
    t * ((r' + 1) * (R + δ) + 40 * h_step_27737 + 4 + (B * o + δ + 6 * δ)) + 4 ≤ R₀ := by
  have f1 : (r' + 1) * (R + δ) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left h_step_20630 (by linarith)
  have f2 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have aux_sym_2616 : 127 * ((r' + 1) * X) ≤ K * ((r' + 1) * X) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have aux_sym_9157 : 7 * (B * (o + 1)) ≤ K * (B * (o + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  have aux_sym_3991 : 0 ≤ B * o := mul_nonneg (by linarith) ho
  have hI : (r' + 1) * (R + δ) + 40 * h_step_27737 + 4 + (B * o + δ + 6 * δ) + 2 ≤ K * X * (r' + 1) + K * B * (o + 1) := by
    linarith
  have aux_sym_2362 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ t)
  linarith

theorem log_le_lem_496 {t K aux_sym_2554 B r' ν o δ R₀ aux_sym_3200 aux_sym_5128 h_step_6251 aux_sym_7877 h_step_5545 M aux_sym_1764 aux_sym_10416 aux_sym_3657 : ℝ} (aux_sym_9068 : aux_sym_3657 = 3)
    (ht : 1 ≤ t) (hK : 10 ^ 40 * (|aux_sym_2554| + 1) ≤ K) (hB : 1 ≤ B) (aux_sym_4104 : B ^ 2 = r' + 1) (hν : 0 ≤ ν)
    (ho : 0 ≤ o) (hδ : δ ≤ 1) (hR₀ : 2 ≤ R₀) (h_step_48459 : 0 ≤ aux_sym_5128) (h_step_26582 : 0 ≤ aux_sym_1764) (aux_sym_2854 : aux_sym_1764 ≤ 7 / 5)
    (h_step_34176 : 0 ≤ aux_sym_10416) (aux_sym_4302 : aux_sym_10416 ≤ 2 * Real.log (2 * R₀)) (h_step_22617 : 0 ≤ h_step_5545) (aux_sym_7333 : 0 ≤ M)
    (hM : M ≤ t * (B * ν + (B * o + δ + 6 * δ)) + 4) (h_step_34918 : h_step_5545 ≤ 3 * M ^ 2)
    (h_step_49945 : aux_sym_7877 ≤ 3 * (t * (aux_sym_3200 + (r' + 1) * aux_sym_5128 + 3 * aux_sym_5128)))
    (hF : h_step_6251 ≤ aux_sym_7877 + aux_sym_2554 * aux_sym_3657 ^ 2 * aux_sym_1764 * h_step_5545 + aux_sym_2554 * aux_sym_3657 * R₀ * aux_sym_10416) :
    h_step_6251 / (aux_sym_3657 * t) ≤ aux_sym_3200 + K * t * (r' + 1) * (ν + o + 1) ^ 2 + K * R₀ * Real.log (2 * R₀) / t +
      K * (r' + 1) ^ 2 * aux_sym_5128 := by
  subst aux_sym_9068
  have aux_sym_9449 : 0 < t := by linarith
  have hK1 : 10 ^ 40 ≤ K := by linarith [abs_nonneg aux_sym_2554]
  have h_step_24839 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r' + 1 := by nlinarith
  have h_step_33655 : 0 ≤ (r' + 1) * (ν + o + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a1 : t * δ ≤ t := mul_le_of_le_one_right (by linarith) hδ
  have a2 : t ≤ t * B := le_mul_of_one_le_right (by linarith) hB
  have a3 : 0 ≤ t * B * (ν + o) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_step_53895 : M ≤ 11 * (t * B * (ν + o + 1)) := by linarith
  have hM2 : M ^ 2 ≤ 121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by
    have h1 := mul_self_le_mul_self aux_sym_7333 h_step_53895
    have h2 : (11 * (t * B * (ν + o + 1))) * (11 * (t * B * (ν + o + 1))) =
        121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by rw [← aux_sym_4104]; ring
    have h3 : M ^ 2 = M * M := sq M
    linarith
  have aux_sym_4786 : 0 ≤ t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2) := mul_nonneg (sq_nonneg _) h_step_33655
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * t)]
  have e1 : K * R₀ * Real.log (2 * R₀) / t * (3 * t) = 3 * (K * R₀ * Real.log (2 * R₀)) := by
    field_simp <;> ring
  have hsq : r' + 1 ≤ (r' + 1) ^ 2 := by nlinarith
  have aux_sym_2065 : 4 * (r' + 1) ^ 2 ≤ K * (r' + 1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have f1 : t * aux_sym_5128 * ((r' + 1) + 3) ≤ t * aux_sym_5128 * (K * (r' + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) h_step_48459)
  have f2 : aux_sym_2554 * (9 * aux_sym_1764 * h_step_5545) ≤ |aux_sym_2554| * (9 * aux_sym_1764 * h_step_5545) :=
    mul_le_mul_of_nonneg_right (le_abs_self aux_sym_2554) (mul_nonneg (mul_nonneg (by norm_num) h_step_26582) h_step_22617)
  have aux_sym_2616 : aux_sym_1764 * h_step_5545 ≤ 7 / 5 * h_step_5545 := mul_le_mul_of_nonneg_right aux_sym_2854 h_step_22617
  have aux_sym_9157 : |aux_sym_2554| * (9 * aux_sym_1764 * h_step_5545) ≤ |aux_sym_2554| * (4574 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have aux_sym_3991 : 4574 * |aux_sym_2554| * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) ≤
      3 * K * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg aux_sym_2554]) aux_sym_4786
  have aux_sym_2362 : aux_sym_2554 * (3 * R₀ * aux_sym_10416) ≤ |aux_sym_2554| * (3 * R₀ * aux_sym_10416) :=
    mul_le_mul_of_nonneg_right (le_abs_self aux_sym_2554) (mul_nonneg (by linarith) h_step_34176)
  have aux_sym_6272 : |aux_sym_2554| * (3 * R₀ * aux_sym_10416) ≤ |aux_sym_2554| * (3 * R₀ * (2 * Real.log (2 * R₀))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_4302 (by linarith)) (abs_nonneg _)
  have aux_sym_1203 : 6 * |aux_sym_2554| * (R₀ * Real.log (2 * R₀)) ≤ 3 * K * (R₀ * Real.log (2 * R₀)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg aux_sym_2554]) (mul_nonneg (by linarith) h_step_24839)
  linarith

end aux_sym_10207.AuxNs200.MeasureLogNs

