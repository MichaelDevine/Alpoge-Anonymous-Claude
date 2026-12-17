module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureDistLogEq5
public import Proofs.Topology.EventuallyFilterDistDefs3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

private theorem aux_le_lem_6540 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] [Nonempty Γ] {y : AuxStruct302 w Γ}
    {R D o : ℝ} (h : AuxNs243 y R D o) : 0 ≤ R ∧ 0 ≤ o := by
  obtain ⟨E, J, -, hE, -⟩ := aux_sym_4249.aux_sym_1256.aux_lem_31689 Γ ∅
  obtain ⟨x, hx, hd⟩ := h E hE
  exact ⟨aux_sym_4249.aux_sym_1256.AuxNs57.IsRat.aux_le_lem_620 hx, le_trans dist_nonneg hd⟩

private theorem log_le_lem_780 {S S₁ δ : ℝ} (hr : AuxNs207.AuxStruct74 S S₁ δ) : S₁ ^ 7 * Real.log S ≤ 8 * S := by
  have hS : 0 < S := by linarith [hr.fld_1307]
  have hS₁ : 0 ≤ S₁ := by linarith [hr.fld_2679]
  have h_step_43133 : Real.exp (Real.log S / 8) ^ 8 = S := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (8 : ℝ) * (Real.log S / 8) = Real.log S by ring, Real.exp_log hS]
  have aux_sym_9449 : 0 ≤ Real.exp (Real.log S / 8) := (Real.exp_pos _).le
  have aux_sym_5417 : Real.log S ≤ 8 * Real.exp (Real.log S / 8) := by
    have := Real.add_one_le_exp (Real.log S / 8)
    linarith
  have h_step_38615 : S₁ ≤ Real.exp (Real.log S / 8) := by
    have h_step_21241 : S₁ ^ 8 ≤ Real.exp (Real.log S / 8) ^ 8 := by rw [h_step_43133]; exact hr.fld_780
    exact (pow_le_pow_iff_left₀ hS₁ aux_sym_9449 (by norm_num)).1 h_step_21241
  have h_step_46413 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.fld_1307])
  calc S₁ ^ 7 * Real.log S ≤ Real.exp (Real.log S / 8) ^ 7 * (8 * Real.exp (Real.log S / 8)) :=
        mul_le_mul (pow_le_pow_left₀ hS₁ h_step_38615 7) aux_sym_5417 h_step_46413 (by positivity)
    _ = 8 * Real.exp (Real.log S / 8) ^ 8 := by ring
    _ = 8 * S := by rw [h_step_43133]

private theorem log_le_lem_716 {S S₁ δ : ℝ} (hr : AuxNs207.AuxStruct74 S S₁ δ) : 1 ≤ Real.log S₁ := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.fld_2679
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem sum_le_lem_372 (β : ℝ) (r : ℕ) : ∑ l, (nnrealDef_89 β r l : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (aux_sym_637 β r + 1), (nnrealDef_89 β r l : ℝ) ≤ 1 := by
    intro l
    unfold nnrealDef_89
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    rcases (Nat.cast_nonneg (aux_sym_3513 β r) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]
      have : aux_sym_637 β r - (l : ℕ) + r ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
      exact_mod_cast this
  calc ∑ l, (nnrealDef_89 β r l : ℝ) ≤ ∑ _l : Fin (aux_sym_637 β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = (aux_sym_637 β r : ℝ) + 1 := by simp


private theorem aux_le_lem_6315 {ρ r' R s L δ S₁ aux_sym_1409 W aux_sym_10233 aux_sym_7644 σ ℓ o aux_sym_1581 : ℝ} (h_step_18911 : 2 ≤ ρ) (h_step_12099 : r' + 2 ≤ ρ)
    (h_step_23892 : 0 ≤ r') (h_step_12408 : 0 ≤ R) (hs1 : 1 ≤ s) (aux_sym_9303 : 1 ≤ L) (aux_sym_6035 : 0 < δ) (hδ1 : δ ≤ 1) (hSR : 0 ≤ aux_sym_1409)
    (h_step_30850 : 0 ≤ W) (hK : S₁ * W ≤ 8 * aux_sym_1409) (h_step_29530 : 0 ≤ aux_sym_10233) (h_step_24194 : aux_sym_10233 ≤ r' + 1) (h_step_43624 : 0 ≤ aux_sym_7644)
    (h_step_13365 : ρ * (r' + 1) ^ 2 * aux_sym_7644 ≤ aux_sym_1409 / 10 ^ 10) (hC : 10 ^ 12 * ρ * (R + 1 + s * L) * (r' + 1) ≤ S₁)
    (hσ : σ ≤ (r' + 1) * s) (hσ1 : 1 ≤ σ) (hℓ : ℓ ≤ 3 * L) (h_step_6812 : 0 ≤ ℓ) (ho : 0 ≤ o) (hsN : 0 ≤ aux_sym_1581) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * aux_sym_7644 + (r' + 1) * W ≤ aux_sym_1409 ∧ σ ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧ aux_sym_10233 * aux_sym_7644 + (r' + 1) * W ≤ aux_sym_1409 / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤ S₁ ∧
    ρ * (aux_sym_10233 * aux_sym_7644 + (r' + 1) * W) + W + (r' + 2) * W ≤ aux_sym_1409 / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      ρ * (10 ^ 12 * (R + 1 + s * L) * (r' + 1) - δ) ∧
    ρ * (aux_sym_10233 * aux_sym_7644 + (r' + 1) * W) + W + (r' + 2) * W ≤ ρ * (aux_sym_1409 / 10 ^ 8 - W) ∧
    ρ * (aux_sym_1581 * o + δ) + δ + (2 * ρ + r' + 3) * δ ≤ ρ * (10 ^ 12 * (aux_sym_1581 * o + δ) - δ) := by
  have hN1 : 1 ≤ r' + 1 := by linarith
  have hsL : 1 ≤ s * L := by nlinarith only [hs1, aux_sym_9303]
  have hA1 : 1 ≤ R + 1 + s * L := by linarith
  have h_step_46271 : 2 ≤ ρ * (r' + 1) := by nlinarith only [h_step_18911, hN1]
  have hB : 1 ≤ (r' + 1) * (R + 1 + s * L) := by nlinarith only [hN1, hA1]
  have h_step_55255 : 10 ^ 12 * (ρ * ((r' + 1) * (R + 1 + s * L))) ≤ S₁ := by linarith only [hC]
  have h_step_42846 : 2 ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by nlinarith only [h_step_18911, hB]
  have hP : 10 ^ 12 * (ρ * (r' + 1)) ≤ S₁ := by
    nlinarith only [h_step_55255, mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ ρ * (r' + 1))]
  have h_step_42658 : ρ * (r' + 1) * W ≤ 8 * aux_sym_1409 / 10 ^ 12 := by
    nlinarith only [mul_le_mul_of_nonneg_right hP h_step_30850, hK]
  have h_step_27826 : (r' + 1) * W ≤ 8 * aux_sym_1409 / 10 ^ 12 := by
    nlinarith only [h_step_42658, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ r' + 1)) h_step_30850]
  have h_step_23597 : W ≤ 8 * aux_sym_1409 / 10 ^ 12 := by nlinarith only [h_step_27826, mul_nonneg h_step_23892 h_step_30850]
  have h_step_39790 : ρ * (aux_sym_10233 * aux_sym_7644) ≤ aux_sym_1409 / 10 ^ 10 := by
    have h1 : 0 ≤ (r' + 1) ^ 2 - aux_sym_10233 := by nlinarith only [h_step_24194, hN1]
    nlinarith only [h_step_13365, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h1) h_step_43624]
  have h_step_53109 : aux_sym_10233 * aux_sym_7644 ≤ aux_sym_1409 / 10 ^ 10 := by
    nlinarith only [h_step_39790, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) h_step_29530) h_step_43624]
  have h_step_45163 : (r' + 1) * aux_sym_7644 ≤ aux_sym_1409 / 10 ^ 10 := by
    have h1 : 0 ≤ ρ * (r' + 1) ^ 2 - (r' + 1) := by nlinarith only [h_step_46271, hN1]
    nlinarith only [h_step_13365, mul_nonneg h1 h_step_43624]
  have h_step_42370 : (r' + 1) * (R + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
    nlinarith only [h_step_42846, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s * L)]
  have h_step_34211 : σ * ℓ ≤ (r' + 1) * s * (3 * L) :=
    mul_le_mul hσ hℓ h_step_6812 (by nlinarith only [hN1, hs1])
  have h_step_53707 : 0 ≤ σ * ℓ := mul_nonneg (by linarith) h_step_6812
  have h_step_54120 : (ρ + 1) * (σ * ℓ) ≤ 2 * ρ * ((r' + 1) * s * (3 * L)) := by
    nlinarith only [h_step_34211, h_step_53707, h_step_18911, mul_le_mul_of_nonneg_left h_step_34211 (by linarith : (0 : ℝ) ≤ 2 * ρ)]
  have h_step_13843 : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * (R + 1)) := by
    have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have h_step_41736 : δ + r' + 2 ≤ 2 * (ρ * (r' + 1)) := by nlinarith only [hδ1, h_step_12099, h_step_18911, hN1]
  have h_step_34892 : ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      122 * (ρ * ((r' + 1) * (R + 1 + s * L))) := by
    have e1 : 20 * (ρ + 1) * σ * ℓ = 20 * ((ρ + 1) * (σ * ℓ)) := by ring
    have e2 : ρ * ((r' + 1) * (R + 1 + s * L)) = ρ * ((r' + 1) * (R + 1)) + ρ * ((r' + 1) * s * L) := by ring
    have aux_sym_7858 : 2 * ρ * ((r' + 1) * s * (3 * L)) = 6 * (ρ * ((r' + 1) * s * L)) := by ring
    have h4 : ρ * (r' + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ r' + 1))
        (by linarith : (0 : ℝ) ≤ ρ)
      linarith only [this]
    have h5 : 0 ≤ ρ * ((r' + 1) * (R + 1)) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1)
      exact mul_nonneg (by linarith) this
    have aux_sym_10106 : 0 ≤ ρ * ((r' + 1) * s * L) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L)
      exact mul_nonneg (by linarith) this
    linarith only [e1, e2, aux_sym_7858, h_step_54120, h_step_13843, h_step_41736, h4, h5, aux_sym_10106]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h_step_42370, h_step_55255, h_step_42846]
  · linarith only [h_step_45163, h_step_27826, hSR]
  · have : (r' + 1) * s ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have h1 : (r' + 1) * s ≤ (r' + 1) * (R + 1 + s * L) := by
        nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L - 1)]
      nlinarith only [h1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L))]
    linarith only [this, hσ, h_step_55255, h_step_42846]
  · nlinarith only [hP, h_step_18911, hN1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h_step_23892]
  · have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    linarith only [this, h_step_42370, h_step_55255, h_step_42846]
  · linarith only [h_step_53109, h_step_27826, hSR]
  · linarith only [h_step_34892, h_step_55255, h_step_42846]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [h_step_12099, h_step_18911, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) h_step_30850]
    have e : ρ * (aux_sym_10233 * aux_sym_7644 + (r' + 1) * W) = ρ * (aux_sym_10233 * aux_sym_7644) + ρ * (r' + 1) * W := by ring
    nlinarith only [h1, e, h_step_39790, h_step_42658, hSR]
  · have h1 : 0 ≤ ρ * ((10 ^ 12 - 122) * ((r' + 1) * (R + 1 + s * L)) - δ) := by
      apply mul_nonneg (by linarith)
      nlinarith only [hB, hδ1]
    nlinarith only [h_step_34892, h1]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [h_step_12099, h_step_18911, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) h_step_30850]
    have e : ρ * (aux_sym_10233 * aux_sym_7644 + (r' + 1) * W) = ρ * (aux_sym_10233 * aux_sym_7644) + ρ * (r' + 1) * W := by ring
    have h2 : 0 ≤ (ρ - 1) * (aux_sym_1409 / 10 ^ 8 - W) := mul_nonneg (by linarith) (by linarith only [h_step_23597, hSR])
    nlinarith only [h1, e, h_step_39790, h_step_42658, hSR, h2, h_step_23597]
  · have h1 : 0 ≤ ρ * (aux_sym_1581 * o) := mul_nonneg (by linarith) (mul_nonneg hsN ho)
    have h2 : 0 ≤ ρ * δ := mul_nonneg (by linarith) aux_sym_6035.le
    have h3 : 0 ≤ (2 * ρ - r' - 4) * δ := mul_nonneg (by linarith) aux_sym_6035.le
    nlinarith only [h1, h2, h3]

private theorem log_sqrt_lem_6 {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)) {R D o aux_sym_1409 S₁ h_step_27043 z : ℝ}
    (hnum : aux_sym_25 h η β r k₀) (hr : AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043) (hy : AuxNs243 y R D o)
    (hq : Real.log q ≤ z) (hz : 1 ≤ z)
    (hC : (10 : ℝ) ^ 12 * (aux_sym_3513 β r : ℝ) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((aux_sym_637 β r : ℝ) + 1) ≤ S₁)
    (hD : (aux_sym_3513 β r : ℝ) * ((aux_sym_637 β r : ℝ) + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10) (i : Fin 3) :
    AuxNs243 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) y))
      ((10 : ℝ) ^ 12 * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) *
        ((aux_sym_637 β r : ℝ) + 1))
      (aux_sym_1409 / 10 ^ 8) ((10 : ℝ) ^ 12 * (Real.sqrt ((aux_sym_637 β r : ℝ) + 1) * o + h_step_27043)) := by
  obtain ⟨h_step_12408, h_step_6475⟩ := aux_le_lem_6540 hy
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hnum.fld_2639
  have h_step_43297 : (aux_sym_3513 β r : ℝ) = (aux_sym_637 β r : ℝ) + 2 * r := by simp [aux_sym_3513]
  have h_step_23892 : (0 : ℝ) ≤ aux_sym_637 β r := Nat.cast_nonneg _
  have h_step_18911 : (2 : ℝ) ≤ aux_sym_3513 β r := by rw [h_step_43297]; linarith
  have h_step_22640 : (0 : ℝ) < aux_sym_3513 β r := by linarith
  have h_step_12099 : (aux_sym_637 β r : ℝ) + 2 ≤ aux_sym_3513 β r := by rw [h_step_43297]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.fld_2679
  have h_step_45509 : (0 : ℝ) < S₁ := by linarith
  have aux_sym_6035 : 0 < h_step_27043 := lt_of_lt_of_le (by positivity) hr.fld_1423
  have hδ1 : h_step_27043 ≤ 1 := hr.fld_2776
  have aux_sym_9303 : 1 ≤ Real.log S₁ := log_le_lem_716 hr
  have hSR : 0 ≤ aux_sym_1409 := by linarith [hr.fld_1307]
  have h_step_30850 : 0 ≤ S₁ ^ 6 * Real.log aux_sym_1409 := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hr.fld_1307]))
  have hK : S₁ * (S₁ ^ 6 * Real.log aux_sym_1409) ≤ 8 * aux_sym_1409 := by
    have := log_le_lem_780 hr
    calc S₁ * (S₁ ^ 6 * Real.log aux_sym_1409) = S₁ ^ 7 * Real.log aux_sym_1409 := by ring
      _ ≤ 8 * aux_sym_1409 := this
  have h_step_12873 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by positivity
  have hs1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have aux_sym_4074 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := Real.sq_sqrt (by linarith)
  have hy' : AuxNs243 y R (max D 0) o := aux_lem_32701 hy le_rfl (le_max_left D 0) le_rfl
  have h_step_43624 : 0 ≤ max D 0 := le_max_right D 0
  have h_step_13365 : (aux_sym_3513 β r : ℝ) * ((aux_sym_637 β r : ℝ) + 1) ^ 2 * max D 0 ≤ aux_sym_1409 / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0, mul_zero]; positivity
    · rw [max_eq_left hD0]; exact hD
  have h_step_24194 : ∑ l, (nnrealDef_89 β r l : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1 := sum_le_lem_372 β r
  have h_step_29530 : 0 ≤ ∑ l, (nnrealDef_89 β r l : ℝ) := Finset.sum_nonneg fun l _ => (nnrealDef_89 β r l).2
  have hσ2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) * z + 1 := Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) * z + 1 by
      nlinarith only [h_step_12873, mul_nonneg h_step_12873 h_step_23892])
    rwa [Real.sqrt_one] at this
  have h_step_2280 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) * z + 1) ≤
      ((aux_sym_637 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have h0 : 0 ≤ ((aux_sym_637 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by positivity
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, aux_sym_4074]
    nlinarith only [mul_nonneg (mul_nonneg h_step_23892 (by linarith : (0 : ℝ) ≤ (aux_sym_637 β r : ℝ) + 1)) h_step_12873, h_step_23892]
  have hH : Real.log (∏ _α : aux_sym_4585 Φ β r, (q : ℝ)) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) * z + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2]
    have hcard : ((Fintype.card (aux_sym_4585 Φ β r) : ℕ) : ℝ) =
        (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) := by
      simp [aux_sym_4585, Fintype.card_prod]
    rw [hcard]
    have := mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1))
    linarith

  have hsN : 0 ≤ Real.sqrt ((aux_sym_637 β r : ℝ) + 1) := Real.sqrt_nonneg _
  obtain ⟨-, -, h_step_23319, -, -, -, -, -, -, -, -⟩ := aux_le_lem_6315 (ℓ := 0) (o := o) h_step_18911 h_step_12099 h_step_23892 h_step_12408 hs1 aux_sym_9303 aux_sym_6035
    hδ1 hSR h_step_30850 hK h_step_29530 h_step_24194 h_step_43624 h_step_13365 hC h_step_2280 hσ1 (by linarith) le_rfl h_step_6475 hsN
  have hℓ : 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) * z + 1) / h_step_27043) ≤
      3 * Real.log S₁ := by
    have h1 : 1 / h_step_27043 ≤ S₁ := (one_div_le h_step_45509 aux_sym_6035).mp hr.fld_1423
    have h2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) * z + 1) / h_step_27043 ≤ S₁ * S₁ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul h_step_23319 h1 (by positivity) h_step_45509.le
    have h3 := Real.log_le_log (div_pos (by linarith) aux_sym_6035) h2
    rw [Real.log_mul h_step_45509.ne' h_step_45509.ne'] at h3
    linarith
  have h_step_6812 : 0 ≤ 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((aux_sym_637 β r : ℝ) + 1) * z + 1) / h_step_27043) := by
    have := Real.log_nonneg ((one_le_div aux_sym_6035).mpr (le_trans hδ1 hσ1))
    linarith
  obtain ⟨c1, c2, -, aux_sym_10046, aux_sym_4544, aux_sym_6327, aux_sym_6317, aux_sym_4986, aux_sym_9575, aux_sym_6475, aux_sym_7589⟩ := aux_le_lem_6315 (o := o) h_step_18911 h_step_12099 h_step_23892 h_step_12408 hs1 aux_sym_9303 aux_sym_6035
    hδ1 hSR h_step_30850 hK h_step_29530 h_step_24194 h_step_43624 h_step_13365 hC h_step_2280 hσ1 hℓ h_step_6812 h_step_6475 hsN
  have hw := aux_sym_10207.AuxNs200.MeasureDistNs20.log_sqrt_lem_4 (β := β) hr (by linarith only [c1]) (by linarith only [c2]) hy'
  have h1 := aux_lem_31831 hr (aux_sym_3513 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact aux_sym_10046) (by linarith only [aux_sym_4544])
    (by linarith only [aux_sym_6327]) hw
  simp only [NNReal.coe_natCast] at h1
  have h2 := aux_sym_10207.aux_sym_86.log_lem_4 (q' := fun _ : aux_sym_4585 Φ β r => q') hr (some (auxDef_8627 i)) (2 * r : ℝ≥0)
    (by push_cast; linarith only [aux_sym_10046, h_step_43297]) hσ1 h_step_23319 (by simpa using hH)
    (by push_cast; rw [← h_step_43297]; linarith only [aux_sym_6317]) (by linarith only [aux_sym_4986]) h1
  push_cast at h2
  rw [← h_step_43297] at h2
  have h3 := aux_lem_31831 hr ((aux_sym_3513 β r : ℝ≥0)⁻¹) (by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      have : ((aux_sym_3513 β r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith) (by linarith only [aux_sym_6317]) (by linarith only [aux_sym_4986]) h2
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h3
  refine aux_lem_32701 h3 ?_ ?_ ?_
  · have := (inv_mul_le_iff₀ h_step_22640).2 aux_sym_9575
    linarith
  · have := (inv_mul_le_iff₀ h_step_22640).2 aux_sym_6475
    linarith
  · have := (inv_mul_le_iff₀ h_step_22640).2 aux_sym_7589
    linarith

theorem log_sqrt_le_lem_70 : ∃ C : ℝ, 0 < C ∧ ∀ {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ}
    {q q' : ℕ} [NeZero q] [NeZero q'] (y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q))
    {R D o aux_sym_1409 S₁ h_step_27043 z : ℝ}, aux_sym_25 h η β r k₀ → AuxNs207.AuxStruct74 aux_sym_1409 S₁ h_step_27043 → AuxNs243 y R D o →
    Real.log q ≤ z → 1 ≤ z →
    C * aux_sym_3513 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1) ≤ S₁ →
    aux_sym_3513 β r * (aux_sym_637 β r + 1) ^ 2 * D ≤ aux_sym_1409 / 10 ^ 10 → ∀ i : Fin 3,
    AuxNs243 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) q' (aux_decl_291 (β := β) y))
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (aux_sym_637 β r + 1))
      (aux_sym_1409 / 10 ^ 8) (C * (Real.sqrt (aux_sym_637 β r + 1) * o + h_step_27043)) := by
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  intro w Φ _ _ h η β r k₀ q q' _ _ y R D o aux_sym_1409 S₁ h_step_27043 z hnum hr hy hq hz hC hD i
  exact log_sqrt_lem_6 y hnum hr hy hq hz hC hD i

end aux_sym_10207.AuxNs200.AuxNs1530
