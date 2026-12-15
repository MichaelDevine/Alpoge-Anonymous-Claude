module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1382ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

private theorem combinatorics_graph_prop_lem_970 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] [Nonempty Γ] {y : ConvexMeasureNs1988 w Γ}
    {R D o : ℝ} (h : WittSubspaceNs42 y R D o) : 0 ≤ R ∧ 0 ≤ o := by
  obtain ⟨E, J, -, hE, -⟩ := PlacedTensorLiouville.MatrixLinearNs370.disjoint_exists_lem_62 Γ ∅
  obtain ⟨x, hx, hd⟩ := h E hE
  exact ⟨PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hx, le_trans dist_nonneg hd⟩

private theorem log_le_lem_1446 {S S₁ δ : ℝ} (hr : PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ δ) : S₁ ^ 7 * Real.log S ≤ 8 * S := by
  have hS : 0 < S := by linarith [hr.prop_fld_1016]
  have hS₁ : 0 ≤ S₁ := by linarith [hr.prop_fld_2148]
  have h_eq_hyp_7530 : Real.exp (Real.log S / 8) ^ 8 = S := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (8 : ℝ) * (Real.log S / 8) = Real.log S by ring, Real.exp_log hS]
  have matrix_linear_exists_lem_1318 : 0 ≤ Real.exp (Real.log S / 8) := (Real.exp_pos _).le
  have diff_on_diff_exists_lem_8 : Real.log S ≤ 8 * Real.exp (Real.log S / 8) := by
    have := Real.add_one_le_exp (Real.log S / 8)
    linarith
  have h_exp_le_hyp_108 : S₁ ≤ Real.exp (Real.log S / 8) := by
    have h_dvd_hyp_98 : S₁ ^ 8 ≤ Real.exp (Real.log S / 8) ^ 8 := by rw [h_eq_hyp_7530]; exact hr.prop_fld_560
    exact (pow_le_pow_iff_left₀ hS₁ matrix_linear_exists_lem_1318 (by norm_num)).1 h_dvd_hyp_98
  have h_log_le_hyp_998 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.prop_fld_1016])
  calc S₁ ^ 7 * Real.log S ≤ Real.exp (Real.log S / 8) ^ 7 * (8 * Real.exp (Real.log S / 8)) :=
        mul_le_mul (pow_le_pow_left₀ hS₁ h_exp_le_hyp_108 7) diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
    _ = 8 * Real.exp (Real.log S / 8) ^ 8 := by ring
    _ = 8 * S := by rw [h_eq_hyp_7530]

private theorem log_exp_le_lem_168 {S S₁ δ : ℝ} (hr : PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ δ) : 1 ≤ Real.log S₁ := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.prop_fld_2148
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem sum_le_lem_1260 (β : ℝ) (r : ℕ) : ∑ l, (convexMeasureDef_380 β r l : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ) ≤ 1 := by
    intro l
    unfold convexMeasureDef_380
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    rcases (Nat.cast_nonneg (convexMeasureDef_276 β r) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]
      have : convexMeasureDef_68 β r - (l : ℕ) + r ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
      exact_mod_cast this
  calc ∑ l, (convexMeasureDef_380 β r l : ℝ) ≤ ∑ _l : Fin (convexMeasureDef_68 β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = (convexMeasureDef_68 β r : ℝ) + 1 := by simp


private theorem convex_measure_prop_lem_1034 {ρ r' R s L δ S₁ mvpolyPolyDef_184 W MatrixLinearNs2734 PolynomialRingsNs1632 σ ℓ o convexMeasureDef_132 : ℝ} (h_le_hyp_5268 : 2 ≤ ρ) (h_le_hyp_3314 : r' + 2 ≤ ρ)
    (h_ne_zero_hyp_844 : 0 ≤ r') (h_step_hyp_14068 : 0 ≤ R) (hs1 : 1 ≤ s) (val_fld_5668 : 1 ≤ L) (prop_fld_1244 : 0 < δ) (hδ1 : δ ≤ 1) (hSR : 0 ≤ mvpolyPolyDef_184)
    (h_prod_ne_zero_hyp_6 : 0 ≤ W) (hK : S₁ * W ≤ 8 * mvpolyPolyDef_184) (h_le_hyp_8218 : 0 ≤ MatrixLinearNs2734) (h_eq_hyp_4264 : MatrixLinearNs2734 ≤ r' + 1) (h_le_hyp_12130 : 0 ≤ PolynomialRingsNs1632)
    (h_step_hyp_15138 : ρ * (r' + 1) ^ 2 * PolynomialRingsNs1632 ≤ mvpolyPolyDef_184 / 10 ^ 10) (hC : 10 ^ 12 * ρ * (R + 1 + s * L) * (r' + 1) ≤ S₁)
    (hσ : σ ≤ (r' + 1) * s) (hσ1 : 1 ≤ σ) (hℓ : ℓ ≤ 3 * L) (h_step_hyp_7750 : 0 ≤ ℓ) (ho : 0 ≤ o) (hsN : 0 ≤ convexMeasureDef_132) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * PolynomialRingsNs1632 + (r' + 1) * W ≤ mvpolyPolyDef_184 ∧ σ ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧ MatrixLinearNs2734 * PolynomialRingsNs1632 + (r' + 1) * W ≤ mvpolyPolyDef_184 / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤ S₁ ∧
    ρ * (MatrixLinearNs2734 * PolynomialRingsNs1632 + (r' + 1) * W) + W + (r' + 2) * W ≤ mvpolyPolyDef_184 / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      ρ * (10 ^ 12 * (R + 1 + s * L) * (r' + 1) - δ) ∧
    ρ * (MatrixLinearNs2734 * PolynomialRingsNs1632 + (r' + 1) * W) + W + (r' + 2) * W ≤ ρ * (mvpolyPolyDef_184 / 10 ^ 8 - W) ∧
    ρ * (convexMeasureDef_132 * o + δ) + δ + (2 * ρ + r' + 3) * δ ≤ ρ * (10 ^ 12 * (convexMeasureDef_132 * o + δ) - δ) := by
  have hN1 : 1 ≤ r' + 1 := by linarith
  have hsL : 1 ≤ s * L := by nlinarith only [hs1, val_fld_5668]
  have hA1 : 1 ≤ R + 1 + s * L := by linarith
  have h_le_hyp_12874 : 2 ≤ ρ * (r' + 1) := by nlinarith only [h_le_hyp_5268, hN1]
  have hB : 1 ≤ (r' + 1) * (R + 1 + s * L) := by nlinarith only [hN1, hA1]
  have h_le_hyp_15198 : 10 ^ 12 * (ρ * ((r' + 1) * (R + 1 + s * L))) ≤ S₁ := by linarith only [hC]
  have h_eq_hyp_7468 : 2 ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by nlinarith only [h_le_hyp_5268, hB]
  have hP : 10 ^ 12 * (ρ * (r' + 1)) ≤ S₁ := by
    nlinarith only [h_le_hyp_15198, mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ ρ * (r' + 1))]
  have h_step_hyp_48220 : ρ * (r' + 1) * W ≤ 8 * mvpolyPolyDef_184 / 10 ^ 12 := by
    nlinarith only [mul_le_mul_of_nonneg_right hP h_prod_ne_zero_hyp_6, hK]
  have h_eq_hyp_4796 : (r' + 1) * W ≤ 8 * mvpolyPolyDef_184 / 10 ^ 12 := by
    nlinarith only [h_step_hyp_48220, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ r' + 1)) h_prod_ne_zero_hyp_6]
  have h_step_hyp_26670 : W ≤ 8 * mvpolyPolyDef_184 / 10 ^ 12 := by nlinarith only [h_eq_hyp_4796, mul_nonneg h_ne_zero_hyp_844 h_prod_ne_zero_hyp_6]
  have h_step_hyp_45060 : ρ * (MatrixLinearNs2734 * PolynomialRingsNs1632) ≤ mvpolyPolyDef_184 / 10 ^ 10 := by
    have h1 : 0 ≤ (r' + 1) ^ 2 - MatrixLinearNs2734 := by nlinarith only [h_eq_hyp_4264, hN1]
    nlinarith only [h_step_hyp_15138, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h1) h_le_hyp_12130]
  have h_le_hyp_14678 : MatrixLinearNs2734 * PolynomialRingsNs1632 ≤ mvpolyPolyDef_184 / 10 ^ 10 := by
    nlinarith only [h_step_hyp_45060, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) h_le_hyp_8218) h_le_hyp_12130]
  have h_le_hyp_12594 : (r' + 1) * PolynomialRingsNs1632 ≤ mvpolyPolyDef_184 / 10 ^ 10 := by
    have h1 : 0 ≤ ρ * (r' + 1) ^ 2 - (r' + 1) := by nlinarith only [h_le_hyp_12874, hN1]
    nlinarith only [h_step_hyp_15138, mul_nonneg h1 h_le_hyp_12130]
  have h_le_hyp_11796 : (r' + 1) * (R + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
    nlinarith only [h_eq_hyp_7468, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s * L)]
  have h_le_hyp_9604 : σ * ℓ ≤ (r' + 1) * s * (3 * L) :=
    mul_le_mul hσ hℓ h_step_hyp_7750 (by nlinarith only [hN1, hs1])
  have h_le_hyp_14806 : 0 ≤ σ * ℓ := mul_nonneg (by linarith) h_step_hyp_7750
  have h_le_hyp_14910 : (ρ + 1) * (σ * ℓ) ≤ 2 * ρ * ((r' + 1) * s * (3 * L)) := by
    nlinarith only [h_le_hyp_9604, h_le_hyp_14806, h_le_hyp_5268, mul_le_mul_of_nonneg_left h_le_hyp_9604 (by linarith : (0 : ℝ) ≤ 2 * ρ)]
  have h_step_hyp_15676 : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * (R + 1)) := by
    have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have h_step_hyp_47216 : δ + r' + 2 ≤ 2 * (ρ * (r' + 1)) := by nlinarith only [hδ1, h_le_hyp_3314, h_le_hyp_5268, hN1]
  have h_eq_hyp_6070 : ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      122 * (ρ * ((r' + 1) * (R + 1 + s * L))) := by
    have e1 : 20 * (ρ + 1) * σ * ℓ = 20 * ((ρ + 1) * (σ * ℓ)) := by ring
    have e2 : ρ * ((r' + 1) * (R + 1 + s * L)) = ρ * ((r' + 1) * (R + 1)) + ρ * ((r' + 1) * s * L) := by ring
    have matrix_linear_eq_lem_9940 : 2 * ρ * ((r' + 1) * s * (3 * L)) = 6 * (ρ * ((r' + 1) * s * L)) := by ring
    have h4 : ρ * (r' + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ r' + 1))
        (by linarith : (0 : ℝ) ≤ ρ)
      linarith only [this]
    have h5 : 0 ≤ ρ * ((r' + 1) * (R + 1)) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1)
      exact mul_nonneg (by linarith) this
    have core_arithmetic_eq_lem_23628 : 0 ≤ ρ * ((r' + 1) * s * L) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L)
      exact mul_nonneg (by linarith) this
    linarith only [e1, e2, matrix_linear_eq_lem_9940, h_le_hyp_14910, h_step_hyp_15676, h_step_hyp_47216, h4, h5, core_arithmetic_eq_lem_23628]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h_le_hyp_11796, h_le_hyp_15198, h_eq_hyp_7468]
  · linarith only [h_le_hyp_12594, h_eq_hyp_4796, hSR]
  · have : (r' + 1) * s ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have h1 : (r' + 1) * s ≤ (r' + 1) * (R + 1 + s * L) := by
        nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L - 1)]
      nlinarith only [h1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L))]
    linarith only [this, hσ, h_le_hyp_15198, h_eq_hyp_7468]
  · nlinarith only [hP, h_le_hyp_5268, hN1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h_ne_zero_hyp_844]
  · have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    linarith only [this, h_le_hyp_11796, h_le_hyp_15198, h_eq_hyp_7468]
  · linarith only [h_le_hyp_14678, h_eq_hyp_4796, hSR]
  · linarith only [h_eq_hyp_6070, h_le_hyp_15198, h_eq_hyp_7468]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [h_le_hyp_3314, h_le_hyp_5268, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) h_prod_ne_zero_hyp_6]
    have e : ρ * (MatrixLinearNs2734 * PolynomialRingsNs1632 + (r' + 1) * W) = ρ * (MatrixLinearNs2734 * PolynomialRingsNs1632) + ρ * (r' + 1) * W := by ring
    nlinarith only [h1, e, h_step_hyp_45060, h_step_hyp_48220, hSR]
  · have h1 : 0 ≤ ρ * ((10 ^ 12 - 122) * ((r' + 1) * (R + 1 + s * L)) - δ) := by
      apply mul_nonneg (by linarith)
      nlinarith only [hB, hδ1]
    nlinarith only [h_eq_hyp_6070, h1]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [h_le_hyp_3314, h_le_hyp_5268, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) h_prod_ne_zero_hyp_6]
    have e : ρ * (MatrixLinearNs2734 * PolynomialRingsNs1632 + (r' + 1) * W) = ρ * (MatrixLinearNs2734 * PolynomialRingsNs1632) + ρ * (r' + 1) * W := by ring
    have h2 : 0 ≤ (ρ - 1) * (mvpolyPolyDef_184 / 10 ^ 8 - W) := mul_nonneg (by linarith) (by linarith only [h_step_hyp_26670, hSR])
    nlinarith only [h1, e, h_step_hyp_45060, h_step_hyp_48220, hSR, h2, h_step_hyp_26670]
  · have h1 : 0 ≤ ρ * (convexMeasureDef_132 * o) := mul_nonneg (by linarith) (mul_nonneg hsN ho)
    have h2 : 0 ≤ ρ * δ := mul_nonneg (by linarith) prop_fld_1244.le
    have h3 : 0 ≤ (2 * ρ - r' - 4) * δ := mul_nonneg (by linarith) prop_fld_1244.le
    nlinarith only [h1, h2, h3]

private theorem convex_measure_prop_of_log_sqrt_lem_12 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)) {R D o mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ}
    (hnum : CombinatoricsGraphNs h η β r k₀) (hr : PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626) (hy : WittSubspaceNs42 y R D o)
    (hq : Real.log q ≤ z) (hz : 1 ≤ z)
    (hC : (10 : ℝ) ^ 12 * (convexMeasureDef_276 β r : ℝ) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((convexMeasureDef_68 β r : ℝ) + 1) ≤ S₁)
    (hD : (convexMeasureDef_276 β r : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10) (i : Fin 3) :
    WittSubspaceNs42 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) y))
      ((10 : ℝ) ^ 12 * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) *
        ((convexMeasureDef_68 β r : ℝ) + 1))
      (mvpolyPolyDef_184 / 10 ^ 8) ((10 : ℝ) ^ 12 * (Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) * o + h_step_hyp_30626)) := by
  obtain ⟨h_step_hyp_14068, h_le_hyp_1724⟩ := combinatorics_graph_prop_lem_970 hy
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hnum.prop_fld_2116
  have h_step_hyp_48934 : (convexMeasureDef_276 β r : ℝ) = (convexMeasureDef_68 β r : ℝ) + 2 * r := by simp [convexMeasureDef_276]
  have h_ne_zero_hyp_844 : (0 : ℝ) ≤ convexMeasureDef_68 β r := Nat.cast_nonneg _
  have h_le_hyp_5268 : (2 : ℝ) ≤ convexMeasureDef_276 β r := by rw [h_step_hyp_48934]; linarith
  have h_lt_hyp_894 : (0 : ℝ) < convexMeasureDef_276 β r := by linarith
  have h_le_hyp_3314 : (convexMeasureDef_68 β r : ℝ) + 2 ≤ convexMeasureDef_276 β r := by rw [h_step_hyp_48934]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.prop_fld_2148
  have h_le_hyp_12680 : (0 : ℝ) < S₁ := by linarith
  have prop_fld_1244 : 0 < h_step_hyp_30626 := lt_of_lt_of_le (by positivity) hr.prop_fld_1112
  have hδ1 : h_step_hyp_30626 ≤ 1 := hr.prop_fld_2226
  have val_fld_5668 : 1 ≤ Real.log S₁ := log_exp_le_lem_168 hr
  have hSR : 0 ≤ mvpolyPolyDef_184 := by linarith [hr.prop_fld_1016]
  have h_prod_ne_zero_hyp_6 : 0 ≤ S₁ ^ 6 * Real.log mvpolyPolyDef_184 := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hr.prop_fld_1016]))
  have hK : S₁ * (S₁ ^ 6 * Real.log mvpolyPolyDef_184) ≤ 8 * mvpolyPolyDef_184 := by
    have := log_le_lem_1446 hr
    calc S₁ * (S₁ ^ 6 * Real.log mvpolyPolyDef_184) = S₁ ^ 7 * Real.log mvpolyPolyDef_184 := by ring
      _ ≤ 8 * mvpolyPolyDef_184 := this
  have h_ne_zero_hyp_434 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by positivity
  have hs1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have det_eq_lem_132 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := Real.sq_sqrt (by linarith)
  have hy' : WittSubspaceNs42 y R (max D 0) o := witt_subspace_prop_lem_1006 hy le_rfl (le_max_left D 0) le_rfl
  have h_le_hyp_12130 : 0 ≤ max D 0 := le_max_right D 0
  have h_step_hyp_15138 : (convexMeasureDef_276 β r : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) ^ 2 * max D 0 ≤ mvpolyPolyDef_184 / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0, mul_zero]; positivity
    · rw [max_eq_left hD0]; exact hD
  have h_eq_hyp_4264 : ∑ l, (convexMeasureDef_380 β r l : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := sum_le_lem_1260 β r
  have h_le_hyp_8218 : 0 ≤ ∑ l, (convexMeasureDef_380 β r l : ℝ) := Finset.sum_nonneg fun l _ => (convexMeasureDef_380 β r l).2
  have hσ2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) * z + 1 := Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) * z + 1 by
      nlinarith only [h_ne_zero_hyp_434, mul_nonneg h_ne_zero_hyp_434 h_ne_zero_hyp_844])
    rwa [Real.sqrt_one] at this
  have h_step_hyp_2640 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) * z + 1) ≤
      ((convexMeasureDef_68 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have h0 : 0 ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by positivity
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, det_eq_lem_132]
    nlinarith only [mul_nonneg (mul_nonneg h_ne_zero_hyp_844 (by linarith : (0 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1)) h_ne_zero_hyp_434, h_ne_zero_hyp_844]
  have hH : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) * z + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2]
    have hcard : ((Fintype.card (ArtinGaloisNs1314 Φ β r) : ℕ) : ℝ) =
        (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) := by
      simp [ArtinGaloisNs1314, Fintype.card_prod]
    rw [hcard]
    have := mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1))
    linarith

  have hsN : 0 ≤ Real.sqrt ((convexMeasureDef_68 β r : ℝ) + 1) := Real.sqrt_nonneg _
  obtain ⟨-, -, h_log_height_hyp_40, -, -, -, -, -, -, -, -⟩ := convex_measure_prop_lem_1034 (ℓ := 0) (o := o) h_le_hyp_5268 h_le_hyp_3314 h_ne_zero_hyp_844 h_step_hyp_14068 hs1 val_fld_5668 prop_fld_1244
    hδ1 hSR h_prod_ne_zero_hyp_6 hK h_le_hyp_8218 h_eq_hyp_4264 h_le_hyp_12130 h_step_hyp_15138 hC h_step_hyp_2640 hσ1 (by linarith) le_rfl h_le_hyp_1724 hsN
  have hℓ : 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) * z + 1) / h_step_hyp_30626) ≤
      3 * Real.log S₁ := by
    have h1 : 1 / h_step_hyp_30626 ≤ S₁ := (one_div_le h_le_hyp_12680 prop_fld_1244).mp hr.prop_fld_1112
    have h2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) * z + 1) / h_step_hyp_30626 ≤ S₁ * S₁ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul h_log_height_hyp_40 h1 (by positivity) h_le_hyp_12680.le
    have h3 := Real.log_le_log (div_pos (by linarith) prop_fld_1244) h2
    rw [Real.log_mul h_le_hyp_12680.ne' h_le_hyp_12680.ne'] at h3
    linarith
  have h_step_hyp_7750 : 0 ≤ 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((convexMeasureDef_68 β r : ℝ) + 1) * z + 1) / h_step_hyp_30626) := by
    have := Real.log_nonneg ((one_le_div prop_fld_1244).mpr (le_trans hδ1 hσ1))
    linarith
  obtain ⟨c1, c2, -, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058, matrix_linear_eq_lem_12148, matrix_linear_le_lem_1420, core_arithmetic_eq_lem_17624⟩ := convex_measure_prop_lem_1034 (o := o) h_le_hyp_5268 h_le_hyp_3314 h_ne_zero_hyp_844 h_step_hyp_14068 hs1 val_fld_5668 prop_fld_1244
    hδ1 hSR h_prod_ne_zero_hyp_6 hK h_le_hyp_8218 h_eq_hyp_4264 h_le_hyp_12130 h_step_hyp_15138 hC h_step_hyp_2640 hσ1 hℓ h_step_hyp_7750 h_le_hyp_1724 hsN
  have hw := ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1382.convex_measure_prop_of_log_lem_60 (β := β) hr (by linarith only [c1]) (by linarith only [c2]) hy'
  have h1 := convex_measure_prop_of_zmod_lem_308 hr (convexMeasureDef_276 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact combinatoricsGraphDef_634) (by linarith only [combinatoricsGraphDef_290])
    (by linarith only [polynomial_rings_prop_lem_1164]) hw
  simp only [NNReal.coe_natCast] at h1
  have h2 := ArtinDedekindLSeries.CoreArithmeticNs32.log_card_le_lem_26 (q' := fun _ : ArtinGaloisNs1314 Φ β r => q') hr (some (primeDef_168 i)) (2 * r : ℝ≥0)
    (by push_cast; linarith only [combinatoricsGraphDef_634, h_step_hyp_48934]) hσ1 h_log_height_hyp_40 (by simpa using hH)
    (by push_cast; rw [← h_step_hyp_48934]; linarith only [matrix_linear_prop_lem_1382]) (by linarith only [matrix_linear_prop_lem_1058]) h1
  push_cast at h2
  rw [← h_step_hyp_48934] at h2
  have h3 := convex_measure_prop_of_zmod_lem_308 hr ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      have : ((convexMeasureDef_276 β r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith) (by linarith only [matrix_linear_prop_lem_1382]) (by linarith only [matrix_linear_prop_lem_1058]) h2
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h3
  refine witt_subspace_prop_lem_1006 h3 ?_ ?_ ?_
  · have := (inv_mul_le_iff₀ h_lt_hyp_894).2 matrix_linear_eq_lem_12148
    linarith
  · have := (inv_mul_le_iff₀ h_lt_hyp_894).2 matrix_linear_le_lem_1420
    linarith
  · have := (inv_mul_le_iff₀ h_lt_hyp_894).2 core_arithmetic_eq_lem_17624
    linarith

theorem log_sqrt_card_le_lem_12 : ∃ C : ℝ, 0 < C ∧ ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ}
    {q q' : ℕ} [NeZero q] [NeZero q'] (y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q))
    {R D o mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ}, CombinatoricsGraphNs h η β r k₀ → PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626 → WittSubspaceNs42 y R D o →
    Real.log q ≤ z → 1 ≤ z →
    C * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁ →
    convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10 → ∀ i : Fin 3,
    WittSubspaceNs42 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) y))
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1))
      (mvpolyPolyDef_184 / 10 ^ 8) (C * (Real.sqrt (convexMeasureDef_68 β r + 1) * o + h_step_hyp_30626)) := by
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  intro w Φ _ _ h η β r k₀ q q' _ _ y R D o mvpolyPolyDef_184 S₁ h_step_hyp_30626 z hnum hr hy hq hz hC hD i
  exact convex_measure_prop_of_log_sqrt_lem_12 y hnum hr hy hq hz hC hD i

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs440
