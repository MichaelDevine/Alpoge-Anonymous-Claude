module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)} {m : ℕ}

theorem card_le_of_zmod_lem_20 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (hm : m < n)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem ((N.card : ℝ≥0) • zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ (artinGaloisDef_1432 U) E₁ E₂ s) ^ 2 ≤
      tensorLiouvilleDef_126 (zmodDef_6 p N (zmodZmodDef_60 S n m (artinGaloisDef_1432 U) E₁ E₂) s) ((N.card : ℝ≥0) • zmodDef_264 S n m (N.card : ℝ≥0)⁻¹ (artinGaloisDef_1432 U) E₁ E₂ s) := by
  have h3 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < (N.card : ℝ≥0) := by push_cast; linarith
  have hε2 : (N.card : ℝ≥0)⁻¹ + (N.card : ℝ≥0)⁻¹ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [← two_mul, mul_inv_le_iff₀ (by linarith)]
    linarith
  have hε : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := le_tsub_of_add_le_left hε2
  have prop_fld_734 : (N.card : ℝ≥0)⁻¹ ≤ 1 := le_trans le_self_add hε2
  have hε0 : (0 : ℝ) < ((N.card : ℝ≥0)⁻¹ : ℝ≥0) := by
    rw [NNReal.coe_inv]; exact inv_pos.mpr core_arithmetic_exists_lem_758
  have ha : (0 : ℝ) < ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) :=
    lt_of_lt_of_le hε0 (NNReal.coe_le_coe.mpr hε)
  set k : ℝ≥0 := (N.card : ℝ≥0)
  set ε : ℝ≥0 := k⁻¹
  set c : ℝ := 2 * m + ((1 - ε : ℝ≥0) : ℝ) ^ 2 + (ε : ℝ) ^ 2
  have hc : 0 < c := by
    have h1 := sq_pos_of_pos ha
    have h2 : (0 : ℝ) ≤ 2 * m := by positivity
    have h4 := sq_nonneg (ε : ℝ)
    linarith
  have h_step_hyp_16730 : MeasurableSet U := hU.measurableSet
  have h_eq_hyp_6392 : ConvexMeasureNs1858 p (artinGaloisDef_1432 U) := convex_measure_prop_of_measurable_lem_116 hW h_step_hyp_16730 hUI
  set ξ := zmodDef_6 p N (zmodZmodDef_60 S n m (artinGaloisDef_1432 U) E₁ E₂) s with hξ
  set A : ℝ := 12 * norm_integral_eq_of_measurable_lem ξ + 8 with hA
  apply ConvexMeasureNs688.core_arithmetic_le_lem_4358 (max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)))
  intro t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284
  obtain ⟨η, Λ, hη, h_integrable_hyp_114, hsub, h_step_hyp_54460⟩ := sum_exists_lem_30 S.val_fld_5902 hU hUI (pow_pos matrix_linear_exists_lem_1318 2)
  have hI : ∀ l ∈ Λ, coreArithmeticDef_804 η l ⊆ matrix_linear_eq_lem_80 p := fun l hl => (hsub l hl).trans hUI
  have hPl : ∀ l ∈ Λ, ConvexMeasureNs1858 p (ConvexMeasureNs688.absDef_114 η l) := fun l hl => convex_measure_eq_lem_384 (hI l hl)
  have h_sum_hyp_22 : ConvexMeasureNs1858 p (∑ l ∈ Λ, ConvexMeasureNs688.absDef_114 η l) := ConvexMeasureNs1858.core_arithmetic_prop_lem_8 (t := Λ) hPl
  have h_step_hyp_21064 : primeIntegralPrimeDef_4 p (artinGaloisDef_1432 U) (∑ l ∈ Λ, ConvexMeasureNs688.absDef_114 η l) < t ^ 2 := h_step_hyp_54460
  have hP0 : ∀ l, 0 ≤ primeIntegralPrimeDef p (ConvexMeasureNs688.absDef_114 η l) (ConvexMeasureNs688.absDef_114 η l) := fun l =>
    integral_nonneg fun μ => by positivity
  have h_mem_hyp_1354 : ∀ l ∈ Λ, (k : ℝ) ^ 2 * c * primeIntegralPrimeDef p (ConvexMeasureNs688.absDef_114 η l) (ConvexMeasureNs688.absDef_114 η l) -
      A * t * primeIntegralPrimeDef p (ConvexMeasureNs688.absDef_114 η l) (ConvexMeasureNs688.absDef_114 η l) ≤
      tensorLiouvilleDef_126 ξ (k • zmodDef_264 S n m ε (ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s) := by
    intro l hl
    have coreArithmeticDef_1500 := h_integrable_hyp_114.par l hl
    have hle : ConvexMeasureNs688.absDef_114 η l ≤ artinGaloisDef_1432 U := ConvexMeasureNs688.convex_measure_le_lem_3194 (hsub l hl)
    have h_prod_le_hyp_18 : ConvexMeasureNs1858 p (artinGaloisDef_1432 U - ConvexMeasureNs688.absDef_114 η l) := ConvexMeasureNs1858.core_arithmetic_prop_lem_12 h_eq_hyp_6392 (hPl l hl).1
    have hsplit : zmodZmodDef_60 S n m (artinGaloisDef_1432 U) E₁ E₂ = fun v =>
        zmodZmodDef_60 S n m (ConvexMeasureNs688.absDef_114 η l) E₁ E₂ v ⊞₂ zmodZmodDef_60 S n m (artinGaloisDef_1432 U - ConvexMeasureNs688.absDef_114 η l) E₁ E₂ v := by
      funext v
      rw [← convex_measure_eq_of_zmod_lem_646 S (hPl l hl) h_prod_le_hyp_18 hm hE v, add_tsub_cancel_of_le hle]
    have h_eq_hyp_1274 := sum_le_of_zmod_lem_14 N (zmodZmodDef_60 S n m (ConvexMeasureNs688.absDef_114 η l) E₁ E₂)
      (zmodZmodDef_60 S n m (artinGaloisDef_1432 U - ConvexMeasureNs688.absDef_114 η l) E₁ E₂) s
    rw [← hsplit, ← hξ] at h_eq_hyp_1274
    have h_step_hyp_1454 : 0 ≤ ∑ v ∈ N, ∑ w ∈ N,
        tensorLiouvilleDef_126 (zmodZmodDef_60 S n m (ConvexMeasureNs688.absDef_114 η l) E₁ E₂ w) (zmodZmodDef_60 S n m (artinGaloisDef_1432 U - ConvexMeasureNs688.absDef_114 η l) E₁ E₂ v) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => convex_measure_le_of_zmod_lem_94 S (hPl l hl) h_prod_le_hyp_18 hm hE w v
    have h_step_hyp_47996 : dist (zmodDef_6 p N (zmodZmodDef_60 S n m (ConvexMeasureNs688.absDef_114 η l) E₁ E₂) s)
        (k • zmodDef_264 S n m ε (ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s) ≤ lo η l * (η * √(2 * absDef_16 η)) :=
      card_le_of_zmod_lem_34 S coreArithmeticDef_1500 (hI l hl) hm hk hE s
    have key := ConvexMeasureNs688.core_arithmetic_le_lem_374 (u := ξ) (by linarith) h_step_hyp_47996
    have h_sum_hyp_8 := ConvexMeasureNs688.convex_measure_le_lem_2004 coreArithmeticDef_1500 matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 hη.le
    have h_deriv_hyp_20 : 0 ≤ absDef_16 η := by
      rw [← coreArithmeticDef_1500.integral_eq_lem_82.1]
      exact integral_nonneg fun μ => by positivity
    have h_le_hyp_15048 : 0 ≤ lo η l := by
      unfold lo
      exact mul_nonneg (by linarith [coreArithmeticDef_1500.sum_le_lem_8]) (by linarith [coreArithmeticDef_1500.val_fld_1200])
    have h_le_hyp_6216 : lo η l ≤ l := by
      unfold lo
      nlinarith [coreArithmeticDef_1500.sum_le_lem_8, coreArithmeticDef_1500.val_fld_3528]
    have prop_fld_1244 : 0 ≤ lo η l * (η * √(2 * absDef_16 η)) :=
      mul_nonneg h_le_hyp_15048 (mul_nonneg coreArithmeticDef_1500.val_fld_3528.le (Real.sqrt_nonneg _))
    have h_exp_hyp_66 : lo η l ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ h_le_hyp_15048 h_le_hyp_6216 2
    have h_le_hyp_13842 : (lo η l * (η * √(2 * absDef_16 η))) ^ 2 ≤ 2 * (η * l) ^ 2 * absDef_16 η := by
      calc (lo η l * (η * √(2 * absDef_16 η))) ^ 2 = lo η l ^ 2 * (η ^ 2 * (2 * absDef_16 η)) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
        _ ≤ l ^ 2 * (η ^ 2 * (2 * absDef_16 η)) :=
            mul_le_mul_of_nonneg_right h_exp_hyp_66 (mul_nonneg (sq_nonneg _) (by linarith))
        _ = 2 * (η * l) ^ 2 * absDef_16 η := by ring
    have hδ : lo η l * (η * √(2 * absDef_16 η)) ≤ 4 * t * primeIntegralPrimeDef p (ConvexMeasureNs688.absDef_114 η l) (ConvexMeasureNs688.absDef_114 η l) :=
      ((le_abs_self _).trans (Real.abs_le_sqrt h_le_hyp_13842)).trans h_sum_hyp_8.1
    have hδ2 := h_le_hyp_13842.trans h_sum_hyp_8.2
    have h1 := mul_le_mul_of_nonneg_left hδ (convex_measure_eq_zero_lem_728 ξ)
    have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (k • zmodDef_264 S n m ε (ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s) ^ 2 =
        (k : ℝ) ^ 2 * c * primeIntegralPrimeDef p (ConvexMeasureNs688.absDef_114 η l) (ConvexMeasureNs688.absDef_114 η l) := by
      rw [convex_measure_eq_lem_6884, mul_pow, ← convex_measure_eq_zero_lem_266, convex_measure_eq_of_zmod_lem_46 S (hPl l hl) (hPl l hl) hm hε hE s]
      ring
    rw [hA]
    linarith
  have h_sum_hyp_202 : ∑ l ∈ Λ, tensorLiouvilleDef_126 ξ (k • zmodDef_264 S n m ε (ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s) ≤
      tensorLiouvilleDef_126 ξ (k • zmodDef_264 S n m ε (∑ l ∈ Λ, ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s) := by
    simp_rw [convex_measure_eq_lem_5064]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_le_of_zmod_lem_32 S Λ (γ := fun l => ConvexMeasureNs688.absDef_114 η l) hPl hm prop_fld_734 hE ξ s) (NNReal.coe_nonneg k)
  have h_step_hyp_55430 : norm_integral_eq_of_measurable_lem (k • zmodDef_264 S n m ε (∑ l ∈ Λ, ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s) ^ 2 =
      (k : ℝ) ^ 2 * c * ∑ l ∈ Λ, primeIntegralPrimeDef p (ConvexMeasureNs688.absDef_114 η l) (ConvexMeasureNs688.absDef_114 η l) := by
    rw [convex_measure_eq_lem_6884, mul_pow, ← convex_measure_eq_zero_lem_266, convex_measure_eq_of_zmod_lem_46 S h_sum_hyp_22 h_sum_hyp_22 hm hε hE s, ConvexMeasureNs688.sum_mem_lem_1150 h_integrable_hyp_114 hI]
    ring
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((k : ℝ) ^ 2 * c - A * t) * ∑ l ∈ Λ, primeIntegralPrimeDef p (ConvexMeasureNs688.absDef_114 η l) (ConvexMeasureNs688.absDef_114 η l) ≤
      tensorLiouvilleDef_126 ξ (k • zmodDef_264 S n m ε (∑ l ∈ Λ, ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s) := by
    refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum h_mem_hyp_1354).trans h_sum_hyp_202)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hS0 : 0 ≤ ∑ l ∈ Λ, primeIntegralPrimeDef p (ConvexMeasureNs688.absDef_114 η l) (ConvexMeasureNs688.absDef_114 η l) :=
    Finset.sum_nonneg fun l _ => hP0 l
  refine ⟨k • zmodDef_264 S n m ε (∑ l ∈ Λ, ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s, ?_, ?_⟩
  ·
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have has_deriv_eq_lem_62 := convex_measure_eq_of_zmod_lem_544 S h_eq_hyp_6392 h_sum_hyp_22 hm prop_fld_734 hE s
    have hsq := Real.sq_sqrt hc.le
    have hs0 := Real.sqrt_nonneg c
    have hd : dist (zmodDef_264 S n m ε (∑ l ∈ Λ, ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s)
        (zmodDef_264 S n m ε (artinGaloisDef_1432 U) E₁ E₂ s) ≤ √c * t := by
      rw [dist_comm]
      by_contra hlt
      push_neg at hlt
      have hst : 0 ≤ √c * t := mul_nonneg hs0 matrix_linear_exists_lem_1318.le
      have hmul := mul_lt_mul'' hlt hlt hst hst
      have hct : c * primeIntegralPrimeDef_4 p (artinGaloisDef_1432 U) (∑ l ∈ Λ, ConvexMeasureNs688.absDef_114 η l) < c * t ^ 2 :=
        mul_lt_mul_of_pos_left h_step_hyp_21064 hc
      nlinarith
    calc (k : ℝ) * dist (zmodDef_264 S n m ε (∑ l ∈ Λ, ConvexMeasureNs688.absDef_114 η l) E₁ E₂ s)
          (zmodDef_264 S n m ε (artinGaloisDef_1432 U) E₁ E₂ s) ≤ k * (√c * t) := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg k)
      _ = (k * √c) * t := by ring
      _ ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) * t := mul_le_mul_of_nonneg_right (le_max_left _ _) matrix_linear_exists_lem_1318.le
  ·
    rw [h_step_hyp_55430]
    refine le_trans ?_ polynomial_rings_le_of_mvpoly_poly_lem_152
    have h_cont_hyp_248 : 0 < (k : ℝ) ^ 2 * c := by positivity
    have hC : A / ((k : ℝ) ^ 2 * c) ≤ max ((k : ℝ) * √c) (A / ((k : ℝ) ^ 2 * c)) := le_max_right _ _
    rw [div_le_iff₀ h_cont_hyp_248] at hC
    have h_le_hyp_604 := mul_le_mul_of_nonneg_right hC matrix_linear_exists_lem_1318.le
    have hCS := mul_le_mul_of_nonneg_right h_le_hyp_604 hS0
    nlinarith

end AnalyticZeroFree.Cone
