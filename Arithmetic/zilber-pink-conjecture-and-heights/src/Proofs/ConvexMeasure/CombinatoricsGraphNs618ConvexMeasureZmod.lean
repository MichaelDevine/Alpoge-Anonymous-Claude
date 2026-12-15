module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart26

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.GeneralPosition
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem convex_measure_prop_of_zmod_lem_22 (PolynomialRingsNs2078 : WittSubspaceNs1120 D) (hw : IsConvexMeasureIffPred8) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : MeasurableStruct6 t lam e S k i₀ n om) {I₀ : Finset CombinatoricsGraphNs16} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8))
    {V : Fin 2 → towerBound → ℤ} (hV : ∀ i, DependsOn (V i) (I₀ : Set CombinatoricsGraphNs16)) {τ₀ : ℝ} (artin_galois_ne_lem_14 : CombinatoricsGraphNs150 τ₀ ![h_step_hyp_41600, h_zmod_hyp_8] V)
    {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J] {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ}
    {Lv : Λ → towerBound → ℤ} {η δ ζ ρ : ℝ} (hL : ConvexMeasureNs16 W n h_step_hyp_41600 h_zmod_hyp_8 I₀ N' η ζ ρ S ν a a' sl Lv) (hcard : N'.card = k)
    (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S) (hnp : n * Real.log p ≤ S) (h_le_hyp_9538 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + 1 ≤ S)
    (ht : 1 ≤ t) (hζ : ζ ≤ 1) (prop_fld_972 : 0 ≤ ζ) (prop_fld_1940 : 3 ≤ k) (core_arithmetic_eq_lem_17526 : k * t ≤ p) (hτ : τ₀ ≤ 1 / 8)
    (val_fld_4128 : 8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * τ₀) + 4 * τ₀ * (n * Real.log p)) ≤ δ ^ 2 / 4)
    (hη : 0 ≤ η) (prop_fld_1328 : δ ^ 2 / 4 + 2 * η + CoreArithmeticNs2884.sqrt_le_lem_166 S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1) (prop_fld_1244 : 0 < δ) :
    ∀ᶠ I in atTop, ∀ [Fintype (Lift.convexMeasureDef_714 (IsPrimeLePred116 I₀) I)],
      Nonempty (ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ (Lift.convexMeasureDef_714 (IsPrimeLePred116 I₀) I) N' ν a a' sl Lv
        (CoreArithmeticNs2884.sqrt_le_lem_166 S k) (1 / k) δ S η (δ ^ 2 / 4) ζ ρ) := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_lt_hyp_82 : (0 : ℝ) ≤ S + n + 2 := by positivity
  have h_eq_hyp_6262 := log_sqrt_prop_of_zmod_lem PolynomialRingsNs2078 hV artin_galois_ne_lem_14 hτ h_lt_hyp_82
  have hHN : IsZmodZmodLePred8 PolynomialRingsNs2078 n I₀ ![h_step_hyp_41600, h_zmod_hyp_8] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (h_eq_hyp_6262 a c ha hc ha' hc' v).mono val_fld_4128
  have h_card_le_hyp_48 : (AnalyticZeroFree.Field.Quantitative.GeneralPosition.IsZmodPrimeLePred N').card = k := by
    classical
    unfold AnalyticZeroFree.Field.Quantitative.GeneralPosition.IsZmodPrimeLePred
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact hcard
  have h_le_hyp_6670 : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := card_nonempty_of_log_lem (PolynomialRingsNs2078 := PolynomialRingsNs2078) hw h hU (N' := AnalyticZeroFree.Field.Quantitative.GeneralPosition.IsZmodPrimeLePred N') (by omega) h_le_hyp_6670 hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((AnalyticZeroFree.Field.Quantitative.GeneralPosition.IsZmodPrimeLePred N').card : ℝ)⁻¹ + 1 / k) = CoreArithmeticNs2884.sqrt_le_lem_166 S k := by
    rw [h_card_le_hyp_48]
    simp [CoreArithmeticNs2884.sqrt_le_lem_166, one_div]
  rw [eT] at T
  have prop_fld_1140 : 1 / (k : ℝ) ≤ CoreArithmeticNs2884.sqrt_le_lem_166 S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 core_arithmetic_exists_lem_758.le
    simp only [CoreArithmeticNs2884.sqrt_le_lem_166, one_div]
    nlinarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.IsAbsMemPred4 (Lift.convexMeasureDef_714 (IsPrimeLePred116 I₀) I)
        (absDef_484 (IsPrimeLePred116 I₀) (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • convexMeasureDef_424 W I₀))
        (absDef_484 (IsPrimeLePred116 I₀) (absDef_484 (IsPrimeLePred116 I₀) (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n)
          (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • convexMeasureDef_424 W I₀)) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.convex_measure_eventually_lem_156 (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 _) _ (by positivity)
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      deriv_norm_eventually_lem := hU
      T := T
      prop_fld_1140 := prop_fld_1140
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      val_fld_2406 := h_le_hyp_9538
      ht := ht
      hH := hHN
      lifts := hL
      hcard := hcard
      hζ := hζ
      prop_fld_1940 := prop_fld_1940
      core_arithmetic_eq_lem_17526 := core_arithmetic_eq_lem_17526
      hG := fun g hg => hg.1
      hpr := hI
      hη := hη
      val_fld_4128 := by positivity
      prop_fld_1328 := prop_fld_1328
      hδ1 := hδ1
      prop_fld_1244 := prop_fld_1244.le
      val_fld_4130 := h_le_hyp_6670.le
      prop_fld_972 := prop_fld_972 }

end AnalyticZeroFree.Field.Quantitative.GeneralPosition
