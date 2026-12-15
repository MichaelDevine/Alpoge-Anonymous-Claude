module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs714ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs714AuxConvexMeasureExists
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred162 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q Q₂ : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → h * sc.T ^ 2 * Q₂ ≤ Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 →
    Real.log MatrixLinearNs900 ≤ US → 2 * Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_step_hyp_43606 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      (∀ J₂ : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q₂ ((convexMeasureDef_86 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
        Le IsZmodZmodEqPred20 (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J₂ x).toArtinGaloisNs814.toConvexMeasureNs1988)
          ((C * ConvexMeasureNs1482.tendstoDef sc 6 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))) ∧
      Le IsZmodZmodEqPred20 (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
        (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) (C * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) ∧
      Le (fun a d => IsZmodZmodEqPred20 a (-d)) (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
        (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) (C * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))

theorem convex_measure_eq_lem_440 : IsConvexMeasureExistsPred162 := by
  obtain ⟨c₁, C₁, h₁⟩ := ConvexMeasureNs714.convex_measure_eq_lem_3678
  obtain ⟨c₂, C₂, h₂⟩ := ConvexMeasureNs714.card_eq_zero_lem_50
  refine ⟨max c₁ c₂, max (max C₁ C₂) 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q Q₂ _ _ _ R₀ hN hR h_le_hyp_8790 hQ h_lt_hyp_32 h_lt_hyp_1814 hL2 deriv_card_coeff_prop_lem h_step_hyp_49532 h_step_hyp_3594 hY hR₁ hR₂ J
  have ho := h₁ hN (ConvexMeasureNs326.mono (le_max_left _ _) hR) h_le_hyp_8790 hQ h_lt_hyp_32 h_lt_hyp_1814 hL2 deriv_card_coeff_prop_lem h_step_hyp_49532 h_step_hyp_3594 hY hR₁ hR₂ J
  have hp := h₂ hN (ConvexMeasureNs326.mono (le_max_right _ _) hR) h_le_hyp_8790 hQ h_lt_hyp_32 h_lt_hyp_1814 hL2 deriv_card_coeff_prop_lem h_step_hyp_49532 h_step_hyp_3594 hR₁ hR₂ J
  have he : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _
  have h_le_hyp_344 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [sc.artin_galois_le_lem_1846]) (by norm_num)
  have hη : 0 ≤ η := hN.val_fld_6058.le
  have hM := Real.sqrt_nonneg (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ)
  have h_le_hyp_2382 := Real.sqrt_nonneg ((r : ℝ) * Θ)
  have val_fld_5594 : (0 : ℝ) ≤ max (max C₁ C₂) 0 := le_max_right _ _
  have val_fld_5610 : C₁ ≤ max (max C₁ C₂) 0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have val_fld_1540 : C₂ ≤ max (max C₁ C₂) 0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_mvpoly_poly_ne_zero_hyp_6 : C₂ * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) ≤
      max (max C₁ C₂) 0 * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul val_fld_1540 h_le_hyp_344 he val_fld_5594) hM
  refine ⟨fun J₂ => polynomial_rings_prop_lem_1776 (ho J₂) ?_, polynomial_rings_prop_lem_1776 hp.1 h_mvpoly_poly_ne_zero_hyp_6, polynomial_rings_prop_lem_1776 hp.2 h_mvpoly_poly_ne_zero_hyp_6⟩
  exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right val_fld_5610 (he.trans h_le_hyp_344))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right val_fld_5610 hη) h_le_hyp_2382)) hM

end ArtinDedekindLSeries.CutOutInWeight
