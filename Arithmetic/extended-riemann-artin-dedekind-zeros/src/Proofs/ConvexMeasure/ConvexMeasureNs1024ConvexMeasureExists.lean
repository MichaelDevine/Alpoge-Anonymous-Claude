module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExistsPart9
public import Proofs.ConvexMeasure.ConvexMeasureNs180ConvexMeasure74
public import Proofs.ConvexMeasure.CutOutInWeightLogProdLe
public import Proofs.ConvexMeasure.ConvexMeasureNs124CardExistsPred50
public import Proofs.CoreArithmetic.CoreArithmeticNs3244CoreArithmeticLePart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1024

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred146 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q Q₂ q₂ : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero Q₂] [NeZero q₂] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → h * sc.T ^ 2 * Q₂ ≤ Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 →
    Real.log MatrixLinearNs900 ≤ US → 2 * Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_step_hyp_43606 ≤ Real.log Q₂ →
    Real.log Q₂ ≤ US → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ → zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ ζ₂ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₂ ((convexMeasureDef_86 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₂ x)) →
        Le IsZmodZmodEqPred20 (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ₂ x).toConvexMeasureNs1988)
          ((C * ConvexMeasureNs1482.tendstoDef sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_lem_3912 : IsConvexMeasureExistsPred146 := by
  obtain ⟨cH, PolynomialRingsMapsNs, hH⟩ := convex_measure_eq_lem_440
  obtain ⟨convexMeasureDef_830, IsMatrixLinearEqPred1664, h_coeff_sum_eq_hyp⟩ := convex_measure_eq_lem_4180
  obtain ⟨cS, IsTendstoNeZeroPred2, hCS, h_step_hyp_18126⟩ := ConvexMeasureNs124.convex_measure_eq_lem_2888
  refine ⟨max cH (max convexMeasureDef_830 cS), 2 * |PolynomialRingsMapsNs| + |IsMatrixLinearEqPred1664| * IsTendstoNeZeroPred2 + |IsMatrixLinearEqPred1664|, by positivity, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q Q₂ q₂ _ _ _ _ R₀ hN hR h_le_hyp_8790 hQ hA1 hA2 val_fld_2980 hB1 val_fld_2436 val_fld_5392 hY
    polynomial_rings_eq_lem_774 norm_le_lem_540 hR₀ h_le_hyp_8592 J ζ₂ hζ₂
  have h_step_hyp_3308 := ConvexMeasureNs326.mono (le_max_left _ _) hR
  have hRT := ConvexMeasureNs326.mono (le_max_of_le_right (le_max_left _ _)) hR
  have hRS := ConvexMeasureNs326.mono (le_max_of_le_right (le_max_right _ _)) hR
  obtain ⟨h1, -, h3⟩ := hH hN h_step_hyp_3308 h_le_hyp_8790 hQ hA1 hA2 val_fld_2980 hB1 val_fld_2436 val_fld_5392 hY hR₀ h_le_hyp_8592 J
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hMod := convex_measure_prop_of_log_prod_lem (q' := Q) hN.h_pos hN.prop_fld_2116 R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988) le_rfl
  have ha : 0 ≤ 2 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) := by
    have hh := hN.h_pos
    unfold convexMeasureDef_756
    positivity
  have h_lt_hyp_1882 := h_coeff_sum_eq_hyp (σ := ArtinGaloisNs1314 Φ β r) (g := convexMeasureDef_86 (β := β) h η k₀) hRT.env hRT.abelian_heights_eq_lem_2442
    (fun x => CoreArithmeticNs3244.core_arithmetic_prop_lem_3640 hN.h_pos hN.val_fld_6058 hN.val_fld_5168 hN.prop_fld_1198 hN.prop_fld_2116 hN.prop_fld_1722 x)
    polynomial_rings_eq_lem_774 norm_le_lem_540 val_fld_2436 val_fld_5392 hRT.prop_fld_1702 ha (by norm_num) h1 h3 hMod ζ₂ hζ₂
  by_cases prop_fld_1538 : Fintype.card (ArtinGaloisNs1314 Φ β r) = 0
  · haveI : IsEmpty (ArtinGaloisNs1314 Φ β r) := Fintype.card_eq_zero_iff.mp prop_fld_1538
    refine ⟨h_lt_hyp_1882.1, fun A X _ => ?_⟩
    have hA : (fun o => IsZmodZmodEqPred20 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) = 0 := by rw [prop_fld_1538]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr prop_fld_1538
  have h_log_le_hyp_576 : 0 ≤ Real.log (MatrixLinearNs900 : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne MatrixLinearNs900))
  have h_step_hyp_30506 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) = Fintype.card (ArtinGaloisNs1314 Φ β r) * Real.log MatrixLinearNs900 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have h_le_hyp_8008 : (0 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) := by rw [h_step_hyp_30506]; positivity
  have hS1 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_hyp_30506]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_8008
  have val_fld_5846 := h_step_hyp_18126 hN hRS hM1 hS0 hS1
  have h_sum_hyp_8 : ∀ {k k' : ℕ}, k ≤ k' → ConvexMeasureNs1482.tendstoDef sc k ≤ ConvexMeasureNs1482.tendstoDef sc k' := fun hk => by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822
      (neg_le_neg (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))
  have h_eq_hyp_2324 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_le_hyp_4202 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_le_hyp_7412 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ ConvexMeasureNs1482.tendstoDef sc 8 := h_sum_hyp_8 (by norm_num)
  have h_le_hyp_13286 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 8 := h_sum_hyp_8 (by norm_num)
  have hs : 0 ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := Real.sqrt_nonneg _
  have hp : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.val_fld_6058.le (Real.sqrt_nonneg _)
  have hκ : 0 ≤ AnalyticZeroFree.artinGaloisDef_72 (Fintype.card (ArtinGaloisNs1314 Φ β r) * sc.T ^ (-10 : ℝ)) (Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ))) :=
    Real.sqrt_nonneg _
  have a1 : PolynomialRingsMapsNs * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤
      |PolynomialRingsMapsNs| * ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self PolynomialRingsMapsNs) h_le_hyp_7412 h_le_hyp_4202 (abs_nonneg _)) hs
  have a2 : PolynomialRingsMapsNs * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤
      |PolynomialRingsMapsNs| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hp) hs
  have a3 : IsMatrixLinearEqPred1664 * (2 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) + 2 * AnalyticZeroFree.artinGaloisDef_72 (Fintype.card (ArtinGaloisNs1314 Φ β r) * sc.T ^ (-10 : ℝ))
        (Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)))) ≤
      |IsMatrixLinearEqPred1664| * (IsTendstoNeZeroPred2 * ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left val_fld_5846 (abs_nonneg _))
  have polynomial_rings_le_lem_1128 : IsMatrixLinearEqPred1664 * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤
      |IsMatrixLinearEqPred1664| * ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self IsMatrixLinearEqPred1664) h_le_hyp_13286 h_eq_hyp_2324 (abs_nonneg _)) hs
  have h_step_hyp_31332 : |PolynomialRingsMapsNs| ≤ 2 * |PolynomialRingsMapsNs| + |IsMatrixLinearEqPred1664| * IsTendstoNeZeroPred2 + |IsMatrixLinearEqPred1664| := by
    have := abs_nonneg IsMatrixLinearEqPred1664
    have := mul_nonneg (abs_nonneg IsMatrixLinearEqPred1664) hCS
    linarith [abs_nonneg PolynomialRingsMapsNs]
  have polynomial_rings_le_lem_1056 : |PolynomialRingsMapsNs| * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤
      (2 * |PolynomialRingsMapsNs| + |IsMatrixLinearEqPred1664| * IsTendstoNeZeroPred2 + |IsMatrixLinearEqPred1664|) * (η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_31332 hp) hs
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h_lt_hyp_1882 ?_
  linarith [a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1024
