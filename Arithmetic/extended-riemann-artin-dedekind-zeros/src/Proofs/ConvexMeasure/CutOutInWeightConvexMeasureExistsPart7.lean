module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightLogProdLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1072ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1024ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1844CardExistsPred120
public import Proofs.ConvexMeasure.ConvexMeasureNs2094CardZmodMem
public import Proofs.ConvexMeasure.ConvexMeasureNs124CardExistsPred50
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasure214
public import Proofs.ConvexMeasure.ConvexMeasureNs508ZmodEq38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred6 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {q₁ artinGaloisDef_686 q₂ : ℕ} [NeZero q₁] [NeZero artinGaloisDef_686] [NeZero q₂] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ artinGaloisDef_686 → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z → convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
      ∀ ζ₂ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₂ ((convexMeasureDef_86 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ₂ x)) →
        Le IsZmodZmodEqPred20 (convexMeasureDef_618 h artinGaloisDef_686 R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ₂ x).toConvexMeasureNs1988)
          ((C * ConvexMeasureNs1482.tendstoDef sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_lem_4178 : IsConvexMeasureExistsPred6 := by
  obtain ⟨coreArithmeticDef_2748, CA, hCA, hA⟩ := ConvexMeasureNs1024.convex_measure_eq_lem_3912
  obtain ⟨artinGaloisDef_92, CoreArithmeticNs2008, hCB, hB⟩ := ConvexMeasureNs1844.convex_measure_eq_lem_4166
  obtain ⟨IsSumEqPred54, polynomialRingsDef_178, hCE, hE⟩ := ConvexMeasureNs124.convex_measure_eq_lem_2888
  obtain ⟨cont_deriv_norm_eq_lem_4, hD⟩ := ConvexMeasureNs1072.convex_measure_le_lem_3670 CoreArithmeticNs2008
  refine ⟨max coreArithmeticDef_2748 (max artinGaloisDef_92 (max cont_deriv_norm_eq_lem_4 IsSumEqPred54)), CA + 2 * CoreArithmeticNs2008 + polynomialRingsDef_178, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc q₁ artinGaloisDef_686 q₂ _ _ _ R₀ hN hR hq₁ hq₂ hz₁ hz₂ h_log_norm_hyp_2 hR₀ h_le_hyp_8592 ζ hζ ζ₂ hζ₂
  have hRA := ConvexMeasureNs326.mono (le_max_left _ _) hR
  have h_le_hyp_8554 := ConvexMeasureNs326.mono (le_max_of_le_right (le_max_left _ _)) hR
  have h_step_hyp_34740 := ConvexMeasureNs326.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hR
  have hRE := ConvexMeasureNs326.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hR
  have hbij : ∀ d : CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => q₂),
      Function.Bijective fun b : CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686) => IsZmodZmodEqPred20 b d := by
    intro d
    refine ⟨fun a b hab => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod artinGaloisDef_686), funext fun α => ?_⟩⟩
    · have := congrFun hab α
      simpa [IsZmodZmodEqPred20] using this
    · simp [IsZmodZmodEqPred20]
  by_cases prop_fld_1538 : Fintype.card (ArtinGaloisNs1314 Φ β r) = 0
  · haveI : IsEmpty (ArtinGaloisNs1314 Φ β r) := Fintype.card_eq_zero_iff.mp prop_fld_1538
    refine ⟨hbij, fun A X _ => ?_⟩
    have hA : (fun o => IsZmodZmodEqPred20 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) = 0 := by rw [prop_fld_1538]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr prop_fld_1538
  obtain ⟨Q₂, Q, MatrixLinearNs900, h_lt_hyp_440, h_ne_zero_hyp_604, h_lt_hyp_432, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_4138, val_fld_5732, val_fld_3294, val_fld_5118, val_fld_146, val_fld_3750, h_eq_hyp_6484, h_step_hyp_38898, h_step_hyp_21786, matrix_eq_zero_lem_168⟩ :=
    hD hN h_step_hyp_34740 hq₁ hq₂ hz₁ hz₂ h_log_norm_hyp_2
  haveI : NeZero Q₂ := ⟨h_lt_hyp_440.ne'⟩
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  haveI : NeZero MatrixLinearNs900 := ⟨h_lt_hyp_432.ne'⟩
  obtain ⟨J⟩ := matrix_eq_zero_lem_168
  have h_step_hyp_36432 := hA hN hRA m1 log_sum_prod_exists_lem val_fld_2816 val_fld_5732 val_fld_3294 val_fld_3750 h_eq_hyp_6484 h_step_hyp_38898 val_fld_5106 hz₂ h_step_hyp_21786 hR₀ h_le_hyp_8592 J ζ₂ hζ₂
  have h_log_hyp_276 := hB hN h_le_hyp_8554 hM1 m1 hq₁ abelian_heights_eq_lem_2914 val_fld_1812 val_fld_2816 val_fld_4138 val_fld_5732 val_fld_3294 hz₁ val_fld_5118 val_fld_146 h_log_norm_hyp_2 hR₀ h_le_hyp_8592 J ζ hζ
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hn : MatrixLinearExpansionNs (convex_measure_prop_lem_130 1 Prod.fst (tensorLiouvilleDef_10 (fun p : (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) ×
        (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686) => IsZmodZmodEqPred20 p.1 p.2)
        (ConvexMeasureNs508.zmod_eq_lem_38 (q := fun _ : ArtinGaloisNs1314 Φ β r => Q) (fun _ => artinGaloisDef_686))
        (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))))
      (convex_measure_prop_lem_130 1 Prod.fst (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 (convexMeasureDef_618 h artinGaloisDef_686 R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988))))
      (CoreArithmeticNs2008 * ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
    intro X hX
    have h1 := h_log_hyp_276 (fun o => (X o).1) (fun o => (X o).2) hX
    show dist ((convexMeasureDef_618 h Q R₀ _).Y (fun o => IsZmodZmodEqPred20 (X o).1 (X o).2) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (X o).1))
      ((convexMeasureDef_618 h artinGaloisDef_686 R₀ _).Y (fun o => (X o).2) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (X o).1)) ≤ _
    simpa only [one_smul] using h1
  have h_log_le_hyp_576 : 0 ≤ Real.log (MatrixLinearNs900 : ℝ) := Real.log_nonneg (by exact_mod_cast h_lt_hyp_432)
  have h_step_hyp_30506 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) = Fintype.card (ArtinGaloisNs1314 Φ β r) * Real.log MatrixLinearNs900 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hMod := convex_measure_prop_of_log_prod_lem (q' := Q) hN.h_pos hN.prop_fld_2116 R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988) le_rfl
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) := by rw [h_step_hyp_30506]; positivity
  have hS1 : Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_step_hyp_30506]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) prop_fld_1538
  have h_step_hyp_18126 := hE hN hRE hM1 hS0 hS1
  have hTm : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le]; norm_cast
  have ht : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * artinGaloisDef_686 := by
    rw [hTm, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hq₂
  have hτ := ConvexMeasureNs2094.card_ne_lem_32 (σ := ArtinGaloisNs1314 Φ β r) (Q := Q) (artinGaloisDef_686 := artinGaloisDef_686) (q₂ := q₂) ht
  have h_le_hyp_8702 : 0 ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) := by positivity
  have hτ1 : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    have hc := hR.card_le
    have h2 : sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add val_fld_2864]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.artin_galois_le_lem_1846]) (by norm_num)
    calc (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 1 := h2
  have hdesc := computable_abs_le_lem (act := IsZmodZmodEqPred20) (act' := IsZmodZmodEqPred20) hbij
    (ConvexMeasureNs508.zmod_eq_lem_38 (q := fun _ : ArtinGaloisNs1314 Φ β r => Q) (fun _ => artinGaloisDef_686)) 1 hn hMod h_le_hyp_8702 hτ1 (by convert hτ using 2 <;> simp) h_step_hyp_36432
  refine ⟨hdesc.1, fun A X h_log_hyp_334 => (hdesc.2 A X h_log_hyp_334).trans ?_⟩
  have hη : 0 ≤ η := hN.val_fld_6058.le
  have hx : 0 ≤ (2 * CoreArithmeticNs2008 + polynomialRingsDef_178) * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hη) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith [h_step_hyp_18126, hx]

end ArtinDedekindLSeries.CutOutInWeight
