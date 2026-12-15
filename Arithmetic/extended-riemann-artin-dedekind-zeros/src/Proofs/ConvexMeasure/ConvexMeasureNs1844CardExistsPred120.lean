module

public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExistsPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs494ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureAuxNsAuxConvexMeasure128
public import Proofs.ConvexMeasure.CutOutInWeightLogProdLe
public import Proofs.ConvexMeasure.ConvexMeasureNs958ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs146ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLePart4
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1844

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsCardExistsPred120 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q q₁ artinGaloisDef_686 : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero q₁] [NeZero artinGaloisDef_686] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 → 1 ≤ (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * artinGaloisDef_686 ≤ q₁ →
    sc.T ^ C * artinGaloisDef_686 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 →
    Real.log MatrixLinearNs900 + Real.log h + 40 * Real.log sc.T ≤ US → Real.log MatrixLinearNs900 ≤ US → 2 * Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₁ → zc ≤ Real.log artinGaloisDef_686 → h_step_hyp_43606 ≤ Real.log Q → Real.log q₁ ≤ z →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      ∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₁ ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
        ∀ (B' : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) (Z : towerBound → CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => artinGaloisDef_686),
          MatrixLinearNs1134 (fun o => (B' o, Z o)) →
            dist ((convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂
                IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
              ((convexMeasureDef_618 h artinGaloisDef_686 R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
              C * ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))

theorem convex_measure_eq_lem_4166 : IsCardExistsPred120 := by
  obtain ⟨c₁, C₁, hL⟩ := convex_measure_eq_lem_6110
  obtain ⟨c₂, C₂, hI⟩ := ConvexMeasureNs494.convex_measure_eq_lem_7188
  obtain ⟨c₃, h_le_hyp_13582⟩ := ConvexMeasureAuxNs.convex_measure_prop_of_log_lem_70
  refine ⟨max c₁ (max c₂ c₃) + 1,
    max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))),
    le_trans (by positivity) ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q q₁ artinGaloisDef_686 _ _ _ _ R₀ hN hR hM1 h_le_hyp_8790 hq₁ h_det_ne_zero_hyp_2 hτ h_step_hyp_25724 h_step_hyp_33428 h_mem_hyp_4318
    polynomial_rings_mem_of_mvpoly_poly_lem_170 h_log_le_hyp_376 h_eq_hyp_1654 h_le_hyp_7830 h_log_norm_hyp_2 hR₀ h_step_hyp_34664 J ζ hζ B' Z h_step_hyp_11636
  set K := max C₁ (max C₂ (100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5))) with hK
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with h_step_hyp_22732
  have hE := hR.env
  have h_le_hyp_264 : (10 : ℝ) ^ 5000 ≤ sc.T := hE.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_le_hyp_264
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have hR1 := ConvexMeasureNs326.mono ((le_max_left c₁ (max c₂ c₃)).trans (Nat.le_succ _)) hR
  have h_le_hyp_668 := ConvexMeasureNs326.mono (((le_max_left c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have h_step_hyp_7666 := ConvexMeasureNs326.mono (((le_max_right c₂ c₃).trans (le_max_right _ _)).trans (Nat.le_succ _)) hR
  have h_step_hyp_1444 : ∀ C' : ℝ, C' ≤ K → sc.T ^ C' * artinGaloisDef_686 ≤ Q := fun C' hC' =>
    le_trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le val_fld_5822 hC') (Nat.cast_nonneg _)) h_det_ne_zero_hyp_2
  have h_le_hyp_8848 : C₁ ≤ K := le_max_left _ _
  have h_le_hyp_12770 : C₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have prop_fld_1538 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_step_hyp_40234 : 1 ≤ Real.sqrt M := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hM1
  have h_sum_hyp_8 : ∀ k, 0 ≤ ConvexMeasureNs1482.tendstoDef sc k := fun k => ConvexMeasureNs2226.ConvexMeasureNs146.convex_measure_le_lem_1566 sc k
  have h₀ : ∀ v : Fin 3, dist ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)).Y
        (fun o => IsZmodZmodEqPred20 (B' o) (Z o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
      ((convex_measure_eq_lem_6218 (some (primeDef_168 v)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)).Y Z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
      |C₁| * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M := fun v =>
    (hL hN hR1 h_le_hyp_8790 hq₁ (h_step_hyp_1444 C₁ h_le_hyp_8848) hτ h_step_hyp_25724 h_step_hyp_33428 h_log_le_hyp_376 h_eq_hyp_1654 h_le_hyp_7830 h_log_norm_hyp_2 J ζ hζ v B' Z h_step_hyp_11636).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (h_sum_hyp_8 6)) (Real.sqrt_nonneg _))
  have h₁ := (hI hN h_le_hyp_668 h_le_hyp_8790 (h_step_hyp_1444 C₂ h_le_hyp_12770) h_eq_hyp_1654 hτ h_step_hyp_25724 h_mem_hyp_4318 polynomial_rings_mem_of_mvpoly_poly_lem_170 h_le_hyp_7830 hR₀ h_step_hyp_34664 J B' Z h_step_hyp_11636).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂) (h_sum_hyp_8 7)) prop_fld_1538)
  have h_log_le_hyp_590 : Real.log q₁ ≤ US := by
    have a1 := hR.combinatorics_graph_le_lem_2790
    have a2 := hR.log_le_fld_10
    have a3 := Real.log_nonneg val_fld_5822
    have polynomial_rings_le_lem_1128 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
    linarith only [h_log_norm_hyp_2, a1, a2, a3, polynomial_rings_le_lem_1128]
  have hIR := h_le_hyp_13582 (Q := Q) (artinGaloisDef_686 := artinGaloisDef_686) hN h_step_hyp_7666 h_mem_hyp_4318 h_log_le_hyp_590 hR₀ J ζ hζ
  have h_eq_hyp_1070 : sc.T ≤ h := by
    have a1 := hE.polynomial_rings_le_lem_1844
    exact le_trans (le_self_pow₀ val_fld_5822 (by omega)) a1
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le val_fld_2864 h_eq_hyp_1070
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by
    have := hN.prop_fld_2116
    have : 1 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; omega
    exact_mod_cast this
  have h_step_hyp_53030 : 0 < convexMeasureDef_756 h * convexMeasureDef_276 β r := by
    unfold convexMeasureDef_756
    positivity
  set t : ℝ≥0 := Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) with h_step_hyp_29808
  have ht : 0 < t := Real.toNNReal_pos.mpr h_step_hyp_53030
  have h_norm_le_hyp_128 : (t : ℝ) = convexMeasureDef_756 h * convexMeasureDef_276 β r := Real.coe_toNNReal _ h_step_hyp_53030.le
  have htT : sc.T ≤ (t : ℝ) := by
    rw [h_norm_le_hyp_128]
    unfold convexMeasureDef_756
    nlinarith only [h_le_hyp_10326, infPlaceFinPlaceDiscrDef, h_eq_hyp_1070]
  have hc := ConvexMeasureNs1482.convex_measure_prop_of_inj_lem_36 (k := 3) (by norm_num) inj_eq_lem_68 log_prod_le_lem_4 ht
    (fun i => convex_measure_eq_lem_6218 (some (primeDef_168 i)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
    (fun i => convex_measure_eq_lem_6218 (some (primeDef_168 i)) artinGaloisDef_686 (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988))
    (fun p => IsZmodZmodEqPred20 p.1 p.2) PolynomialRingsNs34.convex_measure_eq_lem_6780
    (mul_nonneg (mul_nonneg (abs_nonneg _) (h_sum_hyp_8 6)) (Real.sqrt_nonneg _))
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (h_sum_hyp_8 5)) (fun i => (hIR i).1) (fun i => (hIR i).2) h_step_hyp_11636 h₀ h₁
  have h_le_hyp_15388 := ConvexMeasureNs958.matrix_linear_le_lem_866 val_fld_5822 (show 6 ≤ 8 by norm_num)
  have h_step_hyp_58892 := ConvexMeasureNs958.matrix_linear_le_lem_866 val_fld_5822 (show 5 ≤ 6 by norm_num)
  have h_le_hyp_836 := ConvexMeasureNs958.matrix_linear_le_lem_866 val_fld_5822 (show 5 ≤ 8 by norm_num)
  have val_fld_1694 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_sqrt_hyp_66 : Real.sqrt (ConvexMeasureNs1482.tendstoDef sc 7) ≤ ConvexMeasureNs1482.tendstoDef sc 8 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_sqrt_hyp_72 : Real.sqrt (ConvexMeasureNs1482.tendstoDef sc 6 * sc.T ^ (1 / 2000 : ℝ)) ≤ ConvexMeasureNs1482.tendstoDef sc 8 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_add val_fld_2864, Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have core_arithmetic_eq_lem_1284 : 1 / (t : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 6 := (one_div_le_one_div_of_le val_fld_2864 htT).trans val_fld_1694
  have h_step_hyp_13554 : MatrixLinearNs1134 B' := (convex_measure_iff_lem_102.1 h_step_hyp_11636).1
  have hf : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 := by
    have a := one_le_pow₀ (show (1 : ℝ) ≤ 4 by norm_num) (n := convexMeasureDef_68 β r)
    have b : (1 : ℝ) ≤ convexMeasureDef_68 β r + 1 := by
      have := (Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ convexMeasureDef_68 β r)
      linarith only [this]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b) (one_le_pow₀ val_fld_5822)
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_le_hyp_11248 : (Q : ℝ) ≤ MatrixLinearNs900 := le_trans (le_mul_of_one_le_left h_ne_zero_hyp_604.le hf) h_le_hyp_8790
  have h_log_le_hyp_1122 : Real.log Q ≤ Real.log MatrixLinearNs900 := Real.log_le_log h_ne_zero_hyp_604 h_le_hyp_11248
  have h_step_hyp_24332 : (Fintype.card (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q) : ℝ) = (Q : ℝ) ^ Fintype.card (ArtinGaloisNs1314 Φ β r) := by
    rw [Fintype.card_pi]
    push_cast [ZMod.card, Finset.prod_const, Finset.card_univ]
    rfl
  have hH : H B' ≤ M * Real.log Q := by
    have := AnalyticZeroFree.log_card_sum_le_lem_20 h_step_hyp_13554.1
    rw [h_step_hyp_24332, Real.log_pow] at this
    exact this
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_40362 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ^ 2 ≤ M * sc.T ^ (1 / 1000 : ℝ) := by
    rw [convex_measure_eq_lem_5852 h_step_hyp_13554.1]
    refine hH.trans (mul_le_mul_of_nonneg_left ?_ prop_fld_1538)
    have := Real.log_nonneg (show (1 : ℝ) ≤ MatrixLinearNs900 from le_trans (by exact_mod_cast NeZero.one_le) h_le_hyp_11248)
    linarith only [h_log_le_hyp_1122, polynomial_rings_mem_of_mvpoly_poly_lem_170, this]
  have hu : Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) = sc.T ^ (1 / 2000 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have hv1 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_ne_zero_hyp_980 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') + 1 ≤ 2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ)) := by
    have a : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := by
      rw [← hu, ← Real.sqrt_mul prop_fld_1538]
      exact (le_abs_self _).trans (Real.abs_le_sqrt h_step_hyp_40362)
    have b : 1 ≤ Real.sqrt M * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le h_step_hyp_40234 hv1
    linarith only [a, b]
  have h_le_hyp_9282 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') + 1 := by
    unfold PlacedTensorLiouville.CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
    positivity
  have hA : |C₁| * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M + 4 * ConvexMeasureNs1482.tendstoDef sc 5 + 1 / (t : ℝ) ≤
      (|C₁| + 5) * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M := by
    have core_arithmetic_le_lem_2850 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M := le_mul_of_one_le_right (h_sum_hyp_8 6) h_step_hyp_40234
    linarith only [core_arithmetic_le_lem_2850, h_step_hyp_58892, core_arithmetic_eq_lem_1284]
  have mvpoly_poly_tot_deg_le_lem_206 : (|C₁| * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M + 4 * ConvexMeasureNs1482.tendstoDef sc 5 + 1 / (t : ℝ)) *
      (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') + 1) ≤
      (2 * (|C₁| + 5)) * M * (ConvexMeasureNs1482.tendstoDef sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
    have p0 : 0 ≤ (|C₁| + 5) * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M :=
      mul_nonneg (mul_nonneg (by positivity) (h_sum_hyp_8 6)) (Real.sqrt_nonneg _)
    calc _ ≤ ((|C₁| + 5) * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M) * (2 * (Real.sqrt M * sc.T ^ (1 / 2000 : ℝ))) :=
          mul_le_mul hA h_ne_zero_hyp_980 h_le_hyp_9282 p0
      _ = 2 * (|C₁| + 5) * (Real.sqrt M * Real.sqrt M) * (ConvexMeasureNs1482.tendstoDef sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt prop_fld_1538]
  have h_le_hyp_15132 : Real.sqrt ((|C₁| * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M + 4 * ConvexMeasureNs1482.tendstoDef sc 5 + 1 / (t : ℝ)) *
      (norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') + 1)) ≤ Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * ConvexMeasureNs1482.tendstoDef sc 8 := by
    calc _ ≤ Real.sqrt ((2 * (|C₁| + 5)) * M * (ConvexMeasureNs1482.tendstoDef sc 6 * sc.T ^ (1 / 2000 : ℝ))) := Real.sqrt_le_sqrt mvpoly_poly_tot_deg_le_lem_206
      _ = Real.sqrt (2 * (|C₁| + 5)) * Real.sqrt M * Real.sqrt (ConvexMeasureNs1482.tendstoDef sc 6 * sc.T ^ (1 / 2000 : ℝ)) := by
          rw [Real.sqrt_mul (x := 2 * (|C₁| + 5) * M) (by positivity),
            Real.sqrt_mul (x := 2 * (|C₁| + 5)) (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h_sqrt_hyp_72 (by positivity)
  have he1 : Real.sqrt (|C₂| * ConvexMeasureNs1482.tendstoDef sc 7 * M) ≤ Real.sqrt |C₂| * ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt M := by
    rw [Real.sqrt_mul (x := |C₂| * ConvexMeasureNs1482.tendstoDef sc 7) (mul_nonneg (abs_nonneg _) (h_sum_hyp_8 7)),
      Real.sqrt_mul (x := |C₂|) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sqrt_hyp_66 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have i0 : |C₁| * ConvexMeasureNs1482.tendstoDef sc 6 * Real.sqrt M ≤ |C₁| * ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_15388 (abs_nonneg _)) (Real.sqrt_nonneg _)
  have core_arithmetic_le_lem_5186 : ConvexMeasureNs1482.tendstoDef sc 8 ≤ ConvexMeasureNs1482.tendstoDef sc 8 * Real.sqrt M := le_mul_of_one_le_right (h_sum_hyp_8 8) h_step_hyp_40234
  have h_le_hyp_9416 : 100 * (|C₁| + Real.sqrt |C₂| + Real.sqrt (2 * (|C₁| + 5)) + 5) ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  have witt_subspace_eq_lem_1574 := mul_le_mul_of_nonneg_right h_le_hyp_9416 (mul_nonneg (h_sum_hyp_8 8) (Real.sqrt_nonneg M))
  refine hc.trans ?_
  linarith only [i0, he1, h_le_hyp_15132, h_le_hyp_836, h_le_hyp_15388, core_arithmetic_eq_lem_1284, core_arithmetic_le_lem_5186, witt_subspace_eq_lem_1574]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1844
