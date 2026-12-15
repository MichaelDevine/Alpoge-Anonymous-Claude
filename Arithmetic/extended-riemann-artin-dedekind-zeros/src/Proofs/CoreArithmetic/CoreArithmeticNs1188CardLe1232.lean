module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3944CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3944CoreArithmetic3728
public import Proofs.CoreArithmetic.CoreArithmeticNs3944SqrtLe140
public import Proofs.CoreArithmetic.CoreArithmeticNs3944MatrixLinear886

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1188

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter

open Classical

theorem card_le_lem_1232 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (CoreArithmeticNs286 : ℕ) (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 →
    (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.ConvexMeasureNs1206 sc Q₁ ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).convex_measure_eq_lem_2594 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      Le (IsZmodZmodEqPred20 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (convexMeasureDef_876 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J a).toArtinGaloisNs814.toConvexMeasureNs1988)))
        (convexMeasureDef_876 (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286 fun v =>
      CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y))
        ((C * r * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨e1, hA⟩ := CoreArithmeticNs3944.combinatorics_graph_le_lem_3190 hH hT
  obtain ⟨e2, hB⟩ := CoreArithmeticNs3944.card_le_lem_958 hH hT
  obtain ⟨matrix_linear_eq_lem_9940, hF⟩ := CoreArithmeticNs3944.card_le_lem_1006 hH hT
  obtain ⟨matrix_linear_eq_lem_662, hG⟩ := CoreArithmeticNs3944.matrixLinearDef_886 hH hT
  refine ⟨max e1 (max e2 (max matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662)), fun ce hce => ?_⟩
  obtain ⟨C1, hA⟩ := hA ce (by omega)
  obtain ⟨ArtinGaloisNs674, hB⟩ := hB ce (by omega)
  obtain ⟨MatrixLinearNs1582, hF⟩ := hF ce (by omega)
  obtain ⟨PolynomialRingsNs1868, hG⟩ := hG ce (by omega)
  refine ⟨max C1 (max ArtinGaloisNs674 (max MatrixLinearNs1582 PolynomialRingsNs1868)), fun C hC A => ?_⟩
  obtain ⟨c1, hA⟩ := hA C (le_trans (le_max_left _ _) hC) A
  obtain ⟨c2, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC) A
  obtain ⟨matrix_linear_eq_lem_12938, hF⟩ := hF C (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  obtain ⟨combinatoricsGraphDef_634, hG⟩ := hG C (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  refine ⟨max c1 (max c2 (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 hr1 hrm hmn h_step_hyp_33998 hη val_fld_128 hq h_le_hyp_11728 hq' h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_17974 S Q₀ Q₁ _ _ h_ne_zero_hyp_604 h_step_hyp_9322 h_step_hyp_50340 h_step_hyp_51006 h_step_hyp_48594 h_step_hyp_3262 J R' h_le_hyp_4870 h_le_hyp_972
  have coreArithmeticDef_2740 := fun v core_arithmetic_eq_lem_15176 => hA c (by omega) Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 hr1 hrm hmn h_step_hyp_33998 hη val_fld_128 hq h_le_hyp_11728 hq' h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_17974 S Q₀ Q₁ h_ne_zero_hyp_604 h_step_hyp_9322 h_step_hyp_50340 h_step_hyp_51006 h_step_hyp_48594 h_step_hyp_3262 J R' h_le_hyp_4870 h_le_hyp_972 v core_arithmetic_eq_lem_15176
  have h_ideal_norm_ideal_le_hyp_10 := fun v core_arithmetic_eq_lem_15176 => hB c (by omega) Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 hr1 hrm hmn h_step_hyp_33998 hη val_fld_128 hq h_le_hyp_11728 hq' h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_17974 S Q₀ Q₁ h_ne_zero_hyp_604 h_step_hyp_9322 h_step_hyp_50340 h_step_hyp_51006 h_step_hyp_48594 h_step_hyp_3262 J R' h_le_hyp_4870 h_le_hyp_972 v core_arithmetic_eq_lem_15176
  have h_eq_hyp_8388 := fun v core_arithmetic_eq_lem_15176 => hF c (by omega) Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 hr1 hrm hmn h_step_hyp_33998 hη val_fld_128 hq h_le_hyp_11728 hq' h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_17974 S Q₀ Q₁ h_ne_zero_hyp_604 h_step_hyp_9322 h_step_hyp_50340 h_step_hyp_51006 h_step_hyp_48594 h_step_hyp_3262 J R' h_le_hyp_4870 h_le_hyp_972 v core_arithmetic_eq_lem_15176
  have h_le_hyp_10248 := hG c (by omega) Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 hr1 hrm hmn h_step_hyp_33998 hη val_fld_128 hq h_le_hyp_11728 hq' h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_17974 S Q₀ Q₁ h_ne_zero_hyp_604 h_step_hyp_9322 h_step_hyp_50340 h_step_hyp_51006 h_step_hyp_48594 h_step_hyp_3262 J R' h_le_hyp_4870 h_le_hyp_972
  have h_eq_hyp_5920 : ∀ i : Fin 3, injAbsDef_2 i = some (-1) ∨ injAbsDef_2 i = some (-2) ∨ injAbsDef_2 i = none := by
    intro i
    fin_cases i <;> simp [injAbsDef_2]
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) h_step_hyp_17974.1
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le (pow_pos h_lt_hyp_1728 c) h_step_hyp_62178.prop_fld_1688
  have hϖ : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have matrix_linear_exists_lem_288 : IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  unfold convexMeasureDef_876
  refine ArtinDedekindLSeries.PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_lem_1682 (ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) hϖ
    (fun i => coreArithmeticDef_2740 (injAbsDef_2 i) (h_eq_hyp_5920 i)) (fun i => h_ideal_norm_ideal_le_hyp_10 (injAbsDef_2 i) (h_eq_hyp_5920 i))
    (fun i => h_eq_hyp_8388 (injAbsDef_2 i) (h_eq_hyp_5920 i))) 3) ?_
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [h3, add_mul]
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1188
