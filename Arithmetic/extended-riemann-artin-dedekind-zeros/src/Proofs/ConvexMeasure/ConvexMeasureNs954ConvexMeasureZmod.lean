module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.ConvexMeasureNs954CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs954LogLeExpPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs954ZmodEq576
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodLeLog
public import Proofs.CoreArithmetic.ConvexMeasureNs1226ArtinGaloisEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart36
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370OrderConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_zmod_lem_90 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {h_step_hyp_18402 : ZmodLogZmodStruct w sc q ((1 - lam) • g')} {h_step_hyp_2982 : ZmodLogZmodStruct w sc q' ((1 - lam) • g)}
    {h_step_hyp_53990 : ZmodLogZmodStruct w sc q' ((1 - lam) • g')} {h_step_hyp_46960 : ZmodLogZmodStruct w sc q ((1 - lam) • g)}
    (h_step_hyp_7588 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_18402) (h_step_hyp_26596 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_2982) (h_step_hyp_9892 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_53990) (h_step_hyp_2022 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_46960)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X' ⊞₂
        (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X'))
      (h_step_hyp_53990.Y X' ⊞₂ h_step_hyp_46960.Y Z) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
  classical
  have hT := H.polynomial_rings_exists_lem_300
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  obtain ⟨val_fld_1674, h_le_hyp_2436, val_fld_2138⟩ := ConvexMeasureNs252.convex_measure_le_lem_2384 hT
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.computable_eq_lem_10 (E' := X') h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := MatrixLinearNs1134.snd (E := Z) h_eq_hyp_4346
  have hI : Indep Z X' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_eq_hyp_4346
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_4534, h_step_hyp_20778, h_log_le_hyp_132⟩ :=
    ConvexMeasureNs252.log_le_lem_1286 h_le_hyp_13692 H.exp_eventually_lem_18 (Nat.pos_of_ne_zero (NeZero.ne q)) H.polynomialRingsDef_220
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  have h_step_hyp_31160 : w.ConvexMeasureNs1206 sc Q ((1 - lam) • g') :=
    ((H.abelian_heights_eq_lem_2442 _ (ConvexMeasureNs252.combinatorics_graph_eq_lem_3096 H.convex_measure_eq_lem_2594.2.2.1 _) (ConvexMeasureNs252.convex_measure_prop_lem_772 H.tiles.2.2.1 _)
      (ConvexMeasureNs252.convex_measure_le_lem_828 H)).1 Q h_step_hyp_20778 h_log_le_hyp_132).some
  have h_step_hyp_5642 : w.ConvexMeasureNs1206 sc Q top := ((H.abelian_heights_eq_lem_2442 top H.convex_measure_eq_lem_2594.2.2.2 H.tiles.2.2.2 (fun _ _ => le_rfl)).1 Q h_step_hyp_20778 h_log_le_hyp_132).some
  have hA := ConvexMeasureNs252.convex_measure_le_of_measurable_lem_22 hT h_step_hyp_5642 (ConvexMeasureNs252.combinatorics_graph_eq_lem_3096 H.convex_measure_eq_lem_2594.2.2.1 (1 - lam)).1
    (ConvexMeasureNs252.convex_measure_le_lem_828 H)
  have hB := ConvexMeasureNs252.convex_measure_le_of_measurable_lem_22 hT h_step_hyp_5642 (ConvexMeasureNs252.combinatorics_graph_eq_lem_3096 H.convex_measure_eq_lem_2594.2.1 (1 - lam)).1
    (ConvexMeasureNs252.convex_measure_le_lem_3968 H)
  have h_coeff_eq_hyp_48 : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V →
      MatrixLinearNs1134 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (ConvexMeasureNs252.zmod_eq_lem_1064 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  have hfst : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V → MatrixLinearNs1134 fun o => (V o).1 :=
    fun V hV => MatrixLinearNs1134.computable_eq_lem_10 (E' := fun o => (V o).2) hV
  have hsnd : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V → MatrixLinearNs1134 fun o => (V o).2 :=
    fun V hV => MatrixLinearNs1134.snd (E := fun o => (V o).1) hV
  let mvpolyPolyDef_1426 : ConvexMeasureNs1988 w (ZMod q × ZMod q') :=
    h_step_hyp_18402.toConvexMeasureNs1988.tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) h_coeff_eq_hyp_48
  let artinGaloisDef_1050 : ConvexMeasureNs1988 w (ZMod q × ZMod q') := add mvpolyPolyDef_1426 (h_step_hyp_2982.toConvexMeasureNs1988.tensorLiouvilleDef_10 Prod.snd hsnd)
  let h_step_hyp_7730 : ConvexMeasureNs1988 w (ZMod q × ZMod q') := (h_step_hyp_46960.toConvexMeasureNs1988.tensorLiouvilleDef_10 Prod.fst hfst).smul 2
  let polynomial_rings_eq_lem_4506 : ConvexMeasureNs1988 w (ZMod q × ZMod q') := mvpolyPolyDef_1426.smul 2
  have hN1 : MatrixLinearExpansionNs artinGaloisDef_1050 polynomial_rings_eq_lem_4506 (Real.sqrt (sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (ConvexMeasureNs252.zmod_le_lem_90 h_step_hyp_7588 h_step_hyp_26596 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have hN2 : MatrixLinearExpansionNs artinGaloisDef_1050 h_step_hyp_7730 (Real.sqrt (sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * ConvexMeasureNs1482.tendstoDef sc 2)) := fun V hV =>
    (le_abs_self _).trans (Real.abs_le_sqrt
      (ConvexMeasureNs252.zmod_eq_lem_1136 H h_step_hyp_7588 h_step_hyp_26596 h_step_hyp_2022 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV))
  have s1 := MatrixLinearExpansionNs.ideal_exists_lem 2 Prod.fst Prod.snd hN1 (mvpoly_poly_eq_lem_28 Z X') h_eq_hyp_4346
  have s2 := MatrixLinearExpansionNs.ideal_exists_lem 2 Prod.fst Prod.snd hN2 (mvpoly_poly_eq_lem_28 Z X') h_eq_hyp_4346
  have IsArtinGaloisLtPred82 : (ideal_exists_lem 2 Prod.fst Prod.snd artinGaloisDef_1050).Y (mvpoly_poly_eq_lem_28 Z X') =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 2 (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X' ⊞₂
        (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') := rfl
  have zmodDef_270 : (ideal_exists_lem 2 Prod.fst Prod.snd h_step_hyp_7730).Y (mvpoly_poly_eq_lem_28 Z X') = (2 : ℝ≥0) • h_step_hyp_46960.Y Z :=
    (convex_measure_eq_of_inj_lem_46 (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) h_step_hyp_7730 (mvpoly_poly_eq_lem_28 Z X')
      h_eq_hyp_4346 hI (x := (2 : ℝ≥0) • h_step_hyp_46960.Y Z) (x' := 0) (ConvexMeasureNs506.convex_measure_eq_lem_7566 (h_step_hyp_46960.fix Z IsConvexMeasureExistsPred82) 2) (convex_measure_eq_lem_4236 _)
      (by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_46960.mean Z IsConvexMeasureExistsPred82, mul_zero]) convex_measure_eq_zero_lem_180 (by rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2852]; rfl)).trans rfl
  have coreArithmeticDef_1410 : (ideal_exists_lem 2 Prod.fst Prod.snd polynomial_rings_eq_lem_4506).Y (mvpoly_poly_eq_lem_28 Z X') =
      (2 : ℝ≥0) • (ideal_exists_lem 1 Prod.fst Prod.snd mvpolyPolyDef_1426).Y (mvpoly_poly_eq_lem_28 Z X') := by
    have h := convex_measure_eq_lem_4534 (w := w) 1 2 (by norm_num) Prod.fst Prod.snd mvpolyPolyDef_1426 (mvpoly_poly_eq_lem_28 Z X') h_eq_hyp_4346
    rwa [mul_one] at h
  have eA : (ideal_exists_lem 1 Prod.fst Prod.snd mvpolyPolyDef_1426).Y (mvpoly_poly_eq_lem_28 Z X') =
      core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') := rfl
  have h3 := ConvexMeasureNs252.convex_measure_prop_of_log_zmod_lem_24 H h_step_hyp_4534 h_log_le_hyp_132 h_step_hyp_31160 h_step_hyp_7588 h_step_hyp_9892 h_eq_hyp_4346
  rw [← eA] at h3
  rw [← IsArtinGaloisLtPred82]
  have IsCombinatoricsGraphLePred60 := abs_le.mp (h_step_hyp_9892.finrank_abs_zmod_eq_lem X' hX')
  have ny := abs_le.mp (h_step_hyp_2022.finrank_abs_zmod_eq_lem Z IsConvexMeasureExistsPred82)
  have hx2 := sq_nonneg (norm_integral_eq_of_measurable_lem (h_step_hyp_53990.Y X'))
  have hy2 := sq_nonneg (norm_integral_eq_of_measurable_lem (h_step_hyp_46960.Y Z))
  have h_le_hyp_7804 : 0 ≤ 1 / sc.T := by positivity
  have h_le_hyp_11544 : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
  have core_arithmetic_exists_lem_182 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  have core_arithmetic_eq_lem_8902 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  have core_arithmetic_exists_lem_160 : 8 / sc.T = 8 * (1 / sc.T) := by ring
  have h_step_hyp_19050 : 200 / sc.T = 200 * (1 / sc.T) := by ring
  have hS0 : 0 ≤ sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T := by linarith [IsCombinatoricsGraphLePred60.2, ny.2]
  have he0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_4048 : 0 ≤ sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * ConvexMeasureNs1482.tendstoDef sc 2 := by linarith
  have d1 : dist ((ideal_exists_lem 2 Prod.fst Prod.snd artinGaloisDef_1050).Y (mvpoly_poly_eq_lem_28 Z X')) ((2 : ℝ≥0) • h_step_hyp_53990.Y X') ≤
      Real.sqrt (sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
        sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) +
        2 * (ConvexMeasureNs1482.tendstoDef sc 2 + (2 / sc.T + 100 * sc.e)) := by
    have hs : dist ((ideal_exists_lem 2 Prod.fst Prod.snd polynomial_rings_eq_lem_4506).Y (mvpoly_poly_eq_lem_28 Z X')) ((2 : ℝ≥0) • h_step_hyp_53990.Y X') ≤
        2 * (ConvexMeasureNs1482.tendstoDef sc 2 + (2 / sc.T + 100 * sc.e)) := by
      rw [coreArithmeticDef_1410, CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
      push_cast
      linarith [h3]
    linarith [dist_triangle ((ideal_exists_lem 2 Prod.fst Prod.snd artinGaloisDef_1050).Y (mvpoly_poly_eq_lem_28 Z X'))
      ((ideal_exists_lem 2 Prod.fst Prod.snd polynomial_rings_eq_lem_4506).Y (mvpoly_poly_eq_lem_28 Z X')) ((2 : ℝ≥0) • h_step_hyp_53990.Y X'), s1]
  have d2 : dist ((ideal_exists_lem 2 Prod.fst Prod.snd artinGaloisDef_1050).Y (mvpoly_poly_eq_lem_28 Z X')) ((2 : ℝ≥0) • h_step_hyp_46960.Y Z) ≤
      Real.sqrt (sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
        sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 6 / sc.T + 4 * ConvexMeasureNs1482.tendstoDef sc 2) := by
    rw [← zmodDef_270]
    exact s2
  have hxy : tensorLiouvilleDef_126 (h_step_hyp_53990.Y X') (h_step_hyp_46960.Y Z) = 0 := by
    rw [convex_measure_eq_lem_500]
    exact ConvexMeasureNs252.convex_measure_eq_zero_of_zmod_lem_24 h_step_hyp_46960 h_step_hyp_53990 IsConvexMeasureExistsPred82 hX' hI
  have d3 : 4 * (sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g)) - 8 / sc.T ≤
      dist ((2 : ℝ≥0) • h_step_hyp_53990.Y X') ((2 : ℝ≥0) • h_step_hyp_46960.Y Z) ^ 2 := by
    rw [CoreArithmeticNs3666.tensor_liouville_eq_lem_858, mul_pow, abs_le_lem_16, hxy]
    push_cast
    linarith [IsCombinatoricsGraphLePred60.1, ny.1]
  have hmid : h_step_hyp_53990.Y X' ⊞₂ h_step_hyp_46960.Y Z = CoreArithmeticNs176.mid ((2 : ℝ≥0) • h_step_hyp_53990.Y X') ((2 : ℝ≥0) • h_step_hyp_46960.Y Z) := by
    rw [convex_measure_le_lem_1232, ← convex_measure_eq_lem_5054, smul_smul]
    norm_num
  have core_arithmetic_mem_lem_832 := CoreArithmeticNs176.tendsto_le_lem_12 ((2 : ℝ≥0) • h_step_hyp_53990.Y X') ((2 : ℝ≥0) • h_step_hyp_46960.Y Z)
    ((ideal_exists_lem 2 Prod.fst Prod.snd artinGaloisDef_1050).Y (mvpoly_poly_eq_lem_28 Z X'))
  rw [← hmid] at core_arithmetic_mem_lem_832
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hss : (sc.T ^ (1 / 2000 : ℝ)) ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have hr0 : 0 ≤ Real.sqrt (sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) := Real.sqrt_nonneg _
  have h_eq_hyp_2206 := Real.sq_sqrt hS0
  have h_le_hyp_7602 := Real.sq_sqrt h_le_hyp_4048
  have norm_le_lem_480 : Real.sqrt (sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') +
      sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) + 2 / sc.T) ≤ 2 * sc.T ^ (1 / 2000 : ℝ) := by
    by_contra hc
    push_neg at hc
    have h4 := mul_self_lt_mul_self (by positivity) hc
    have h5 : (1 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := one_le_mul_of_one_le_of_one_le hs1 hs1
    have h_step_hyp_21878 : 2 / sc.T = 2 * (1 / sc.T) := by ring
    nlinarith
  have he1 : sc.e ≤ 1 / sc.T := by
    refine hT.2.2.trans ?_
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have core_arithmetic_exists_lem_828 : 0 ≤ dist ((ideal_exists_lem 2 Prod.fst Prod.snd artinGaloisDef_1050).Y (mvpoly_poly_eq_lem_28 Z X')) ((2 : ℝ≥0) • h_step_hyp_53990.Y X') := dist_nonneg
  have h_ne_zero_hyp_670 : 0 ≤ dist ((ideal_exists_lem 2 Prod.fst Prod.snd artinGaloisDef_1050).Y (mvpoly_poly_eq_lem_28 Z X')) ((2 : ℝ≥0) • h_step_hyp_46960.Y Z) := dist_nonneg
  have D1 := mul_self_le_mul_self core_arithmetic_exists_lem_828 d1
  have D2 := mul_self_le_mul_self h_ne_zero_hyp_670 d2
  have prop_fld_1244 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 + (2 / sc.T + 100 * sc.e) := by
    linarith [dist_nonneg (x := (ideal_exists_lem 1 Prod.fst Prod.snd mvpolyPolyDef_1426).Y (mvpoly_poly_eq_lem_28 Z X')) (y := h_step_hyp_53990.Y X')]
  have hδ2 : ConvexMeasureNs1482.tendstoDef sc 2 + (2 / sc.T + 100 * sc.e) ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 2 := by linarith
  have linear_recurrence_eq_lem_486 := mul_le_mul hδ2 norm_le_lem_480 hr0 (by positivity)
  have linear_recurrence_eq_lem_500 := mul_le_mul hδ2 hδ2 prop_fld_1244 (by positivity)
  have linear_recurrence_eq_lem_320 : ConvexMeasureNs1482.tendstoDef sc 2 * ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 2 * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_left (h_le_hyp_2436.trans hs1) he0
  have linear_recurrence_eq_lem_844 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ ConvexMeasureNs1482.tendstoDef sc 2 * sc.T ^ (1 / 2000 : ℝ) := le_mul_of_one_le_right he0 hs1
  have hD : dist ((ideal_exists_lem 2 Prod.fst Prod.snd artinGaloisDef_1050).Y (mvpoly_poly_eq_lem_28 Z X')) (h_step_hyp_53990.Y X' ⊞₂ h_step_hyp_46960.Y Z) ^ 2 ≤
      ConvexMeasureNs1482.tendstoDef sc 3 ^ 2 := by
    linarith
  have h_le_hyp_10858 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := Real.rpow_nonneg val_fld_2864.le _
  by_contra hc
  push_neg at hc
  have := mul_self_lt_mul_self h_le_hyp_10858 hc
  nlinarith [hD]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
