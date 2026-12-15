module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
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

namespace ConvexMeasureNs252

theorem combinatorics_graph_eq_lem_3096 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AnalyticZeroFree.ConvexMeasureNs1910 n a) (t : ℝ≥0) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem convex_measure_prop_lem_772 {matrixLinearDef_1292 : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} (ha : matrixLinearDef_1292.CoreArithmeticNs2604 a) (t : ℝ≥0) :
    matrixLinearDef_1292.CoreArithmeticNs2604 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem log_exp_le_lem_168 {T : ℝ} (hT : 100 ≤ T) : 1 ≤ Real.log T := by
  have he : Real.exp 1 ≤ T := le_trans (by linarith [Real.exp_one_lt_d9]) hT
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he

theorem log_le_lem_1286 {T : ℝ} (hT : 100 ≤ T)
    (exp_eventually_lem_18 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_step_hyp_43328 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) := by
  have val_fld_2864 : 0 < T := by linarith
  have hL := log_exp_le_lem_168 hT
  set lo : ℝ := T ^ (1 / 2000 : ℝ) with hlo
  have h_le_hyp_15048 : 0 ≤ lo := Real.rpow_nonneg val_fld_2864.le _
  have val_fld_2826 : 1 ≤ Real.exp lo := Real.one_le_exp h_le_hyp_15048
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  have hA1 : 1 ≤ Real.exp lo * T ^ 10 := one_le_mul_of_one_le_of_one_le val_fld_2826 h_ne_zero_hyp_2010
  have hc1 : Real.exp lo * T ^ 10 ≤ (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Nat.le_ceil _
  have norm_le_lem_26 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) < Real.exp lo * T ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_ne_zero_hyp_604 : (0 : ℝ) < (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp lo * T ^ 10⌉₊, by exact_mod_cast h_ne_zero_hyp_604, ?_, ?_, ?_⟩
  · have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq
    have h_step_hyp_14030 : (q : ℝ) ≤ Real.exp lo := by
      calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log polynomial_rings_eq_lem_1442).symm
        _ ≤ Real.exp lo := Real.exp_le_exp.mpr h_step_hyp_43328
    exact (mul_le_mul_of_nonneg_right h_step_hyp_14030 (by positivity)).trans hc1
  · calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
      _ ≤ Real.log (Real.exp lo * T ^ 10) :=
          Real.log_le_log (Real.exp_pos lo) (le_mul_of_one_le_right (Real.exp_pos lo).le h_ne_zero_hyp_2010)
      _ ≤ Real.log (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) := Real.log_le_log (by linarith) hc1
  · have h_step_hyp_2120 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h_step_hyp_25644 : (⌈Real.exp lo * T ^ 10⌉₊ : ℝ) ≤ Real.exp lo * T ^ 10 * Real.exp 1 := by nlinarith
    have h_log_le_hyp_1004 : Real.log (Real.exp lo * T   ^ 10 * Real.exp 1) = lo + 10 * Real.log T + 1 := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp,
        Real.log_mul (Real.exp_pos lo).ne'     (by positivity), Real.log_exp, Real.log_pow]
      push_cast
      ring
    have := Real.log_le_log h_ne_zero_hyp_604 h_step_hyp_25644
    linarith

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_le_of_measurable_lem_22 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Q : ℕ} [NeZero Q] {top a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc Q top) (ha : ∀ m, Measurable (a m)) (hle : ∀ m μ, a m μ ≤ top m μ) :
    sumIntegralDef sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  have h1 : ∀ m μ, a m μ ≤ 1 := fun m μ => (hle m μ).trans (J.le_one m μ)
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h => by
    have htop : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hle m μ).trans h0.le) zero_le)
    exact ⟨(J.supp m μ htop).1, lt_of_lt_of_le (J.supp m μ htop).2 sc.combinatorics_graph_le_lem_1604⟩
  exact (log_le_of_measurable_lem_4 ha h1 h_le_hyp_11368 hs).trans hT.2.1

theorem convex_measure_eq_of_zmod_lem_368 {r : ℕ} (Z : towerBound → ZMod r) :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => -1 - Z o) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z := by
  have hk : Setoid.ker (fun o => -1 - Z o) = Setoid.ker Z :=
    Setoid.ext fun a b => by
      show -1 - Z a = -1 - Z b ↔ Z a = Z b
      constructor
      · intro h
        have h' := congrArg (fun t => -1 - t) h
        simpa using h'
      · intro h
        rw [h]
  unfold IsMvpolyPolyIdealEqZeroPred12
  rw [hk]

theorem convex_measure_le_lem_2384 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    200 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 2 ∧ ConvexMeasureNs1482.tendstoDef sc 2 ≤ 1 ∧
      20 * ConvexMeasureNs1482.tendstoDef sc 2 * sc.T ^ (1 / 2000 : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 3 ^ 2 := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 5000 ≤ Real.log sc.T := by
    have h_step_hyp_48100 : (1 : ℝ) ≤ Real.log 10 := by
      have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 10 by linarith [Real.exp_one_lt_d9])
      rwa [Real.log_exp] at this
    calc (5000 : ℝ) ≤ 5000 * Real.log 10 := by nlinarith
      _ = Real.log ((10 : ℝ) ^ 5000) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log sc.T := Real.log_le_log (by positivity) hT.1
  have e2 : ConvexMeasureNs1482.tendstoDef sc 2 = Real.exp (Real.log sc.T * (-(1 / 9))) := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [Real.rpow_def_of_pos val_fld_2864]
    norm_num
  have matrix_linear_eq_lem_9940 : ConvexMeasureNs1482.tendstoDef sc 3 = Real.exp (Real.log sc.T * (-(1 / 27))) := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [Real.rpow_def_of_pos val_fld_2864]
    norm_num
  have sum_eq_lem_1098 : sc.T ^ (1 / 2000 : ℝ) = Real.exp (Real.log sc.T * (1 / 2000)) := Real.rpow_def_of_pos val_fld_2864 _
  have eT : 200 / sc.T = 200 * Real.exp (-Real.log sc.T) := by
    rw [Real.exp_neg, Real.exp_log val_fld_2864]
    ring
  rw [e2, matrix_linear_eq_lem_9940, sum_eq_lem_1098, eT]
  refine ⟨?_, ?_, ?_⟩
  · have h : (200 : ℝ) ≤ Real.exp (Real.log sc.T * (8 / 9)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (8 / 9))
      nlinarith
    calc 200 * Real.exp (-Real.log sc.T) ≤ Real.exp (Real.log sc.T * (8 / 9)) * Real.exp (-Real.log sc.T) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = Real.exp (Real.log sc.T * (-(1 / 9))) := by
          rw [← Real.exp_add]
          congr 1
          ring
  · exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have h : (20 : ℝ) ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) := by
      have := Real.add_one_le_exp (Real.log sc.T * (1 / 27 - 1 / 2000))
      nlinarith
    calc 20 * Real.exp (Real.log sc.T * (-(1 / 9))) * Real.exp (Real.log sc.T * (1 / 2000))
        ≤ Real.exp (Real.log sc.T * (1 / 27 - 1 / 2000)) * Real.exp (Real.log sc.T * (-(1 / 9))) *
            Real.exp (Real.log sc.T * (1 / 2000)) := by gcongr
      _ = Real.exp (Real.log sc.T * (-(1 / 27))) ^ 2 := by
          rw [← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
          congr 1
          ring

end ConvexMeasureNs252

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace ConvexMeasureNs252

theorem convex_measure_le_lem_828 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
  simp only [Pi.smul_apply, smul_eq_mul]
  exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)

theorem convex_measure_le_lem_3968 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam) :
    ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
  refine le_trans ?_ (convex_measure_le_lem_828 H j μ)
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (H.core_arithmetic_le_lem_1050 j μ) (by positivity)

theorem zmod_eq_lem_1064 {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    MatrixLinearNs1134 (fun o => Z o - ((X' o).val : ZMod q)) ∧ MatrixLinearNs1134 X' ∧
      Indep (fun o => Z o - ((X' o).val : ZMod q)) X' := by
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hU : MatrixLinearNs1134 fun o => (Z o - ((X' o).val : ZMod q), X' o) :=
    convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 e) (fun o => (Z o, X' o)) h_eq_hyp_4346
  exact ⟨MatrixLinearNs1134.computable_eq_lem_10 (E' := X') hU, MatrixLinearNs1134.snd (E := fun o => Z o - ((X' o).val : ZMod q)) hU, MatrixLinearNs1134.mvpoly_poly_val_le_lem hU⟩

theorem convex_measure_eq_zero_of_zmod_lem_24 {r r' : ℕ} [NeZero r] [NeZero r'] {a b : ℕ → ℝ → ℝ≥0}
    (ζ : ZmodLogZmodStruct w sc r a) (ζ' : ZmodLogZmodStruct w sc r' b) {U : towerBound → ZMod r} {V : towerBound → ZMod r'}
    (hU : MatrixLinearNs1134 U) (hV : MatrixLinearNs1134 V) (hI : Indep U V) : tensorLiouvilleDef_126 (ζ.Y U) (ζ'.Y V) = 0 :=
  ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226.artin_galois_eq_zero_lem_1006 hI (convex_measure_eq_lem_3976 (ζ.mean U hU)) (ζ.fix U hU) (ζ'.fix V hV)

theorem zmod_le_lem_90 {h_step_hyp_18402 : ZmodLogZmodStruct w sc q ((1 - lam) • g')} {h_step_hyp_2982 : ZmodLogZmodStruct w sc q' ((1 - lam) • g)}
    (h_step_hyp_7588 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_18402) (h_step_hyp_26596 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_2982)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X')
        ((2 : ℝ≥0) • h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 ≤
      sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') + sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) +
        2 / sc.T := by
  obtain ⟨hY, hX', hI⟩ := zmod_eq_lem_1064 h_eq_hyp_4346
  have h0 := convex_measure_eq_zero_of_zmod_lem_24 h_step_hyp_18402 h_step_hyp_2982 hY hX' hI
  have deriv_norm_integral_le_lem := (abs_le.mp (h_step_hyp_7588.finrank_abs_zmod_eq_lem _ hY)).2
  have combinatorics_graph_mem_lem_360 := (abs_le.mp (h_step_hyp_26596.finrank_abs_zmod_eq_lem _ hX')).2
  have key : dist (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X')
      ((2 : ℝ≥0) • h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 =
      norm_integral_eq_of_measurable_lem (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + norm_integral_eq_of_measurable_lem (h_step_hyp_2982.Y X') ^ 2 := by
    rw [abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ (h_step_hyp_18402.Y _), CoreArithmeticNs2318.convex_measure_eq_lem_2582, h0]
    push_cast
    ring
  have core_arithmetic_exists_lem_182 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem zmod_eq_lem_1136 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {h_step_hyp_18402 : ZmodLogZmodStruct w sc q ((1 - lam) • g')} {h_step_hyp_2982 : ZmodLogZmodStruct w sc q' ((1 - lam) • g)}
    {h_step_hyp_46960 : ZmodLogZmodStruct w sc q ((1 - lam) • g)} (h_step_hyp_7588 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_18402) (h_step_hyp_26596 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_2982) (h_step_hyp_2022 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_46960)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X') ((2 : ℝ≥0) • h_step_hyp_46960.Y Z) ^ 2 ≤
      sumIntegralDef sc.n ((1 - lam) • g') ((1 - lam) • g') + sumIntegralDef sc.n ((1 - lam) • g) ((1 - lam) • g) +
        6 / sc.T + 4 * ConvexMeasureNs1482.tendstoDef sc 2 := by
  obtain ⟨hY, hX', hI⟩ := zmod_eq_lem_1064 h_eq_hyp_4346
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.computable_eq_lem_10 (E' := X') h_eq_hyp_4346
  have h0 := convex_measure_eq_zero_of_zmod_lem_24 h_step_hyp_18402 h_step_hyp_2982 hY hX' hI
  have deriv_norm_integral_le_lem := (abs_le.mp (h_step_hyp_7588.finrank_abs_zmod_eq_lem _ hY)).2
  have combinatorics_graph_mem_lem_360 := (abs_le.mp (h_step_hyp_26596.finrank_abs_zmod_eq_lem _ hX')).2
  have ny := (abs_le.mp (h_step_hyp_2022.finrank_abs_zmod_eq_lem _ IsConvexMeasureExistsPred82)).2
  have hK := convex_measure_prop_of_zmod_lem_236 H h_step_hyp_7588 h_step_hyp_26596 (combinatorics_graph_eq_lem_3096 H.convex_measure_eq_lem_2594.2.1 _) (convex_measure_prop_lem_772 H.tiles.2.1 _)
    (convex_measure_le_lem_3968 H) h_step_hyp_2022 h_eq_hyp_4346
  have key : dist (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X') ((2 : ℝ≥0) • h_step_hyp_46960.Y Z) ^ 2 =
      norm_integral_eq_of_measurable_lem (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q))) ^ 2 + norm_integral_eq_of_measurable_lem (h_step_hyp_2982.Y X') ^ 2 + 4 * norm_integral_eq_of_measurable_lem (h_step_hyp_46960.Y Z) ^ 2 -
        4 * tensorLiouvilleDef_126 (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X') (h_step_hyp_46960.Y Z) := by
    rw [abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, h0]
    push_cast
    ring
  have core_arithmetic_eq_lem_8902 : 6 / sc.T = 6 * (1 / sc.T) := by ring
  rw [key]
  linarith

theorem convex_measure_prop_of_log_zmod_lem_24 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam) {Q : ℕ} [NeZero Q]
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (J : w.ConvexMeasureNs1206 sc Q ((1 - lam) • g'))
    {h_step_hyp_18402 : ZmodLogZmodStruct w sc q ((1 - lam) • g')} {h_step_hyp_53990 : ZmodLogZmodStruct w sc q' ((1 - lam) • g')}
    (h_step_hyp_7588 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_18402) (h_step_hyp_9892 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_53990)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')) (h_step_hyp_53990.Y X') ≤
      ConvexMeasureNs1482.tendstoDef sc 2 + (2 / sc.T + 100 * sc.e) := by
  classical
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have hq4 : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity)).trans H.qq
  set P : towerBound → ZMod q × ZMod q' := fun o => (Z o, X' o) with hP
  have hloc : Loc P := h_eq_hyp_4346.1
  obtain ⟨hY, hX', -⟩ := zmod_eq_lem_1064 h_eq_hyp_4346
  have hI : Indep Z X' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_eq_hyp_4346
  have h_coeff_eq_hyp_48 : ∀ V : towerBound → ZMod q × ZMod q', MatrixLinearNs1134 V →
      MatrixLinearNs1134 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => (zmod_eq_lem_1064 (Z := fun o => (V o).1) (X' := fun o => (V o).2) hV).1
  let y : ConvexMeasureNs1988 w (ZMod q × ZMod q') := h_step_hyp_18402.toConvexMeasureNs1988.tensorLiouvilleDef_10 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) h_coeff_eq_hyp_48
  let y' : ConvexMeasureNs1988 w (ZMod q × ZMod q') := PolynomialRingsNs52.tensorLiouvilleDef_10 Prod.snd PolynomialRingsNs52.matrix_linear_eq_lem_9380 h_step_hyp_53990.toConvexMeasureNs1988
  have hu : ConvexMeasureNs956 ((convex_measure_prop_lem_130 1 Prod.snd (convex_measure_prop_lem_130 1 Prod.fst y)).Y P) :=
    ConvexMeasureConeNs2.convex_measure_eq_lem_7594 ((convex_measure_prop_lem_130 1 Prod.snd (convex_measure_prop_lem_130 1 Prod.fst y)).fix P h_eq_hyp_4346) hloc
  have hu' : ConvexMeasureNs956 ((convex_measure_prop_lem_130 1 Prod.snd (convex_measure_prop_lem_130 1 Prod.fst y')).Y P) :=
    ConvexMeasureConeNs2.convex_measure_eq_lem_7594 ((convex_measure_prop_lem_130 1 Prod.snd (convex_measure_prop_lem_130 1 Prod.fst y')).fix P h_eq_hyp_4346) hloc
  have hsplit := convex_measure_eq_of_inj_lem_46 (w := w) (1 : ℝ≥0) (φ := Prod.fst) (ψ := Prod.snd)
    (fun a b h => by simpa using h) y' P h_eq_hyp_4346 hI (x := 0) (x' := h_step_hyp_53990.Y X')
    (convex_measure_eq_lem_4236 _) (h_step_hyp_53990.fix X' hX') convex_measure_eq_zero_lem_180 (h_step_hyp_53990.mean X' hX') (by rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_2438]; rfl)
  have hR : core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (h_step_hyp_53990.Y X' ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') = h_step_hyp_53990.Y X' := hsplit
  rw [← hR]
  have hneg := convex_measure_le_of_log_zmod_lem_14 H.polynomial_rings_exists_lem_300 hQ h_step_hyp_55370 J h_step_hyp_7588 hY
  let e0 : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (-1 - v.1, v.2)
      invFun := fun v => (-1 - v.1, v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have h_diff_hyp : MatrixLinearNs1134 fun o => (-1 - Z o, X' o) := convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 e0) P h_eq_hyp_4346
  have hc := ConvexMeasureNs1482.zmod_le_of_log_lem_4 hq4 hQ h_step_hyp_55370 H.polynomial_rings_exists_lem_300 J h_step_hyp_7588 h_step_hyp_9892 h_diff_hyp
  rw [convex_measure_eq_of_zmod_lem_368] at hc
  have h_eq_hyp_9734 : (fun o => (-1 - Z o) + ((X' o).val : ZMod q)) =
      fun o => -1 - (Z o - ((X' o).val : ZMod q)) := by
    funext o
    ring
  rw [h_eq_hyp_9734] at hc
  calc _ ≤ dist (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂
          (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')
        (h_step_hyp_53990.Y X' ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') :=
        convex_measure_le_lem_2350 hu hu' 1
    _ ≤ dist (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
        (h_step_hyp_53990.Y X' ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := ConvexMeasureNs1908.convex_measure_le_lem_2110 _ _ _
    _ ≤ dist (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
          (h_step_hyp_18402.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) +
        dist (h_step_hyp_18402.Y (fun o => -1 - (Z o - ((X' o).val : ZMod q))) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z)
          (h_step_hyp_53990.Y X' ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := dist_triangle _ _ _
    _ ≤ (2 / sc.T + 100 * sc.e) + ConvexMeasureNs1482.tendstoDef sc 2 := by
        refine add_le_add ?_ ?_
        · rw [dist_comm]
          exact (ConvexMeasureNs1908.convex_measure_le_lem_2110 _ _ _).trans hneg
        · simpa only [one_smul] using hc
    _ = ConvexMeasureNs1482.tendstoDef sc 2 + (2 / sc.T + 100 * sc.e) := by ring

end ConvexMeasureNs252

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
