module
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.ConvexMeasureNs1482AbsLeLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1002ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954.ConvexMeasureNs962

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_eq_lem_6204 {Γ Δ : Type} {X : towerBound → Γ} {V : towerBound → Δ} (h_step_hyp_5732 : Indep X V) {x x' y y' : w.A.M.F}
    (hx : ConvexMeasureConeNs2 X x) (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) (hx' : ConvexMeasureConeNs2 X x') (h_ne_zero_hyp_2016 : x'.integrable_integral_eq_of_tendsto_lem = 0) (hy : ConvexMeasureConeNs2 V y) (hy' : ConvexMeasureConeNs2 V y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have hF : CombinatoricsGraphNs454 (fun _ : Unit => X) := by
    refine ⟨fun _ => h_step_hyp_5732.1, fun c => ?_⟩
    simp only [Finset.univ_unique, Finset.prod_singleton]
    congr 1
    funext ω
    exact propext ⟨fun h => h _, fun h u => by cases u; exact h⟩
  have hI : Indep (fun ω (_ : Unit) => X ω) V :=
    h_step_hyp_5732.mono (fun ω ω' e => by simp [e]) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 V)
  obtain ⟨-, hd, -, -⟩ := sum_eq_lem_2354 (W := w.A.toConvexMeasureNs210) hF hI (fun _ => core_arithmetic_mem_lem_642 w.A X)
    (fun _ z hz => ⟨convex_measure_eq_lem_3976 hz.2, hz.1⟩) (x := fun _ => x) (x' := fun _ => x')
    (fun _ => ⟨hx, hx0⟩) (fun _ => ⟨hx', h_ne_zero_hyp_2016⟩) hy hy'
  simpa [core_arithmetic_prop_lem_1546, CoreArithmeticNs2318.convex_measure_eq_lem_2852] using hd

theorem convex_measure_eq_lem_5300 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem convex_measure_eq_lem_1962 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) : ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, matrix_linear_eq_lem_2192, az⟩ := ha
  obtain ⟨mvpoly_poly_le_lem_86, ⟨B, hB⟩, poly_prop_of_coeff_lem_4, combinatoricsGraphDef_40⟩ := hb
  refine ⟨fun m => (am m).add (mvpoly_poly_le_lem_86 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (matrix_linear_eq_lem_2192 m μ) (poly_prop_of_coeff_lem_4 m μ), fun m hm => ?_⟩
  simp [az m hm, combinatoricsGraphDef_40 m hm]

theorem convex_measure_eq_lem_5006 {matrixLinearDef_1292 : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} (h : matrixLinearDef_1292.CoreArithmeticNs2604 a) (t : ℝ≥0) : matrixLinearDef_1292.CoreArithmeticNs2604 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem convex_measure_prop_lem_1050 {matrixLinearDef_1292 : CoreArithmeticNs2422} {a b : ℕ → ℝ → ℝ≥0} (ha : matrixLinearDef_1292.CoreArithmeticNs2604 a) (hb : matrixLinearDef_1292.CoreArithmeticNs2604 b) :
    matrixLinearDef_1292.CoreArithmeticNs2604 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem convex_measure_eq_lem_6588 {n : ℕ} {p b : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}
    (h : ∀ j μ, b j μ ≠ 0 → p j μ = lam) : sumIntegralDef n p b = lam * IsPrimeSumIntegralNeZeroPred n b := by
  unfold sumIntegralDef IsPrimeSumIntegralNeZeroPred
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  have matrix_linear_exists_lem_288 : (p m μ : ℝ) * b m μ = lam * b m μ := by
    by_cases hb : b m μ = 0
    · simp [hb]
    · rw [h m μ hb]
  show (p m μ : ℝ) * (b m μ : ℝ) / μ = (lam : ℝ) * ((b m μ : ℝ) / μ)
  rw [matrix_linear_exists_lem_288, mul_div_assoc]

theorem log_le_lem_1294 {q : ℕ} [NeZero q] (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (h_card_lt_hyp : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_hyp_43328 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have val_fld_6406 : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have val_fld_2864 : 0 < sc.T := by linarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_hyp_4904 : 0 < Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_step_hyp_51080 : Real.exp (sc.T ^ (1 / 2000 : ℝ)) ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_right _ _
  have h_dvd_hyp_212 : (q : ℝ) * sc.T ^ 10 ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_left _ _
  have h_le_hyp_3986 : Real.log (max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ)))) ≤
      sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
    have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    rcases le_total ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with h | h
    · rw [max_eq_right h, Real.log_exp]; linarith
    · rw [max_eq_left h, Real.log_mul (ne_of_gt (by linarith)) (pow_pos val_fld_2864 10).ne', Real.log_pow]
      push_cast; linarith
  generalize max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) = M at h_step_hyp_51080 h_dvd_hyp_212 h_le_hyp_3986
  have prop_fld_1538 : 0 < M := lt_of_lt_of_le h_step_hyp_4904 h_step_hyp_51080
  have h_step_hyp_5328 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_le_hyp_2852 : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one prop_fld_1538.le
  have h_ne_zero_hyp_604 : 0 < (⌈M⌉₊ : ℝ) := lt_of_lt_of_le prop_fld_1538 h_step_hyp_5328
  refine ⟨⌈M⌉₊, by exact_mod_cast h_ne_zero_hyp_604, h_dvd_hyp_212.trans h_step_hyp_5328, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (⌈M⌉₊ : ℝ) := Real.log_le_log h_step_hyp_4904 (h_step_hyp_51080.trans h_step_hyp_5328)
  · have val_fld_2826 : 1 ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg val_fld_2864.le _)
    have hM1 : 1 ≤ M := val_fld_2826.trans h_step_hyp_51080
    have h_log_eq_hyp_6 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) val_fld_6406
    have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have h_ne_hyp_404 : (⌈M⌉₊ : ℝ) ≤ 2 * M := by linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log h_ne_zero_hyp_604 h_ne_hyp_404
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) prop_fld_1538.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T := by linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h_card_lt_hyp

theorem convex_measure_le_lem_4198 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) :
    10 / sc.T + ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 / 25 ≤ sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h32 := ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1002.convex_measure_le_lem_2876 hT
  have h12 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have he0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have he1 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ 1 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have hr : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_step_hyp_48100 : 10 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 2 / 3 := by
    have : 10 / sc.T = (10 / 32) * (32 / sc.T) := by ring
    rw [this]
    nlinarith
  have hsq : ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by nlinarith
  nlinarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954.ConvexMeasureNs962

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem convex_measure_prop_lem_1506 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {h_step_hyp_56660 : ZmodLogZmodStruct w sc q p} {h_step_hyp_18402 : ZmodLogZmodStruct w sc q ((1 - lam) • g')} {h_step_hyp_2982 : ZmodLogZmodStruct w sc q' ((1 - lam) • g)}
    {h_step_hyp_53990 : ZmodLogZmodStruct w sc q' ((1 - lam) • g')} {h_step_hyp_46960 : ZmodLogZmodStruct w sc q ((1 - lam) • g)}
    (h_step_hyp_40630 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_56660) (h_step_hyp_7588 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_18402) (h_step_hyp_26596 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_2982) (h_step_hyp_9892 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_53990) (h_step_hyp_2022 : ConvexMeasureNs1482.AbsZmodStruct2 h_step_hyp_46960)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    dist (h_step_hyp_56660.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X') ^ 2 ≤
      dist (h_step_hyp_56660.Y Z ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_53990.Y X' ⊞₂ h_step_hyp_46960.Y Z) ^ 2 + sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2 := by
  obtain ⟨h_step_hyp_21332, h_det_hyp_82, h_step_hyp_8460⟩ := convex_measure_iff_lem_102.1 h_eq_hyp_4346
  obtain ⟨h_mem_hyp_1758, hYX⟩ := Indep.wittSubspaceDef_454 h_step_hyp_21332 h_step_hyp_8460 (fun x : ZMod q' => Equiv.subRight ((x.val : ℕ) : ZMod q))
  set Y : towerBound → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with h_step_hyp_54166
  have h_step_hyp_55502 : MatrixLinearNs1134 Y := h_mem_hyp_1758
  have h_step_hyp_2544 : Indep Y X' := hYX
  have h_step_hyp_420 := ArtinDedekindLSeries.ConvexMeasureNs1988.convex_measure_eq_lem_5764 (w := w) lam X' h_det_hyp_82
  have h1 := ConvexMeasureNs962.convex_measure_eq_lem_6204 h_step_hyp_2544 (h_step_hyp_56660.fix _ h_step_hyp_55502) (h_step_hyp_56660.mean _ h_step_hyp_55502) (h_step_hyp_18402.fix _ h_step_hyp_55502) (h_step_hyp_18402.mean _ h_step_hyp_55502)
    h_step_hyp_420 (h_step_hyp_2982.fix X' h_det_hyp_82)
  rw [CoreArithmeticNs2318.convex_measure_eq_lem_5090 (h_step_hyp_53990.Y X') (h_step_hyp_46960.Y Z)]
  have h2 := ConvexMeasureNs962.convex_measure_eq_lem_6204 h_step_hyp_8460 (h_step_hyp_56660.fix Z h_step_hyp_21332) (h_step_hyp_56660.mean Z h_step_hyp_21332) (h_step_hyp_46960.fix Z h_step_hyp_21332) (h_step_hyp_46960.mean Z h_step_hyp_21332)
    h_step_hyp_420 (h_step_hyp_53990.fix X' h_det_hyp_82)
  rw [h1, h2]
  have e1 : dist (h_step_hyp_56660.Y Y) (h_step_hyp_18402.Y Y) ^ 2 = norm_integral_eq_of_measurable_lem (h_step_hyp_56660.Y Y) ^ 2 + norm_integral_eq_of_measurable_lem (h_step_hyp_18402.Y Y) ^ 2 - 2 * tensorLiouvilleDef_126 (h_step_hyp_56660.Y Y) (h_step_hyp_18402.Y Y) := by
    unfold tensorLiouvilleDef_126; ring
  have e2 : dist (lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_2982.Y X') ^ 2 = norm_integral_eq_of_measurable_lem (lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ^ 2 +
      norm_integral_eq_of_measurable_lem (h_step_hyp_2982.Y X') ^ 2 - 2 * (lam * tensorLiouvilleDef_126 (h_step_hyp_2982.Y X') (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')) := by
    rw [CoreArithmeticNs2318.convex_measure_eq_lem_500 (h_step_hyp_2982.Y X'), ← CoreArithmeticNs2318.convex_measure_eq_lem_1146]
    unfold tensorLiouvilleDef_126; ring
  have matrix_linear_eq_lem_9940 : dist (h_step_hyp_56660.Y Z) (h_step_hyp_46960.Y Z) ^ 2 = norm_integral_eq_of_measurable_lem (h_step_hyp_56660.Y Z) ^ 2 + norm_integral_eq_of_measurable_lem (h_step_hyp_46960.Y Z) ^ 2 - 2 * tensorLiouvilleDef_126 (h_step_hyp_56660.Y Z) (h_step_hyp_46960.Y Z) := by
    unfold tensorLiouvilleDef_126; ring
  have matrix_linear_eq_lem_662 : dist (lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (h_step_hyp_53990.Y X') ^ 2 = norm_integral_eq_of_measurable_lem (lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') ^ 2 +
      norm_integral_eq_of_measurable_lem (h_step_hyp_53990.Y X') ^ 2 - 2 * (lam * tensorLiouvilleDef_126 (h_step_hyp_53990.Y X') (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')) := by
    rw [CoreArithmeticNs2318.convex_measure_eq_lem_500 (h_step_hyp_53990.Y X'), ← CoreArithmeticNs2318.convex_measure_eq_lem_1146]
    unfold tensorLiouvilleDef_126; ring
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  obtain ⟨mvpoly_poly_submodule_exists_lem_6, hsg, h_surj_hyp_10, -⟩ := H.convex_measure_eq_lem_2594
  obtain ⟨htp, core_arithmetic_eq_lem_3266, h_step_hyp_6250, -⟩ := H.tiles
  have hc' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact le_trans le_add_self (H.le_top j μ)
  have hcc : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.core_arithmetic_le_lem_1050 j μ) zero_le
  have matrix_linear_exists_lem_288 : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (H.le_top j μ)
  have hm' : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g')) j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num)) (H.le_top j μ)
  have hm : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) j μ ≤ top j μ := fun j μ => by
    have h0 := hcc j μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 ⊢
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num))
      (le_trans (add_le_add le_rfl h0) (H.le_top j μ))
  have h_eq_hyp_6532 := ConvexMeasureNs962.convex_measure_eq_lem_5300 h_surj_hyp_10 (1 - lam)
  have matrix_linear_eq_lem_13878 := ConvexMeasureNs962.convex_measure_eq_lem_5300 hsg (1 - lam)
  have h_eq_hyp_7446 := ConvexMeasureNs962.convex_measure_eq_lem_5006 h_step_hyp_6250 (1 - lam)
  have combinatorics_graph_eq_lem_3166 := ConvexMeasureNs962.convex_measure_eq_lem_5006 core_arithmetic_eq_lem_3266 (1 - lam)
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_4534, h_step_hyp_20778, h_log_le_hyp_132⟩ := ConvexMeasureNs962.log_le_lem_1294 H.polynomial_rings_exists_lem_300 H.exp_eventually_lem_18 H.polynomialRingsDef_220
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  obtain ⟨MatrixLinearNs904⟩ := (H.abelian_heights_eq_lem_2442 p mvpoly_poly_submodule_exists_lem_6 htp matrix_linear_exists_lem_288).1 Q h_step_hyp_20778 h_log_le_hyp_132
  obtain ⟨matrixLinearDef_602⟩ := (H.abelian_heights_eq_lem_2442 _ h_eq_hyp_6532 h_eq_hyp_7446 hc').1 Q h_step_hyp_20778 h_log_le_hyp_132
  obtain ⟨MatrixLinearNs476⟩ := (H.abelian_heights_eq_lem_2442 _ matrix_linear_eq_lem_13878 combinatorics_graph_eq_lem_3166 (fun j μ => (hcc j μ).trans (hc' j μ))).1 Q h_step_hyp_20778 h_log_le_hyp_132
  have matrix_linear_exists_lem_1100 := ConvexMeasureNs962.convex_measure_eq_lem_5300 (ConvexMeasureNs962.convex_measure_eq_lem_1962 mvpoly_poly_submodule_exists_lem_6 h_eq_hyp_6532) (1 / 2)
  have tm' := ConvexMeasureNs962.convex_measure_eq_lem_5006 (ConvexMeasureNs962.convex_measure_prop_lem_1050 htp h_eq_hyp_7446) (1 / 2)
  have matrix_linear_le_lem_2338 := ConvexMeasureNs962.convex_measure_eq_lem_5300 (ConvexMeasureNs962.convex_measure_eq_lem_1962 mvpoly_poly_submodule_exists_lem_6 matrix_linear_eq_lem_13878) (1 / 2)
  have tm := ConvexMeasureNs962.convex_measure_eq_lem_5006 (ConvexMeasureNs962.convex_measure_prop_lem_1050 htp combinatorics_graph_eq_lem_3166) (1 / 2)
  obtain ⟨h_step_hyp_40492⟩ := (H.abelian_heights_eq_lem_2442 _ matrix_linear_exists_lem_1100 tm' hm').1 Q h_step_hyp_20778 h_log_le_hyp_132
  obtain ⟨MatrixLinearNs1444⟩ := (H.abelian_heights_eq_lem_2442 _ matrix_linear_le_lem_2338 tm hm).1 Q h_step_hyp_20778 h_log_le_hyp_132
  obtain ⟨h_step_hyp_49618, h_step_hyp_8192⟩ := (H.abelian_heights_eq_lem_2442 _ matrix_linear_exists_lem_1100 tm' hm').2.1
  obtain ⟨h_step_hyp_55514, h_step_hyp_7920⟩ := (H.abelian_heights_eq_lem_2442 _ matrix_linear_le_lem_2338 tm hm).2.1
  have h_log_hyp_216 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_le_hyp_132
  have c1 := ConvexMeasureNs1482.abs_le_of_log_zmod_lem h_step_hyp_4534 h_log_hyp_216 H.polynomial_rings_exists_lem_300 MatrixLinearNs904 matrixLinearDef_602 h_step_hyp_40492 h_step_hyp_8192 h_step_hyp_40630 h_step_hyp_7588 h_step_hyp_55502
  have c2 := ConvexMeasureNs1482.abs_le_of_log_zmod_lem h_step_hyp_4534 h_log_hyp_216 H.polynomial_rings_exists_lem_300 MatrixLinearNs904 MatrixLinearNs476 MatrixLinearNs1444 h_step_hyp_7920 h_step_hyp_40630 h_step_hyp_2022 h_step_hyp_21332
  have g1 : sumIntegralDef sc.n p ((1 - lam) • g') = lam * IsPrimeSumIntegralNeZeroPred sc.n ((1 - lam) • g') :=
    ConvexMeasureNs962.convex_measure_eq_lem_6588 fun j μ h => H.matrix_linear_eq_lem_11828 j μ fun h0 => h (by simp [h0])
  have g2 : sumIntegralDef sc.n p ((1 - lam) • g) = lam * IsPrimeSumIntegralNeZeroPred sc.n ((1 - lam) • g) :=
    ConvexMeasureNs962.convex_measure_eq_lem_6588 fun j μ h => H.matrix_linear_eq_lem_11828 j μ fun h0 => h (by
      have hg0 : g j μ = 0 := le_antisymm ((H.core_arithmetic_le_lem_1050 j μ).trans h0.le) zero_le
      simp [hg0])
  rw [g1] at c1
  rw [g2] at c2
  have n1 := h_step_hyp_40630.finrank_abs_zmod_eq_lem _ h_step_hyp_55502
  have polynomial_rings_not_lem_24 := h_step_hyp_40630.finrank_abs_zmod_eq_lem Z h_step_hyp_21332
  have convexMeasureDef_106 := h_step_hyp_7588.finrank_abs_zmod_eq_lem _ h_step_hyp_55502
  have polynomial_rings_le_lem_1608 := h_step_hyp_9892.finrank_abs_zmod_eq_lem X' h_det_hyp_82
  have polynomial_rings_le_lem_1756 := h_step_hyp_26596.finrank_abs_zmod_eq_lem X' h_det_hyp_82
  have polynomial_rings_le_lem_1080 := h_step_hyp_2022.finrank_abs_zmod_eq_lem Z h_step_hyp_21332
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) H.polynomial_rings_exists_lem_300.1
  have h_ne_zero_hyp_608 : (0 : ℝ) ≤ lam := lam.2
  have val_fld_1682 : (lam : ℝ) ≤ 1 := by exact_mod_cast H.exp_le_lem_62
  have mvpoly_poly_supp_mem_lem_114 : ∀ x y : ℝ, |x - y| ≤ 1 / sc.T → |(lam : ℝ) * x - lam * y| ≤ 1 / sc.T := by
    intro x y h
    rw [← mul_sub, abs_mul, abs_of_nonneg h_ne_zero_hyp_608]
    calc (lam : ℝ) * |x - y| ≤ 1 * (1 / sc.T) := mul_le_mul val_fld_1682 h (abs_nonneg _) zero_le_one
      _ = 1 / sc.T := one_mul _
  have p1 := mvpoly_poly_supp_mem_lem_114 _ _ (h_step_hyp_26596.zmod_fld_8 X' h_det_hyp_82)
  have p2 := mvpoly_poly_supp_mem_lem_114 _ _ (h_step_hyp_9892.zmod_fld_8 X' h_det_hyp_82)
  have hb := ConvexMeasureNs962.convex_measure_le_lem_4198 H.polynomial_rings_exists_lem_300
  have h_step_hyp_48100 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  rw [h_step_hyp_48100] at hb
  rw [abs_le] at n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756 polynomial_rings_le_lem_1080 c1 c2 p1 p2
  linarith [n1.1, n1.2, polynomial_rings_not_lem_24.1, polynomial_rings_not_lem_24.2, convexMeasureDef_106.1, convexMeasureDef_106.2, polynomial_rings_le_lem_1608.1, polynomial_rings_le_lem_1608.2, polynomial_rings_le_lem_1756.1, polynomial_rings_le_lem_1756.2, polynomial_rings_le_lem_1080.1, polynomial_rings_le_lem_1080.2, c1.1, c1.2, c2.1, c2.2,
    p1.1, p1.2, p2.1, p2.2]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
