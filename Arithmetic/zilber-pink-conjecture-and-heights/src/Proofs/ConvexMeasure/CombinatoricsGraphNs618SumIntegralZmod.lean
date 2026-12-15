module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeSumExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinear314
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart26
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe1536
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod206

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : WittSubspaceNs1120 D)

def sumIntegralZmodDef (N : Finset (OnePoint (ZMod p))) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p,
    (1 / 2 : ℝ) * (((zmodZmodDef_270 N (fun _ i ν => t.toNNReal * (convexMeasureDef_882 t lam e om n i ν - convexMeasureDef_290 t lam e om n i ν)) m μ : ℝ)) ^ 2 -
      ((sumZmodZmodDef_20 N (fun _ i ν => t.toNNReal * (convexMeasureDef_882 t lam e om n i ν - convexMeasureDef_290 t lam e om n i ν)) m μ : ℝ)) ^ 2) ∂zmodDef_38 p

theorem convex_measure_prop_of_zmod_lem_36 {n : ℕ} (E₁ E₂ : towerBound → ZMod (p ^ n)) (w : OnePoint (ZMod p)) :
    ConvexMeasureNs2250 E₁ E₂ w (absZmodDef_14 E₁ E₂ w) (absZmodDef_26 E₁ E₂ w) := by
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [absZmodDef_14, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
    · funext ω
      simp [absZmodDef_26, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
  | coe s =>
    refine ⟨!![1, (s.val : ZMod (p ^ n)); 0, 1], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [absZmodDef_14, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]
    · funext ω
      simp [absZmodDef_26, matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two]

theorem convex_measure_eq_lem_6108 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (c : ℝ≥0) : ConvexMeasureNs1910 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem convex_measure_eq_lem_4380 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : matrixMatrixDef_4 p n a b = matrixMatrixDef_4 p n b a := by
  unfold matrixMatrixDef_4
  exact Finset.sum_congr rfl fun i _ => ConvexMeasureNs366.convex_measure_eq_lem_3534 fun μ _ => mul_comm _ _

theorem convex_measure_eq_lem_3774 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) (hc : ConvexMeasureNs1910 n c) :
    matrixMatrixDef_4 p n (fun i μ => a i μ + b i μ) c = matrixMatrixDef_4 p n a c + matrixMatrixDef_4 p n b c := by
  unfold matrixMatrixDef_4
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  obtain ⟨matrixDetMatrixDef_18, h_step_hyp_18248⟩ := hb.2.1
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  exact ConvexMeasureNs366.convex_measure_eq_of_measurable_lem_72 (ha.1 i) ⟨MatrixLinearNs1932, fun μ => h_step_hyp_42998 i μ⟩ (hb.1 i) ⟨matrixDetMatrixDef_18, fun μ => h_step_hyp_18248 i μ⟩ (hc.1 i)
    ⟨MatrixLinearNs2072, fun μ => hBc i μ⟩

theorem convex_measure_eq_of_measurable_lem_22 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hg : Measurable g)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hgf : ∀ μ ∈ matrix_linear_eq_lem_80 p, g μ ≤ f μ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) =
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f + g)) / 2 + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f - g)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f - g)) / 2 := by
  obtain ⟨ArtinGaloisNs1484, hBf⟩ := hfb
  obtain ⟨CoreArithmeticNs1276, hBg⟩ := hgb
  have mvpolyPolyIdealDef_138 :=
    AnalyticZeroFree.Cone.measurable_sum_mem_lem (p := p) (hf.add hg) ⟨ArtinGaloisNs1484 + CoreArithmeticNs1276, fun μ => add_le_add (hBf μ) (hBg μ)⟩
  have pd := AnalyticZeroFree.Cone.measurable_sum_mem_lem (p := p) (hf.sub hg) ⟨ArtinGaloisNs1484, fun μ => tsub_le_self.trans (hBf μ)⟩
  have pf := AnalyticZeroFree.Cone.measurable_sum_mem_lem (p := p) hf ⟨ArtinGaloisNs1484, hBf⟩
  have logSuppCoeffDef := AnalyticZeroFree.Cone.measurable_sum_mem_lem (p := p) hg ⟨CoreArithmeticNs1276, hBg⟩
  unfold primeIntegralPrimeDef
  rw [← integral_add (AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 pf.1 pf.1) (AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 logSuppCoeffDef.1 logSuppCoeffDef.1), ← integral_div, ← integral_div,
    ← integral_add ((AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 mvpolyPolyIdealDef_138.1 mvpolyPolyIdealDef_138.1).div_const 2) ((AnalyticZeroFree.Cone.core_arithmetic_le_lem_102 pd.1 pd.1).div_const 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [Set.indicator_of_mem hμ, Pi.add_apply, Pi.sub_apply, NNReal.coe_add, NNReal.coe_sub (hgf μ hμ)]
    ring
  · simp [Set.indicator_of_notMem hμ]

theorem submodule_le_of_witt_lem (hW : IsConvexMeasureIffPred8) {t lam e MatrixLinearNs1520 : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om)
    {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : ZmodStruct12 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ N) {M : ℝ} (hM : 1 ≤ M)
    (h_step_hyp_47798 : matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) + matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (w : CurveReduction p W.M) (hw : w.ConvexMeasureNs310) :
    ∑ v ∈ N, (ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
        (t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 v) w - t * tensorLiouvilleDef_126 T.β.η w) - w.matrix_linear_le_lem_12 ≤
      norm_integral_eq_of_measurable_lem w ^ 2 / 2 + (1 / 2) * (lam ^ 2 * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) +
        matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om)) + sumIntegralZmodDef N t lam e om n + 10 * lam ^ 2 * M * ε₁) := by
  classical
  have ht := h.convex_measure_le_lem_750
  have h_le_hyp_11608 : 0 ≤ lam := by rw [h.log_abs_sum_mem_lem_4]; positivity
  have h_log_hyp_438 : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ h_le_hyp_11608
  have h_step_hyp_40016 : lam.toNNReal = (k : ℝ≥0) * t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, h_log_hyp_438, Real.coe_toNNReal _ ht.le, h.log_abs_sum_mem_lem_4]
    simp
  obtain ⟨hpS, h_mem_hyp_2486, h_step_hyp_58126, h_step_hyp_23250⟩ := convex_measure_prop_lem_1036 h
  have h_le_hyp_12828 : ConvexMeasureNs1910 n (convexMeasureDef_218 t lam e om) := (convex_measure_prop_lem_68 h).1
  have h_eq_hyp_922 : ConvexMeasureNs1910 n (convexMeasureDef_338 e om) := (convex_measure_prop_lem_68 h).2
  have hpos : ∀ μ ∈ matrix_linear_eq_lem_80 p, 0 < μ := fun μ hμ => one_pos.trans (convex_measure_le_lem_700 hW hμ).1
  have hint : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, convexMeasureDef_290 t lam e om n i μ ≤ convexMeasureDef_882 t lam e om n i μ ∧
      convexMeasureDef_882 t lam e om n (i + 1) μ ≤ convexMeasureDef_290 t lam e om n i μ := fun i μ hμ => (abs_lt_lem_508 h i (hpos μ hμ)).2.1
  have hinv : ∀ v, Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = v :=
    fun v => Function.leftInverse_invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective v
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 v with hz
  have H := convex_measure_prop_of_zmod_lem_242 N z
  have IsPolyCoeffNatDegLePred6 : ∑ v ∈ N, (ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) w - t * tensorLiouvilleDef_126 T.β.η w) - w.matrix_linear_le_lem_12 =
      ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) w -
        lam * tensorLiouvilleDef_126 w T.β.η := by
    rw [ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_map, Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, convex_measure_eq_lem_500 T.β.η w]
    simp only [hinv]
    linear_combination (tensorLiouvilleDef_126 w T.β.η) * h.log_abs_sum_mem_lem_4
  rw [IsPolyCoeffNatDegLePred6]
  have h1 := H.le w hw
  have h2 := convex_measure_le_lem_66 w (zmodDef_324 N z) (lam.toNNReal • T.β.η)
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_5064, h_log_hyp_438] at h2
  have hd := abs_le_lem_16 (zmodDef_324 N z) (lam.toNNReal • T.β.η)
  rw [convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_lem_5064, h_log_hyp_438] at hd
  have hframe : ∀ u, ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 u (absZmodDef_14 h_step_hyp_41600 h_zmod_hyp_8 u) (absZmodDef_26 h_step_hyp_41600 h_zmod_hyp_8 u) := convex_measure_prop_of_zmod_lem_36 h_step_hyp_41600 h_zmod_hyp_8
  have hzf : (fun v => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) = fun v => t.toNNReal •
      (primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (absZmodDef_14 h_step_hyp_41600 h_zmod_hyp_8 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) ⊞₂
        primeZmodDef_20 PolynomialRingsNs2078 n (convexMeasureDef_290 t lam e om n) (absZmodDef_26 h_step_hyp_41600 h_zmod_hyp_8 (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))) := by
    funext v
    simp only [hz]
    rw [convex_measure_eq_of_zmod_lem_466 PolynomialRingsNs2078 h_step_hyp_58126 h_step_hyp_23250 hint h_step_hyp_59994 (hframe _)]
  have hnew := T.prop_fld_1740 N hNN hN (absZmodDef_14 h_step_hyp_41600 h_zmod_hyp_8) (absZmodDef_26 h_step_hyp_41600 h_zmod_hyp_8)
    (fun v _ => hframe v)
  have h_step_hyp_3454 := H.le T.β.η T.β.convex_measure_eq_lem_2858
  rw [hzf] at h_step_hyp_3454
  rw [convex_measure_eq_lem_500 T.β.η] at h_step_hyp_3454

  have ha : ∀ _v : OnePoint (ZMod p), ConvexMeasureNs1910 n (t.toNNReal • convexMeasureDef_882 t lam e om n) :=
    fun _ => convex_measure_eq_lem_6108 h_step_hyp_58126 _
  have hc : ∀ _v : OnePoint (ZMod p), ConvexMeasureNs1910 n (t.toNNReal • convexMeasureDef_290 t lam e om n) :=
    fun _ => convex_measure_eq_lem_6108 h_step_hyp_23250 _
  have hac : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ matrix_linear_eq_lem_80 p,
      (t.toNNReal • convexMeasureDef_290 t lam e om n) i μ ≤ (t.toNNReal • convexMeasureDef_882 t lam e om n) i μ ∧
        (t.toNNReal • convexMeasureDef_882 t lam e om n) (i + 1) μ ≤ (t.toNNReal • convexMeasureDef_290 t lam e om n) i μ := by
    intro _ i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint i μ hμ).1 (by positivity),
      mul_le_mul_of_nonneg_left (hint i μ hμ).2 (by positivity)⟩
  have mvpoly_poly_ideal_exists_lem_42 := sum_integral_le_of_zmod_lem PolynomialRingsNs2078 (N := N) (a := fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n)
    (c := fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n) ha hc (fun v i μ hμ => (hac v i μ hμ).1) h_step_hyp_59994
    (Z := fun _ : towerBound => ()) (ConvexMeasureNs72.convex_measure_eq_lem_6748 h_step_hyp_59994.1) (y := fun _ => 0) (fun _ _ => fun g _ => convex_measure_eq_zero_lem_972 g)
    OnePoint.infty
  have val_fld_5684 : (fun v => zmodDef_164 PolynomialRingsNs2078 n ((fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) v)
      ((fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n) v) h_step_hyp_41600 h_zmod_hyp_8 v ⊞₂ (fun _ => (0 : W.M.F)) v) = z := by
    funext v
    simp only [convex_measure_eq_lem_2852, hz]
    exact AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_330 PolynomialRingsNs2078 h_step_hyp_58126 h_step_hyp_23250 _ h_step_hyp_59994 v
  rw [val_fld_5684, ← convex_measure_prop_of_zmod_lem_106 N z, ConvexMeasureNs1422.convex_measure_eq_lem_4080, ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662, convex_measure_iff_lem_362,
    ← sum_integral_mem_lem_34 hW ha hc hac] at mvpoly_poly_ideal_exists_lem_42

  have hdiff : ((fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) - fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n) =
      fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * convexMeasureDef_882 t lam e om n i ν - t.toNNReal * convexMeasureDef_290 t lam e om n i ν := by
    funext v i ν
    rfl
  have h_sum_hyp_8 : primeZmodDef_24 p n N (fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) (fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n) =
      sumIntegralZmodDef N t lam e om n := by
    have hd' : ((fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) - fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n) =
        fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * (convexMeasureDef_882 t lam e om n i ν - convexMeasureDef_290 t lam e om n i ν) := by
      rw [hdiff]
      funext v i ν
      rw [mul_tsub]
    unfold primeZmodDef_24 sumIntegralZmodDef
    rw [hd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_const_mul]

  have hA := convex_measure_prop_lem_1662 (N := N) hW ha hc hac
  have hC := convex_measure_prop_lem_330 (N := N) hW ha hc hac
  have hCA := convex_measure_le_lem_2874 (N := N) hW ha hc hac
  have hsum := sum_mem_lem_646 (N := N) ha hc hac
  have hsub := convex_measure_mem_lem_330 (N := N) ha hc hac
  have h_step_hyp_9926 : matrixMatrixDef_4 p n (sumZmodZmodDef_18 N (fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) (fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n)) (sumZmodZmodDef_18 N (fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) (fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n)) + matrixMatrixDef_4 p n (primeSumZmodDef_8 N (fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) (fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n)) (primeSumZmodDef_8 N (fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) (fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n)) =
      lam ^ 2 * (matrixMatrixDef_4 p n (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ)
          (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) +
        matrixMatrixDef_4 p n (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ)) := by
    rw [← det_sum_eq_of_poly_finrank_lem hW h]
    simp only [matrixMatrixDef_4]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨core_arithmetic_mem_lem_582, hBA⟩ := hA.2.1
    obtain ⟨IsMatrixPrimeNormExistsPred4, hBC⟩ := hC.2.1
    rw [convex_measure_eq_of_measurable_lem_22 (hA.1 m) ⟨core_arithmetic_mem_lem_582, fun μ => hBA m μ⟩ (hC.1 m) ⟨IsMatrixPrimeNormExistsPred4, fun μ => hBC m μ⟩
      fun μ hμ => (hCA m μ hμ).1]
    congr 1
    · congr 1
      refine ConvexMeasureNs366.convex_measure_eq_lem_3534 fun μ hμ => ?_
      have e1 : (sumZmodZmodDef_18 N (fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) (fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n) m + primeSumZmodDef_8 N (fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) (fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n) m) μ = lam.toNNReal * (convexMeasureDef_882 t lam e om n m μ + convexMeasureDef_290 t lam e om n m μ) := by
        rw [Pi.add_apply, hsum m μ hμ]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, hN, nsmul_eq_mul, h_step_hyp_40016]
        ring
      rw [e1]
    · congr 1
      refine ConvexMeasureNs366.convex_measure_eq_lem_3534 fun μ hμ => ?_
      have e2 : (sumZmodZmodDef_18 N (fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) (fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n) m - primeSumZmodDef_8 N (fun _ => t.toNNReal • convexMeasureDef_882 t lam e om n) (fun _ => t.toNNReal • convexMeasureDef_290 t lam e om n) m) μ = primeDef_172 t lam e om n m μ := by
        rw [Pi.sub_apply, hsub m μ hμ, hdiff]
        exact convex_measure_eq_of_prime_card_lem hW h N hN m (Finset.mem_range.1 hm) hμ
      rw [e2]
  rw [h_step_hyp_9926, h_sum_hyp_8] at mvpoly_poly_ideal_exists_lem_42

  have hQ := AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_310 PolynomialRingsNs2078 hpS h_mem_hyp_2486 h_step_hyp_59994 OnePoint.infty
  have h_le_hyp_8284 : norm_integral_eq_of_measurable_lem T.β.η ≤ ε₁ + norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 OnePoint.infty) := by
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 T.β.η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p OnePoint.infty)]
    have h3 := dist_triangle (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p OnePoint.infty))
      (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 OnePoint.infty) 0
    have h4 := T.β.zmod_le_fld_6 OnePoint.infty
    show dist _ 0 ≤ ε₁ + dist _ 0
    linarith
  have hx0 := convex_measure_eq_zero_lem_728 (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 OnePoint.infty)
  have hy0 := convex_measure_eq_zero_lem_728 T.β.η
  have h_step_hyp_48178 : norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 OnePoint.infty) ≤ M := by
    nlinarith
  have hy2 : norm_integral_eq_of_measurable_lem T.β.η ^ 2 ≤ (ε₁ + norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 OnePoint.infty)) ^ 2 :=
    pow_le_pow_left₀ hy0 h_le_hyp_8284 2
  have h_step_hyp_32482 : norm_integral_eq_of_measurable_lem T.β.η ^ 2 ≤ matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) +
      matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n) + 3 * M * ε₁ := by
    nlinarith [mul_le_mul_of_nonneg_left h_step_hyp_48178 hε₀, mul_le_mul_of_nonneg_left hε₁ hε₀]
  have hpb := AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_eq_lem_3072 hpS h_le_hyp_12828
  have hqb := AnalyticZeroFree.Cone.CoreArithmeticNs2430.convex_measure_eq_lem_3072 h_mem_hyp_2486 h_eq_hyp_922
  have g1 : matrixMatrixDef_4 p n (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) = matrixMatrixDef_4 p n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) +
      matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) :=
    convex_measure_eq_lem_3774 (p := p) hpS h_le_hyp_12828 hpb
  have g2 := convex_measure_eq_lem_3774 (p := p) hpS h_le_hyp_12828 hpS
  have coreArithmeticDef_2204 := convex_measure_eq_lem_3774 (p := p) hpS h_le_hyp_12828 h_le_hyp_12828
  have artin_galois_eq_lem_10278 : matrixMatrixDef_4 p n (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) = matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) +
      matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) :=
    convex_measure_eq_lem_3774 (p := p) h_mem_hyp_2486 h_eq_hyp_922 hqb
  have artin_galois_eq_lem_1364 := convex_measure_eq_lem_3774 (p := p) h_mem_hyp_2486 h_eq_hyp_922 h_mem_hyp_2486
  have artin_galois_eq_lem_4184 := convex_measure_eq_lem_3774 (p := p) h_mem_hyp_2486 h_eq_hyp_922 h_eq_hyp_922
  have s1 := convex_measure_eq_lem_4380 (p := p) n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ)
  have s2 := convex_measure_eq_lem_4380 (p := p) n (convexMeasureDef_218 t lam e om) (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ)
  have witt_subspace_eq_lem_2272 := convex_measure_eq_lem_4380 (p := p) n (pS t lam e om n) (convexMeasureDef_218 t lam e om)
  have witt_subspace_eq_lem_3180 := convex_measure_eq_lem_4380 (p := p) n (convexMeasureDef_518 t lam e om n) (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ)
  have witt_subspace_le_lem_560 := convex_measure_eq_lem_4380 (p := p) n (convexMeasureDef_338 e om) (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ)
  have core_arithmetic_eq_lem_5898 := convex_measure_eq_lem_4380 (p := p) n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_338 e om)
  have hip := hnew.trans h_step_hyp_3454
  have h_step_hyp_21728 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left h_step_hyp_32482 h_step_hyp_21728
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left hip (by positivity : (0 : ℝ) ≤ 2 * lam)
  have linear_recurrence_eq_lem_320 : lam ^ 2 * ε₁ ≤ lam ^ 2 * (M * ε₁) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₀ hM) h_step_hyp_21728
  have linear_recurrence_eq_lem_844 : 0 ≤ lam ^ 2 * M * ε₁ := mul_nonneg (mul_nonneg h_step_hyp_21728 (by linarith)) hε₀
  have key : matrixMatrixDef_4 p n (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) +
      matrixMatrixDef_4 p n (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) - 2 * (matrixMatrixDef_4 p n (fun i μ => pS t lam e om n i μ + convexMeasureDef_218 t lam e om i μ) (pS t lam e om n) + matrixMatrixDef_4 p n (fun i μ => convexMeasureDef_518 t lam e om n i μ + convexMeasureDef_338 e om i μ) (convexMeasureDef_518 t lam e om n)) + (matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) + matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n)) = (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om)) := by
    linarith
  have h_le_hyp_7908 : dist (zmodDef_324 N z) (lam.toNNReal • T.β.η) ^ 2 ≤ lam ^ 2 * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) +
      matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om)) + sumIntegralZmodDef N t lam e om n + 10 * lam ^ 2 * M * ε₁ := by
    rw [hd]
    linear_combination mvpoly_poly_ideal_exists_lem_42 + linear_recurrence_eq_lem_486 + linear_recurrence_eq_lem_500 + 2 * linear_recurrence_eq_lem_320 + 5 * linear_recurrence_eq_lem_844 + lam ^ 2 * key
  linear_combination h1 + h2 + (1 / 2 : ℝ) * sq_nonneg (norm_integral_eq_of_measurable_lem w - dist (zmodDef_324 N z) (lam.toNNReal • T.β.η)) +
    (1 / 2 : ℝ) * h_le_hyp_7908

end AnalyticZeroFree
