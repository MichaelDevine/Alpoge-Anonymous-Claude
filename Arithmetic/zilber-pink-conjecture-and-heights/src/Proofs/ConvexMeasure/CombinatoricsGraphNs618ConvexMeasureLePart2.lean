module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart60
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ZmodEq1002
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart20
public import Proofs.CoreArithmetic.CoreArithmeticNs2462CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumEq706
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

private theorem convex_measure_le_lem_3530 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  have h := convex_measure_eq_lem_7224 x y x y'
  simpa using h

private theorem zmod_eq_lem_526 {n : ℕ} (a c : ℕ → ℝ → ℝ≥0) (h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)) (s : ZMod p) :
    zmodDef_164 PolynomialRingsNs2078 n a c h_step_hyp_41600 h_zmod_hyp_8 (s : OnePoint (ZMod p)) =
      primeZmodDef_20 PolynomialRingsNs2078 n a (fun o => h_step_hyp_41600 o + (((s.val : ℕ) : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n c h_zmod_hyp_8 := by
  simp only [Int.cast_natCast]
  rfl

private theorem zmod_prop_lem_16 {n : ℕ} {I₀ : Finset CombinatoricsGraphNs16} {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} {h_eq_hyp_66 ϱ : ℝ}
    (hH : IsZmodZmodLePred8 PolynomialRingsNs2078 n I₀ ![h_step_hyp_41600, h_zmod_hyp_8] h_eq_hyp_66 ϱ) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (h_step_hyp_56770 : ∀ i μ, (a i μ : ℝ) ≤ ϱ) (h_step_hyp_37764 : ∀ i μ, (c i μ : ℝ) ≤ ϱ) (s : ZMod p) :
    ConvexMeasureNs1050 I₀ h_eq_hyp_66 (zmodDef_164 PolynomialRingsNs2078 n a c h_step_hyp_41600 h_zmod_hyp_8 (s : OnePoint (ZMod p))) := by
  have h := hH a c ha hc h_step_hyp_56770 h_step_hyp_37764 ((s.val : ℕ) : ℤ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [zmod_eq_lem_526]
  exact h

private theorem convex_measure_eq_lem_4300 {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : MeasurableStruct6 t lam e S k i₀ n om) :
    (fun i μ => IsConvexMeasureLtPred8 t lam e om n i μ - e.toNNReal) = convexMeasureDef_882 t lam e om n ∧
      (fun i μ => IsConvexMeasureLtPred34 t lam e om n i μ - e.toNNReal) = convexMeasureDef_290 t lam e om n := by
  obtain ⟨hu1, hu2, -, -⟩ := convex_measure_prop_lem_820 h
  obtain ⟨-, -, hx1, hx2⟩ := convex_measure_prop_lem_1036 h
  have he : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.polynomial_rings_lt_lem_40.le
  refine ⟨funext fun i => funext fun μ => ?_, funext fun i => funext fun μ => ?_⟩
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := convex_measure_lt_lem_294 h hμ i
        obtain ⟨h_step_hyp_58126, -, huX, -, -⟩ := hc hi
        have hpp := (CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 (convex_measure_prop_lem_416 h hμ) i hi).1
        apply NNReal.eq
        rw [NNReal.coe_sub_def, huX, h_step_hyp_58126, he, ← hpp]
        simp only [CoreArithmeticNs2462.mvpolyPolyDef_720]
        congr 1
        ring
      · have h1 : IsConvexMeasureLtPred8 t lam e om n i μ = 0 := by simp [IsConvexMeasureLtPred8, matrix_linear_le_lem_32, hμ]
        have h2 : convexMeasureDef_882 t lam e om n i μ = 0 := by simp [convexMeasureDef_882, matrix_linear_le_lem_32, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu1.2.2.2 i hi, hx1.2.2.2 i hi]
      simp
  · by_cases hi : i < n
    · by_cases hμ : 0 < μ
      · obtain ⟨-, -, hc, -⟩ := convex_measure_lt_lem_294 h hμ i
        obtain ⟨-, h_step_hyp_23250, -, h_le_hyp_5066, -⟩ := hc hi
        have hpp := (CoreArithmeticNs2462.core_arithmetic_eq_lem_16362 (convex_measure_prop_lem_416 h hμ) i hi).2
        apply NNReal.eq
        rw [NNReal.coe_sub_def, h_le_hyp_5066, h_step_hyp_23250, he, ← hpp]
        simp only [CoreArithmeticNs2462.mvpolyPolyDef_720]
        congr 1
        ring
      · have h1 : IsConvexMeasureLtPred34 t lam e om n i μ = 0 := by simp [IsConvexMeasureLtPred34, matrix_linear_le_lem_32, hμ]
        have h2 : convexMeasureDef_290 t lam e om n i μ = 0 := by simp [convexMeasureDef_290, matrix_linear_le_lem_32, hμ]
        rw [h1, h2, zero_tsub]
    · push Not at hi
      rw [hu2.2.2.2 i hi, hx2.2.2.2 i hi]
      simp

private theorem convex_measure_eq_of_zmod_lem_406 {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : MeasurableStruct6 t lam e S k i₀ n om)
    {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) (s : OnePoint (ZMod p)) :
    MatrixLinearNs370.core_arithmetic_prop_lem_2 W e.toNNReal (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s) =
      zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s := by
  obtain ⟨hu1, hu2, -, -⟩ := convex_measure_prop_lem_820 h
  have hc := sum_eq_lem_706 PolynomialRingsNs2078 hu1 hu2 e.toNNReal (matrix_linear_prop_of_zmod_lem_22 h_step_hyp_59994 s).1
  obtain ⟨hX, hY⟩ := convex_measure_eq_lem_4300 h
  rw [hX, hY] at hc
  exact hc

private theorem convex_measure_le_lem_3314 {M x η h_eq_hyp_66 : ℝ} (hM : 1 ≤ M) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hη : 0 ≤ η)
    (val_fld_4128 : 0 ≤ h_eq_hyp_66) (hxd : h_eq_hyp_66 + 2 * η ≤ x) :
    √(200 * M ^ 2 * x) + 9 * h_eq_hyp_66 + 6 * η ≤ 100 * M ^ 2 * √x := by
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hss : √x * √x = x := Real.mul_self_sqrt hx0
  have hxs : x ≤ √x := by nlinarith
  have prop_fld_1538 : 0 ≤ M := by linarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hR : √(200 * M ^ 2 * x) ≤ 15 * M * √x := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hx0]
    nlinarith [sq_nonneg M]
  have h1 : 15 * M * √x ≤ 15 * M ^ 2 * √x := by nlinarith
  have h2 : 9 * h_eq_hyp_66 + 6 * η ≤ 9 * (M ^ 2 * √x) := by nlinarith
  nlinarith

theorem combinatorics_graph_le_lem_3190 (hw : IsConvexMeasureIffPred8) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : MeasurableStruct6 t lam e S k i₀ n om) {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8))
    {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η h_eq_hyp_66 ϱ : ℝ} (T : ZmodStruct12 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e k om N' ε₁ δ)
    (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t)
    {v : ℤ} (hs : ((v : ZMod p) : OnePoint (ZMod p)) ∉ N') {I₀ : Finset CombinatoricsGraphNs16} {L L' : towerBound → ℤ}
    (MatrixLinearNs1644 : ConvexMeasureNs1686 W n v h_step_hyp_41600 h_zmod_hyp_8 I₀ L L' η) (hη : 0 ≤ η) (val_fld_4128 : 0 ≤ h_eq_hyp_66) (h_sum_le_hyp_80 : h_eq_hyp_66 + 2 * η + ε₁ ≤ 1)
    (hH : IsZmodZmodLePred8 PolynomialRingsNs2078 n I₀ ![h_step_hyp_41600, h_zmod_hyp_8] h_eq_hyp_66 ϱ) (h_lt_hyp_82 : S + n + 2 ≤ ϱ)
    {G : Subgroup convexMeasureDef_312} [Fintype G] (hG : ∀ g ∈ G, convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) (w : CurveReduction p W.M)
    (val_fld_2406 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) + 1 ≤ M)
    (hpr : dist (Lift.IsAbsMemPred4 G (absDef_484 (IsPrimeLePred116 I₀) (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • convexMeasureDef_424 W I₀))
        (absDef_484 (IsPrimeLePred116 I₀) (absDef_484 (IsPrimeLePred116 I₀) (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
          ((v : ZMod p) : OnePoint (ZMod p))) ⊞₂ e.toNNReal • convexMeasureDef_424 W I₀)) ≤ h_eq_hyp_66) :
    (zmodDef_384 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((primeZmodDef_20 PolynomialRingsNs2078 n om (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W L) +
      zmodDef_384 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
        ((primeZmodDef_20 PolynomialRingsNs2078 n om (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 W L')) / 2 ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((v : ZMod p) : OnePoint (ZMod p)))
          (t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p))) w -
        t * tensorLiouvilleDef_126 T.β.η w + t * norm_integral_eq_of_measurable_lem w * (100 * M ^ 2 * √(h_eq_hyp_66 + 2 * η + ε₁)) := by
  have matrix_linear_exists_lem_1318 : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ (by linarith)
  have he0 : (e.toNNReal : ℝ) = e := Real.coe_toNNReal _ h.polynomial_rings_lt_lem_40.le
  have hε₁ : 0 ≤ ε₁ := le_trans dist_nonneg (T.β.zmod_le_fld_6 OnePoint.infty)
  have hw0 : 0 ≤ norm_integral_eq_of_measurable_lem w := convex_measure_eq_zero_lem_728 w
  have h_le_hyp_10040 : 0 ≤ t * norm_integral_eq_of_measurable_lem w := mul_nonneg (by linarith) hw0
  have h_le_hyp_6070 : η ≤ 1 := by linarith
  have h_le_hyp_8978 : i₀ ≤ n := by
    have h_step_hyp_2120 : (0 : ℝ) < 1 / (2 * e) := one_div_pos.mpr (by linarith [h.polynomial_rings_lt_lem_40])
    have : (i₀ : ℝ) ≤ n := by linarith [h.prop_fld_2204]
    exact_mod_cast this
  have hom : ConvexMeasureNs1910 n om :=
    ⟨h.convex_measure_eq_lem_2594.1, h.convex_measure_eq_lem_2594.2.1, h.convex_measure_eq_lem_2594.2.2.1, fun m hm => h.convex_measure_eq_lem_2594.2.2.2 m (le_trans h_le_hyp_8978 hm)⟩
  have hθ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [he0]
    linarith [h.tot_deg_le_lem_36]
  have hcast : ((v + p : ℤ) : ZMod p) = (v : ZMod p) := by push_cast; simp
  have h_le_hyp_3258 : S + n ≤ ϱ := by linarith
  have h_le_hyp_520 : S + n + 2 ≤ ϱ := h_lt_hyp_82
  obtain ⟨hu1, hu2, -, -⟩ := convex_measure_prop_lem_820 h
  obtain ⟨-, -, hx1, hx2⟩ := convex_measure_prop_lem_1036 h
  obtain ⟨hA, hA', h_step_hyp_22994, h_step_hyp_2604⟩ := MatrixLinearNs1644.zmod_eq_lem_112 PolynomialRingsNs2078 hH hw h h_le_hyp_3258 h_step_hyp_59994
  obtain ⟨hB, hB'⟩ := MatrixLinearNs1644.zmod_eq_lem_582 PolynomialRingsNs2078 hw hom h_step_hyp_59994
  obtain ⟨hl, hl'⟩ := MatrixLinearNs1644.core_arithmetic_ne_zero_lem_216 PolynomialRingsNs2078 hw h h_step_hyp_59994
  obtain ⟨IsConvexMeasureExistsPred82, hZ'⟩ := MatrixLinearNs1644.convex_measure_lt_lem_274
  obtain ⟨hN, hN'⟩ := MatrixLinearNs1644.matrix_linear_le_lem_724
  have h_le_hyp_9538 := MatrixLinearNs1644.matrix_linear_le_of_log_zmod_lem PolynomialRingsNs2078 hw h h_step_hyp_59994 hM hn hnp hSM hη
  have core_arithmetic_eq_lem_23628 : 6 * η * M ^ 2 ≤ 6 * (h_eq_hyp_66 + 2 * η) * M ^ 2 := by
    have := sq_nonneg M
    nlinarith
  have h_step_hyp_27126 : ∀ s' : OnePoint (ZMod p), mass_2 p n (pS t lam e om n) + mass_2 p n (convexMeasureDef_518 t lam e om n) -
      6 * (h_eq_hyp_66 + 2 * η) * M ^ 2 ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') :=
    fun s' => le_trans (by linarith) (h_le_hyp_9538 s')
  have val_fld_1424 := zmod_eq_lem_272 h_step_hyp_41600 h_zmod_hyp_8 v
  have val_fld_2760 : ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p))
      (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) h_zmod_hyp_8 := by
    have := zmod_eq_lem_272 h_step_hyp_41600 h_zmod_hyp_8 (v + p)
    rwa [hcast] at this
  have h_step_hyp_28710 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs1644.IsMvpolyPolyEqPred104) ≤ M := by linarith
  have h_step_hyp_27650 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W MatrixLinearNs1644.zmodDef_16) ≤ M := by linarith
  have h_step_hyp_51150 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ≤ M := by linarith
  have h_mem_hyp_2894 : 0 ≤ h_eq_hyp_66 + 2 * η := by linarith
  rw [hB] at hA
  rw [hB'] at hA'
  have r1 := convex_measure_prop_of_log_zmod_lem_4 PolynomialRingsNs2078 hw h T hδ hM hn hnp hSM ht h_mem_hyp_2894 h_sum_le_hyp_80 hs val_fld_1424 (Z := MatrixLinearNs1644.IsMvpolyPolyEqPred104) IsConvexMeasureExistsPred82 hG w hA h_step_hyp_51150 h_step_hyp_28710
    h_step_hyp_27126 hθ
  have r2 := convex_measure_prop_of_log_zmod_lem_4 PolynomialRingsNs2078 hw h T hδ hM hn hnp hSM ht h_mem_hyp_2894 h_sum_le_hyp_80 hs val_fld_2760 (Z := MatrixLinearNs1644.zmodDef_16) hZ' hG w hA' h_step_hyp_51150
    h_step_hyp_27650 h_step_hyp_27126 hθ
  rw [hl] at r1
  rw [hl'] at r2
  have IsSumZmodLePred8 : ∀ (θ : ℝ≥0) (u u' : W.M.F), zmodDef_384 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u ≤
      zmodDef_384 I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w θ u' + t * norm_integral_eq_of_measurable_lem w * dist u u' := by
    intro θ u u'
    have := convex_measure_le_lem_1572 (I₀ := I₀) (G := G) (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal)
      (w := w) θ u u'
    rw [matrix_linear_exists_lem_1318] at this
    linarith
  have e1 := IsSumZmodLePred8 (1 / 2 + e.toNNReal)
    ((primeZmodDef_20 PolynomialRingsNs2078 n om (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W L)
    ((primeZmodDef_20 PolynomialRingsNs2078 n om (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 MatrixLinearNs1644.E₁ MatrixLinearNs1644.R))
  have d1 := (convex_measure_le_lem_3530 (primeZmodDef_20 PolynomialRingsNs2078 n om (fun o => h_step_hyp_41600 o + (v : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂
    primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8) _ _).trans MatrixLinearNs1644.sum_ne_zero_of_abs_lem
  rw [hB] at e1 d1
  have e2 := IsSumZmodLePred8 (1 / 2 + e.toNNReal)
    ((primeZmodDef_20 PolynomialRingsNs2078 n om (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W L')
    ((primeZmodDef_20 PolynomialRingsNs2078 n om (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8) ⊞₂
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun o => MatrixLinearNs1644.E₁ o + (p : ZMod (p ^ (n + 1))) * MatrixLinearNs1644.E₂ o) MatrixLinearNs1644.R'))
  have d2 := (convex_measure_le_lem_3530 (primeZmodDef_20 PolynomialRingsNs2078 n om (fun o => h_step_hyp_41600 o + ((v + p : ℤ) : ZMod (p ^ n)) * h_zmod_hyp_8 o) ⊞₂
    primeZmodDef_20 PolynomialRingsNs2078 n om h_zmod_hyp_8) _ _).trans MatrixLinearNs1644.mvpoly_poly_val_iff_lem_2
  rw [hB'] at e2 d2
  have m := convex_measure_le_lem_3496 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG h_step_hyp_22994 h_step_hyp_2604
    (1 / 2 + e.toNNReal)
  rw [MatrixLinearNs1644.zmod_eq_lem_784 PolynomialRingsNs2078 hw h h_step_hyp_59994, matrix_linear_exists_lem_1318] at m
  have f := IsSumZmodLePred8 (1 / 2 + e.toNNReal)
    (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (fun o => (MatrixLinearNs1644.E₁ o, h_zmod_hyp_8 o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)))
    (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀))
  have polynomial_rings_prop_lem_664 : dist (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (fun o => (MatrixLinearNs1644.E₁ o, h_zmod_hyp_8 o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)))
      (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p)) ⊞₂
      (1 / 2 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ≤ η := by
    refine (convex_measure_le_lem_3530 _ _ _).trans ?_
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    have := MatrixLinearNs1644.val_fld_1936
    push_cast
    linarith [dist_nonneg (x := IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (y := IsMvpolyPolyIdealEqZeroPred12 W (fun o => (MatrixLinearNs1644.E₁ o, h_zmod_hyp_8 o, MatrixLinearNs1644.R o, MatrixLinearNs1644.R' o)))]
  have hu0 := zmod_prop_lem_16 PolynomialRingsNs2078 hH hu1 hu2 (fun i μ => (computable_le_lem_8 h i μ).2.2.2.2.1.trans h_le_hyp_520)
    (fun i μ => (computable_le_lem_8 h i μ).2.2.2.2.2.1.trans h_le_hyp_520) (v : ZMod p)
  have hx0 := zmod_prop_lem_16 PolynomialRingsNs2078 hH hx1 hx2 (fun i μ => (computable_le_lem_8 h i μ).2.2.1.trans h_le_hyp_520)
    (fun i μ => (computable_le_lem_8 h i μ).2.2.2.1.trans h_le_hyp_520) (v : ZMod p)
  have hf := convex_measure_le_lem_4038 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hu0
    e.toNNReal
  rw [matrix_linear_exists_lem_1318] at hf
  have hIP : ConvexMeasureNs956 (zmodDef_164 PolynomialRingsNs2078 n (IsConvexMeasureLtPred8 t lam e om n) (IsConvexMeasureLtPred34 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((v : ZMod p) : OnePoint (ZMod p))) :=
    (CoreArithmeticNs2430.convex_measure_prop_of_zmod_lem_274 PolynomialRingsNs2078 hu1 hu2 h_step_hyp_59994 _).2.convex_measure_eq_lem_7594 h_step_hyp_59994.1
  have c := convex_measure_le_lem_950 (s := ((v : ZMod p) : OnePoint (ZMod p))) (t := t.toNNReal) (w := w) hG hIP hu0
    e.toNNReal (by rw [convex_measure_eq_of_zmod_lem_406 PolynomialRingsNs2078 h h_step_hyp_59994]; exact hx0) hpr
  rw [convex_measure_eq_of_zmod_lem_406 PolynomialRingsNs2078 h h_step_hyp_59994, matrix_linear_exists_lem_1318] at c
  have h_sum_hyp_8 := convex_measure_le_lem_3314 hM (by linarith : 0 ≤ h_eq_hyp_66 + 2 * η + ε₁) h_sum_le_hyp_80 hη val_fld_4128 (by linarith)
  have key : t * norm_integral_eq_of_measurable_lem w * √(200 * M ^ 2 * (h_eq_hyp_66 + 2 * η + ε₁)) + 9 * (t * norm_integral_eq_of_measurable_lem w * h_eq_hyp_66) + 6 * (t * norm_integral_eq_of_measurable_lem w * η) ≤
      t * norm_integral_eq_of_measurable_lem w * (100 * M ^ 2 * √(h_eq_hyp_66 + 2 * η + ε₁)) := by
    calc _ = t * norm_integral_eq_of_measurable_lem w * (√(200 * M ^ 2 * (h_eq_hyp_66 + 2 * η + ε₁)) + 9 * h_eq_hyp_66 + 6 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_sum_hyp_8 h_le_hyp_10040
  have h_deriv_hyp_4 := mul_le_mul_of_nonneg_left d1 h_le_hyp_10040
  have h_le_hyp_5908 := mul_le_mul_of_nonneg_left d2 h_le_hyp_10040
  have df' := mul_le_mul_of_nonneg_left polynomial_rings_prop_lem_664 h_le_hyp_10040
  linarith

end AnalyticZeroFree
