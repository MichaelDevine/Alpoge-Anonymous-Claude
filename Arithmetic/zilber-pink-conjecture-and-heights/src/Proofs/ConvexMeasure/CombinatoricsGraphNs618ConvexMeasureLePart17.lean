module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodPrimeLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart45
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart2
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ZmodEq1002
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe452
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExists
public import Proofs.MatrixLinear.CombinatoricsGraphNs104BijZmodEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.MatrixLinear.MatrixLinearNs370DigitsZmodZmodPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart86
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogEventually42

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.GeneralPosition
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {PolynomialRingsNs2078 : WittSubspaceNs1120 D} {n : ℕ}
  {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset CombinatoricsGraphNs16}
  {G : Subgroup convexMeasureDef_312} [Fintype G] {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J]
  {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ} {Lv : Λ → towerBound → ℤ} {ε₁ δ' δ M η h_eq_hyp_66 ζ ρ : ℝ}

namespace ConvexMeasureNs1112

theorem convex_measure_le_lem_2414 {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, f i ≤ B) :
    𝔼 i, f i ≤ B := by
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Finset.univ_nonempty.card_pos)]
  calc ∑ i, f i ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = B * (Finset.univ : Finset ι).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem abs_le_lem_464 {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) :
    |𝔼 i, f i| ≤ B := by
  refine abs_le.2 ⟨?_, convex_measure_le_lem_2414 f B fun i => (abs_le.1 (h i)).2⟩
  have := convex_measure_le_lem_2414 (fun i => -f i) B fun i => by have := (abs_le.1 (h i)).1; linarith
  rw [Finset.expect_neg_distrib] at this
  linarith

theorem abs_le_lem_96 (s : OnePoint (AlgClosureLoc6 p)) (z : W.M.F) (w : CurveReduction p W.M) : |ConvexMeasureNs1422.convex_measure_le_lem_46 s z w| ≤ norm_integral_eq_of_measurable_lem z * norm_integral_eq_of_measurable_lem w := by
  have a := ConvexMeasureNs1422.matrix_linear_le_lem_2242 w s z 0
  have b := ConvexMeasureNs1422.matrix_linear_le_lem_2242 w s 0 z
  have hz : dist z (0 : W.M.F) = norm_integral_eq_of_measurable_lem z := by
    rw [dist_comm]; simpa using convex_measure_le_lem_3588 (0 : W.M.F) z
  rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, sub_zero, hz] at a
  rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, zero_sub, dist_comm, hz] at b
  exact abs_le.2 ⟨by linarith, a⟩

variable (F : ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_eq_hyp_66 ζ ρ)
include F

theorem convex_measure_eq_lem_226 : ConvexMeasureNs1910 n om :=
  AnalyticZeroFree.Cone.ConvexMeasureNs838.convex_measure_exists_lem_366 F.hyps.convex_measure_eq_lem_2594 (by
    have h1 := F.hyps.prop_fld_2204
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.polynomial_rings_lt_lem_40; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith))

theorem convex_measure_le_of_zmod_lem_122 {b c : ℕ → ℝ → ℝ≥0} (hb : ConvexMeasureNs1910 n b) (hc : ConvexMeasureNs1910 n c)
    (h_step_hyp_38566 : ∀ i μ, (b i μ : ℝ) ≤ 4 * M) (h_eq_hyp_1426 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n b c h_step_hyp_41600 h_zmod_hyp_8 s) ≤ 6 * M ^ 2 :=
  convex_measure_le_of_log_zmod_lem_10 PolynomialRingsNs2078 F.hw F.hM F.hn F.hnp hb hc h_step_hyp_38566 h_eq_hyp_1426 (matrix_linear_prop_of_zmod_lem_22 F.deriv_norm_eventually_lem s).1

theorem convex_measure_le_lem_270 (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (convexMeasureDef_518 t lam e om n i μ : ℝ) ≤ 4 * M ∧
      (convexMeasureDef_882 t lam e om n i μ : ℝ) ≤ 4 * M ∧ (convexMeasureDef_290 t lam e om n i μ : ℝ) ≤ 4 * M := by
  have h := computable_le_lem_8 F.hyps i μ
  have h1 := F.hSM; have h2 := F.hn; have h3 := F.hM
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩

theorem convex_measure_le_lem_2240 : norm_integral_eq_of_measurable_lem (zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8) ≤ 6 * M ^ 2 := by
  have hb : ∀ i μ, (om i μ : ℝ) ≤ 4 * M := fun i μ => by
    have := F.hyps.matrix_linear_le_lem_2158 i μ; linarith [F.hSM, F.hM]
  exact convex_measure_le_of_log_zmod_lem_10 PolynomialRingsNs2078 F.hw F.hM F.hn F.hnp (convex_measure_eq_lem_226 F) (convex_measure_eq_lem_226 F) hb hb F.deriv_norm_eventually_lem

theorem convex_measure_eq_lem_2148 : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 W I₀) = norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) := by
  have h1 := (convex_measure_eq_lem_1878 (W := W) I₀).2
  have h2 := convex_measure_eq_lem_5852 (W := W) (CombinatoricsGraphNs104.convex_measure_eq_lem_7544 I₀)
  exact (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 (h1.trans h2.symm)

theorem matrix_linear_le_lem_580 (L : towerBound → ℤ) (hL : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W L) ≤ M) (g : convexMeasureDef_312) :
    norm_integral_eq_of_measurable_lem (t.toNNReal • ((zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • convexMeasureDef_424 W I₀))) ≤ 8 * t * M ^ 2 := by
  have matrix_linear_exists_lem_1318 : 0 ≤ t := F.hyps.convex_measure_le_lem_750.le
  rw [convex_measure_eq_lem_6884, Real.coe_toNNReal _ matrix_linear_exists_lem_1318]
  have h1 := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.convex_measure_le_lem_1508 (zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W L)
    ((1 / 2 + e.toNNReal) • (g • convexMeasureDef_424 W I₀))
  have h2 := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.convex_measure_le_lem_1508 (zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8) (IsMvpolyPolyIdealEqZeroPred12 W L)
  rw [convex_measure_eq_lem_6884, ConvexMeasureNs450.zmod_eq_lem_660, convex_measure_eq_lem_2148 F] at h1
  have h3 := convex_measure_le_lem_2240 F
  have h5 := F.val_fld_2406
  have hM := F.hM
  have hθ : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) ≤ 3 / 4 := by
    have := F.hyps.tot_deg_le_lem_36
    push_cast
    rw [Real.coe_toNNReal']
    have : max e 0 ≤ 1 / 4 := max_le this (by norm_num)
    linarith
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hT : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) := convex_measure_eq_zero_lem_728 _
  have mvpoly_poly_tot_deg_le_lem_206 : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ≤ M := by
    nlinarith
  have h_le_hyp_6800 : M ≤ M ^ 2 := by nlinarith
  have : norm_integral_eq_of_measurable_lem ((zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W L) ⊞₂
      (1 / 2 + e.toNNReal) • (g • convexMeasureDef_424 W I₀)) ≤ 8 * M ^ 2 := by linarith
  nlinarith

theorem convex_measure_le_lem_3396 : norm_integral_eq_of_measurable_lem F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.zmod_le_fld_6 ((0 : ZMod p) : OnePoint (ZMod p))
  have h1 := ConvexMeasureNs1422.convex_measure_eq_lem_4080 F.T.β.η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)))
  have h2 := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs24.combinatorics_graph_le_lem_1850
    (F.T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p))))
    (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 ((0 : ZMod p) : OnePoint (ZMod p)))
  have hst := convex_measure_prop_lem_1036 F.hyps
  have h3 := convex_measure_le_of_zmod_lem_122 F hst.1 hst.2.1 (fun i μ => (convex_measure_le_lem_270 F i μ).1) (fun i μ => (convex_measure_le_lem_270 F i μ).2.1)
    ((0 : ZMod p) : OnePoint (ZMod p))
  have hε : ε₁ ≤ 1 := by
    have := F.prop_fld_1328; have := F.hδ1; have := F.hη; have := F.val_fld_4128; linarith
  have hM := F.hM
  have h_le_hyp_6800 : 1 ≤ M ^ 2 := by nlinarith
  rw [h1] at h2
  linarith

theorem convex_measure_le_of_zmod_lem_34 (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s) ≤ 6 * t * M ^ 2 := by
  have matrix_linear_exists_lem_1318 : 0 ≤ t := F.hyps.convex_measure_le_lem_750.le
  have hst := convex_measure_prop_lem_1036 F.hyps
  have h := convex_measure_le_of_zmod_lem_122 F hst.2.2.1 hst.2.2.2 (fun i μ => (convex_measure_le_lem_270 F i μ).2.2.1)
    (fun i μ => (convex_measure_le_lem_270 F i μ).2.2.2) s
  rw [convex_measure_eq_lem_6884, Real.coe_toNNReal _ matrix_linear_exists_lem_1318]
  nlinarith

theorem abs_le_lem_1360 (s : OnePoint (AlgClosureLoc6 p)) (w : CurveReduction p W.M) :
    |zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η s w| ≤ 13 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w := by
  have matrix_linear_exists_lem_1318 : 0 ≤ t := F.hyps.convex_measure_le_lem_750.le
  unfold zmodDef_26
  have h1 := abs_le_lem_96 s (t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
    (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s)) w
  have h2 := convex_measure_le_of_zmod_lem_34 F (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s)
  have h3 := abs_le_lem_606 F.T.β.η w
  have h4 := convex_measure_le_lem_3396 F
  have hw := convex_measure_eq_zero_lem_728 w
  have h5 : norm_integral_eq_of_measurable_lem (t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
      (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s)) * norm_integral_eq_of_measurable_lem w ≤ 6 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w :=
    mul_le_mul_of_nonneg_right h2 hw
  have core_arithmetic_eq_lem_23628 : |t * tensorLiouvilleDef_126 F.T.β.η w| ≤ 7 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w := by
    rw [abs_mul, abs_of_nonneg matrix_linear_exists_lem_1318]
    calc t * |tensorLiouvilleDef_126 F.T.β.η w| ≤ t * (norm_integral_eq_of_measurable_lem F.T.β.η * norm_integral_eq_of_measurable_lem w) := mul_le_mul_of_nonneg_left h3 matrix_linear_exists_lem_1318
      _ ≤ t * (7 * M ^ 2 * norm_integral_eq_of_measurable_lem w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hw) matrix_linear_exists_lem_1318
      _ = 7 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w := by ring
  calc _ ≤ |ConvexMeasureNs1422.convex_measure_le_lem_46 s (t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
        (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s)) w| + |t * tensorLiouvilleDef_126 F.T.β.η w| := abs_sub _ _
    _ ≤ 13 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w := by linarith

end ConvexMeasureNs1112

open ConvexMeasureNs1112

theorem convex_measure_le_lem_1794 (F : ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_eq_hyp_66 ζ ρ) (θ : Θ × G) : norm_integral_eq_of_measurable_lem (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν) θ) ≤ 8 * t * M ^ 2 := by
  unfold zmodDef_300
  exact matrix_linear_le_lem_580 F _ (F.lifts.prop_fld_622 (ν θ.1)) _

theorem convex_measure_le_lem_1552 (F : ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_eq_hyp_66 ζ ρ) (s : OnePoint (AlgClosureLoc6 p)) (w w' : CurveReduction p W.M) :
    zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η s w - zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold zmodDef_26
  have matrix_linear_exists_lem_1318 : 0 ≤ t := F.hyps.convex_measure_le_lem_750.le
  have h1 := ConvexMeasureNs1422.convex_measure_le_lem_782 w w' s (t.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_882 t lam e om n) (convexMeasureDef_290 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8
    (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s))
  have h2 := convex_measure_le_of_zmod_lem_34 F (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s)
  have h3 := convex_measure_le_lem_66 F.T.β.η w' w
  have h4 := convex_measure_le_lem_3396 F
  have hd : 0 ≤ dist w w' := dist_nonneg
  rw [dist_comm] at h3
  have h5 := mul_le_mul_of_nonneg_right h2 hd
  have core_arithmetic_eq_lem_23628 : t * (norm_integral_eq_of_measurable_lem F.T.β.η * dist w w') ≤ t * (7 * M ^ 2 * dist w w') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hd) matrix_linear_exists_lem_1318
  have h7 : t * (tensorLiouvilleDef_126 F.T.β.η w' - tensorLiouvilleDef_126 F.T.β.η w) ≤ t * (norm_integral_eq_of_measurable_lem F.T.β.η * dist w w') :=
    mul_le_mul_of_nonneg_left h3 matrix_linear_exists_lem_1318
  nlinarith

open Classical in
theorem convex_measure_le_lem_546 (F : ZmodStruct52 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e S k i₀ om I₀ G N' ν a a' sl Lv ε₁ δ' δ M η h_eq_hyp_66 ζ ρ) (w : CurveReduction p W.M) (hw : norm_integral_eq_of_measurable_lem w ≤ k * (8 * t * M ^ 2)) (A' : Set (OnePoint (AlgClosureLoc6 p)))
    (hA' : A' ⊆ IsAbsZmodPrimeExistsPred p N') :
    (𝔼 θ : Θ × G, if primeDef_26 p (sl ∘ ν) G θ ∈ A' then
        ConvexMeasureNs1422.convex_measure_le_lem_46 (primeDef_26 p (sl ∘ ν) G θ) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν) θ) w -
          zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η (primeDef_26 p (sl ∘ ν) G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have matrix_linear_exists_lem_1318 : 0 ≤ t := F.hyps.convex_measure_le_lem_750.le
  have hM := F.hM
  have hwn := convex_measure_eq_zero_lem_728 w
  haveI := F.lifts.val_fld_4728
  set f : Λ → ℝ := fun l => if linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((((sl l : ℤ) : ZMod p)) : OnePoint (ZMod p)) ∈ A' then
      zmodDef_384 I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (Lv l)) -
        zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      else 0 with hf
  have h_eq_hyp_8354 : (𝔼 θ : Θ × G, if primeDef_26 p (sl ∘ ν) G θ ∈ A' then
        ConvexMeasureNs1422.convex_measure_le_lem_46 (primeDef_26 p (sl ∘ ν) G θ) (zmodDef_300 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 t e I₀ G (Lv ∘ ν) θ) w -
          zmodDef_26 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e om F.T.β.η (primeDef_26 p (sl ∘ ν) G θ) w else 0) =
      𝔼 x : Θ, f (ν x) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [hf, primeDef_26, zmodDef_300, zmodDef_384, Function.comp]
    by_cases h : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((((sl (ν x) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∈ A'
    · simp only [h, ↓reduceIte]
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    · simp [h]
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ l, |f l| ≤ 21 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w := by
    intro l
    simp only [hf]
    split_ifs
    · have h1 : |zmodDef_384 I₀ G (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (zmodZmodDef_212 PolynomialRingsNs2078 n om h_step_hyp_41600 h_zmod_hyp_8 ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (Lv l))| ≤ 8 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w := by
        unfold zmodDef_384
        refine abs_le_lem_464 _ _ fun g => (abs_le_lem_96 _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (matrix_linear_le_lem_580 F _ (F.lifts.prop_fld_622 l) _) hwn
      have h2 := abs_le_lem_1360 F (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (((sl l : ℤ) : ZMod p) : OnePoint (ZMod p))) w
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 21 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w := by linarith
    · simp only [abs_zero]; positivity
  have h_step_hyp_28838 := F.lifts.law f _ supp_coeff_le_of_mvpoly_poly_lem_80
  have hsq : √(h_eq_hyp_66 + 2 * η + ε₁) ≤ δ := by
    calc √(h_eq_hyp_66 + 2 * η + ε₁) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt F.prop_fld_1328
      _ = δ := Real.sqrt_sq F.prop_fld_1244
  have h_step_hyp_18170 : ∀ j : J, (f (a j) + f (a' j)) / 2 ≤ t * norm_integral_eq_of_measurable_lem w * (100 * M ^ 2 * δ) := by
    intro j
    have polynomial_rings_eq_lem_148 : ((((sl (a' j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) =
        ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) := by
      rw [F.lifts.statement_type_bridge j]
    simp only [hf, polynomial_rings_eq_lem_148]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hvc : (((sl (a j) : ℤ)) : ZMod p) = c := by
        have := (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective hc
        exact_mod_cast this
      have hs : ((((sl (a j) : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∉ IsZmodPrimeLePred N' := by
        intro hm
        simp only [IsZmodPrimeLePred, Finset.mem_image] at hm
        obtain ⟨c', hc', he⟩ := hm
        have : c' = (((sl (a j) : ℤ)) : ZMod p) := by exact_mod_cast he
        exact hcb (hvc ▸ this ▸ hc')
      have MatrixLinearNs1644 := (F.lifts.edge j).some
      have hnl := combinatorics_graph_le_lem_3190 PolynomialRingsNs2078 F.hw F.hyps F.deriv_norm_eventually_lem F.T F.prop_fld_1140 F.hM F.hn F.hnp F.hSM F.ht hs MatrixLinearNs1644 F.hη F.val_fld_4128
        (by linarith [F.prop_fld_1328, F.hδ1]) F.hH le_rfl F.hG w F.val_fld_2406 (F.hpr _)
      rw [zmod_eq_lem_350 PolynomialRingsNs2078 F.deriv_norm_eventually_lem (convex_measure_eq_lem_226 F), zmod_eq_lem_350 PolynomialRingsNs2078 F.deriv_norm_eventually_lem (convex_measure_eq_lem_226 F)] at hnl
      have hb : t * norm_integral_eq_of_measurable_lem w * (100 * M ^ 2 * √(h_eq_hyp_66 + 2 * η + ε₁)) ≤ t * norm_integral_eq_of_measurable_lem w * (100 * M ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      simp only [zmodDef_26, ConvexMeasureFrameNs.zmod_mem_lem_34]
      simp only [zmodZmodDef_212] at hnl ⊢
      linarith
    · simp only [add_zero, zero_div]
      have := F.prop_fld_1244
      positivity
  have hj := convex_measure_le_lem_2414 _ _ h_step_hyp_18170
  have hX : t * norm_integral_eq_of_measurable_lem w ≤ 8 * t * lam * M ^ 2 := by
    rw [F.hyps.log_abs_sum_mem_lem_4]
    calc t * norm_integral_eq_of_measurable_lem w ≤ t * (k * (8 * t * M ^ 2)) := mul_le_mul_of_nonneg_left hw matrix_linear_exists_lem_1318
      _ = 8 * t * (k * t) * M ^ 2 := by ring
  have val_fld_4140 : 0 ≤ lam := by rw [F.hyps.log_abs_sum_mem_lem_4]; positivity
  have prop_fld_1244 := F.prop_fld_1244
  have prop_fld_972 := F.prop_fld_972
  have hA : 0 ≤ 100 * M ^ 2 * δ := by positivity
  have hB : 0 ≤ 21 * M ^ 2 * ζ := by positivity
  have h1 : t * norm_integral_eq_of_measurable_lem w * (100 * M ^ 2 * δ) ≤ 8 * t * lam * M ^ 2 * (100 * M ^ 2 * δ) :=
    mul_le_mul_of_nonneg_right hX hA
  have h2 : 21 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w * ζ ≤ 8 * t * lam * M ^ 2 * (21 * M ^ 2 * ζ) := by
    calc 21 * t * M ^ 2 * norm_integral_eq_of_measurable_lem w * ζ = t * norm_integral_eq_of_measurable_lem w * (21 * M ^ 2 * ζ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hX hB
  have h3 : 0 ≤ t * lam * M ^ 4 * δ := by positivity
  have h4 : 0 ≤ t * lam * M ^ 4 * ζ := by positivity
  rw [h_eq_hyp_8354]
  nlinarith

end AnalyticZeroFree.Field.Quantitative.GeneralPosition
