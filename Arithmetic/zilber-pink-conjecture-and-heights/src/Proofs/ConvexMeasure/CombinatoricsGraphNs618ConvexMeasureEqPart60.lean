module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeSumExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod260
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogLe452
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SubmoduleLe94
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureDvd
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod206
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart22
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618DerivNormEventually
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLe250
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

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

theorem convex_measure_eq_lem_1868 (x y : W.M.F) :
    ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (x ⊞₂ y) = ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) x ⊞₂ ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) y := by
  have hiso : Isometry (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) : W.M.F → CurveReduction p W.M) := by
    refine Isometry.of_dist_eq fun a b => ?_
    have h1 := abs_le_lem_16 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) a) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) b)
    have h2 := abs_le_lem_16 a b
    rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, ConvexMeasureNs1422.convex_measure_eq_lem_4082, ConvexMeasureNs1422.convex_measure_eq_lem_4082, ConvexMeasureNs1422.convex_measure_eq_lem_4082] at h1
    rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266] at h2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)
  exact convex_measure_eq_lem_1658 hiso.lipschitz (fun a z => ConvexMeasureNs1422.convex_measure_eq_zero_lem_714 z a) (hiso.dist_eq x y)

theorem convex_measure_le_lem_1508 (x y : W.M.F) : norm_integral_eq_of_measurable_lem (x ⊞₂ y) ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem y := by
  have h := convex_measure_eq_lem_7224 x y 0 0
  rw [convex_measure_eq_lem_2852] at h
  exact h

theorem convex_measure_le_lem_2734 {R P ε₁ η θ δ M : ℝ} (h_le_hyp_668 : R ^ 2 = P) (h_step_hyp_14068 : 0 ≤ R) (hR : R ≤ 12 * M ^ 2) (hε0 : 0 ≤ ε₁)
    (hη : 0 ≤ η) (h_sum_le_hyp_80 : η + ε₁ ≤ 1) (h_ne_zero_hyp_2022 : 0 ≤ θ) (h_le_hyp_10488 : θ ≤ 1) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) :
    (R + ε₁) ^ 2 - P + 2 * (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ +
      2 * η * (R + ε₁)) ≤ 200 * M ^ 2 * (η + ε₁) := by
  have prop_fld_1538 : 0 ≤ M := by linarith
  have prop_fld_734 : ε₁ ≤ 1 := by linarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have h_le_hyp_6800 : M ≤ M ^ 2 := by nlinarith
  have linear_recurrence_eq_lem_486 : R * ε₁ ≤ 12 * M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hR hε0
  have linear_recurrence_eq_lem_500 : η * R ≤ η * (12 * M ^ 2) := mul_le_mul_of_nonneg_left hR hη
  have linear_recurrence_eq_lem_320 : ε₁ * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right (by linarith) hε0
  have val_fld_6520 : θ * δ ≤ θ * ε₁ := mul_le_mul_of_nonneg_left hδ h_ne_zero_hyp_2022
  have val_fld_6444 : θ * ε₁ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right h_le_hyp_10488 hε0
  have linear_recurrence_eq_lem_372 : θ * (η * M ^ 2) ≤ 1 * (η * M ^ 2) := mul_le_mul_of_nonneg_right h_le_hyp_10488 (mul_nonneg hη (sq_nonneg M))
  have core_arithmetic_le_of_matrix_zmod_lem : θ * (M * ε₁) ≤ 1 * (M * ε₁) := mul_le_mul_of_nonneg_right h_le_hyp_10488 (mul_nonneg prop_fld_1538 hε0)
  have core_arithmetic_eq_lem_21820 : M * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right h_le_hyp_6800 hε0
  have core_arithmetic_eq_lem_17608 : η * ε₁ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hη
  have core_arithmetic_eq_lem_2572 : 1 * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hM2 hε0
  have core_arithmetic_eq_lem_3886 : 1 * η ≤ M ^ 2 * η := mul_le_mul_of_nonneg_right hM2 hη
  linarith

theorem convex_measure_le_lem_734 {t d b c c' P R ε E B : ℝ} (ht : 0 ≤ t) (h1 : d ^ 2 ≤ P) (h2 : b ^ 2 ≤ (R + ε) ^ 2)
    (h3 : t * (P - E) ≤ c' - c) (h4 : (R + ε) ^ 2 - P + 2 * E ≤ B) :
    (t * d) ^ 2 + (t * b) ^ 2 - 2 * (t * c' - t * c) ≤ t ^ 2 * B := by
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have r1 := mul_le_mul_of_nonneg_left h1 t2
  have r2 := mul_le_mul_of_nonneg_left h2 t2
  have matrix_linear_le_lem_238 := mul_le_mul_of_nonneg_left h3 ht
  have matrix_linear_le_lem_1950 := mul_le_mul_of_nonneg_left h4 t2
  nlinarith

theorem convex_measure_le_of_zmod_lem_2 {n : ℕ} {E₁ E₂ : towerBound → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {ε δ : ℝ}
    (β : IsPrimeSumExistsPred8 PolynomialRingsNs2078 n E₁ E₂ A C ε δ) (I₀ : Finset CombinatoricsGraphNs16) (g : convexMeasureDef_312) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) :
    -mass_2 p n A - mass_2 p n C - δ ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (g • convexMeasureDef_424 W I₀)) β.η := by
  obtain ⟨B, u, -, hu, hg⟩ := convex_measure_exists_lem_346 (W := W) (I₀ := I₀) (g := g) IsConvexMeasureExistsPred82
  rw [hg, convex_measure_eq_lem_1868, convex_measure_eq_lem_500]
  have h1 := convex_measure_le_lem_3684 β.η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) u) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (B.mvpoly_poly_eq_lem_14 W))
  have h2 := β.pos u hu
  have h3 := β.neg B
  rw [convex_measure_eq_lem_500] at h2 h3
  linarith

theorem convex_measure_prop_of_log_zmod_lem_4 (hw : IsConvexMeasureIffPred8) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : MeasurableStruct6 t lam e S k i₀ n om) {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : ZmodStruct12 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (h_sum_le_hyp_80 : η + ε₁ ≤ 1)
    {s : OnePoint (ZMod p)} (hs : s ∉ N') {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 s L L')
    {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8) Z))
    {I₀ : Finset CombinatoricsGraphNs16} {G : Subgroup convexMeasureDef_312} [Fintype G] (hG : ∀ g ∈ G, convex_measure_eq_lem_1760 g (IsPrimeLePred116 I₀) = IsPrimeLePred116 I₀) (w : CurveReduction p W.M)
    (hz : ConvexMeasureNs1050 I₀ η ((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z))
    (val_fld_2406 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) ≤ M) (h_step_hyp_45158 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W Z) ≤ M)
    (h_le_hyp_9538 : ∀ s' : OnePoint (ZMod p), mass_2 p n (pS t lam e om n) + mass_2 p n (convexMeasureDef_518 t lam e om n) - 6 * η * M ^ 2 ≤
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s')) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    zmodDef_384 I₀ G s t.toNNReal w θ ((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ≤
      zmodDef_384 I₀ G s t.toNNReal w θ
          ((primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) -
        t * tensorLiouvilleDef_126 T.β.η w + t * norm_integral_eq_of_measurable_lem w * √(200 * M ^ 2 * (η + ε₁)) := by
  classical
  obtain ⟨hE, h_step_hyp_21332, h_step_hyp_5958⟩ := convex_measure_iff_lem_102.1 IsConvexMeasureExistsPred82
  have h_finrank_le_hyp_46 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L') := ConvexMeasureNs1348.ConvexMeasureNs2250.deriv_norm_eventually_lem hF hE
  obtain ⟨hL₁, hL₂, h_step_hyp_26126⟩ := convex_measure_iff_lem_102.1 h_finrank_le_hyp_46
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have h_eq_hyp_1834 : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t matrix_linear_exists_lem_1318
  have prop_fld_1538 : 0 ≤ M := by linarith
  have h_ne_zero_hyp_2022 : (0 : ℝ) ≤ θ := θ.2
  have h_le_hyp_10488 : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hε0 : 0 ≤ ε₁ := dist_nonneg.trans (T.β.zmod_le_fld_6 s)
  have hi₀ : i₀ ≤ n := by
    have h1 := h.prop_fld_2204
    have h2 : (0 : ℝ) ≤ 1 / (2 * e) := by have := h.polynomial_rings_lt_lem_40; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hom : ConvexMeasureNs1910 n om :=
    ⟨h.convex_measure_eq_lem_2594.1, h.convex_measure_eq_lem_2594.2.1, h.convex_measure_eq_lem_2594.2.2.1, fun m hm => h.convex_measure_eq_lem_2594.2.2.2 m (hi₀.trans hm)⟩
  obtain ⟨-, -, h_step_hyp_32656, haN⟩ := convex_measure_prop_lem_196 h
  have h_mem_hyp_1054 := (convex_measure_prop_lem_820 h).2.2.1
  obtain ⟨hpS, h_mem_hyp_2486, -, -⟩ := convex_measure_prop_lem_1036 h
  have hqp : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, convexMeasureDef_518 t lam e om n m μ ≤ pS t lam e om n m μ ∧
      pS t lam e om n (m + 1) μ ≤ convexMeasureDef_518 t lam e om n m μ := fun m μ hμ =>
    (abs_lt_lem_508 h m (ConvexMeasureNs1652.abs_le_lem_250 hμ)).1
  have hca : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, om m μ ≤ wittSubspaceDef_610 om n m μ := fun m μ _ => by
    unfold wittSubspaceDef_610
    split_ifs with hm
    · exact le_self_add
    · simp [hom.2.2.2 m (not_lt.1 hm)]
  have h_step_hyp_38566 : ∀ i μ, (wittSubspaceDef_610 om n i μ : ℝ) ≤ 4 * M ∧ (om i μ : ℝ) ≤ 4 * M ∧
      (coreArithmeticDef_1432 t lam e om n i μ : ℝ) ≤ 4 * M ∧ (absDef_26 t lam e om n i μ : ℝ) ≤ 4 * M := by
    intro i μ
    have hb := computable_le_lem_8 h i μ
    have ho := h.matrix_linear_le_lem_2158 i μ
    have hB : S + n + 2 ≤ 4 * M := by linarith
    refine ⟨?_, by linarith, ?_, hb.2.2.2.2.2.2.2.1.trans hB⟩
    · unfold wittSubspaceDef_610
      split_ifs
      · push_cast; linarith
      · simp; linarith
    · unfold coreArithmeticDef_1432
      split_ifs
      · exact hb.2.2.2.2.2.2.1.trans hB
      · simp; linarith
  have hny : norm_integral_eq_of_measurable_lem (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ≤ 6 * M ^ 2 :=
    convex_measure_le_of_log_zmod_lem_10 PolynomialRingsNs2078 hw hM hn hnp h_step_hyp_32656 hom (fun i μ => (h_step_hyp_38566 i μ).1) (fun i μ => (h_step_hyp_38566 i μ).2.1) h_finrank_le_hyp_46
  have h_step_hyp_10584 : norm_integral_eq_of_measurable_lem (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ≤ 6 * M ^ 2 :=
    convex_measure_le_of_log_zmod_lem_10 PolynomialRingsNs2078 hw hM hn hnp haN h_mem_hyp_1054 (fun i μ => (h_step_hyp_38566 i μ).2.2.1) (fun i μ => (h_step_hyp_38566 i μ).2.2.2) h_finrank_le_hyp_46
  have h_step_hyp_52888 : ∀ {a : ℕ → ℝ → ℝ≥0}, ConvexMeasureNs1910 n a → ConvexMeasureConeNs2 L (primeZmodDef_20 PolynomialRingsNs2078 n a L) := fun ha =>
    ((PolynomialRingsNs2078.abs_prop_lem_10 hL₁).2 _ (abs_mem_lem_258 PolynomialRingsNs2078 ha)).2
  have h_step_hyp_8442 : ∀ {a : ℕ → ℝ → ℝ≥0}, ConvexMeasureNs1910 n a → ConvexMeasureConeNs2 L' (primeZmodDef_20 PolynomialRingsNs2078 n a L') := fun ha =>
    ((PolynomialRingsNs2078.abs_prop_lem_10 hL₂).2 _ (abs_mem_lem_258 PolynomialRingsNs2078 ha)).2
  have hsum : ConvexMeasureConeNs14 (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L) := by
    rw [← convex_measure_eq_lem_6886 PolynomialRingsNs2078 h_step_hyp_32656 haN hL₁]
    exact (convex_measure_eq_lem_180 PolynomialRingsNs2078 (ConvexMeasureNs794.convex_measure_eq_lem_1962 h_step_hyp_32656 haN)).coreArithmeticDef_824 _ hL₁
  obtain ⟨hd, -, -⟩ := convex_measure_eq_lem_7626 h_step_hyp_26126 ((convex_measure_eq_lem_180 PolynomialRingsNs2078 h_step_hyp_32656).coreArithmeticDef_824 _ hL₁) ((convex_measure_eq_lem_180 PolynomialRingsNs2078 haN).coreArithmeticDef_824 _ hL₁) hsum
    (h_step_hyp_52888 h_step_hyp_32656) (h_step_hyp_52888 haN) (h_step_hyp_8442 hom) (h_step_hyp_8442 h_mem_hyp_1054)
  have hdc : ∀ {a b : ℕ → ℝ → ℝ≥0}, ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n b → finrankSubmoduleLogDef p n a b = finrankSubmoduleLogDef p n b a := fun ha hb => by
    rw [← convex_measure_eq_lem_4504 PolynomialRingsNs2078 ha hb hL₁, ← convex_measure_eq_lem_4504 PolynomialRingsNs2078 hb ha hL₁, dist_comm]
  obtain ⟨h_mem_hyp_3566, hp2, norm_le_lem_540⟩ := ConvexMeasureNs444.convex_measure_eq_lem_4730 (p := p) hw h
  have hD : dist (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ^ 2 = (matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) + matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n)) := by
    rw [hd, convex_measure_eq_lem_4504 PolynomialRingsNs2078 h_step_hyp_32656 haN hL₁, convex_measure_eq_lem_4504 PolynomialRingsNs2078 hom h_mem_hyp_1054 hL₂, hp2, norm_le_lem_540, hdc h_mem_hyp_1054 hom, hdc haN h_step_hyp_32656]
    ring
  obtain ⟨s', hs'⟩ : ∃ v : OnePoint (ZMod p), v ≠ s := by
    by_cases core_arithmetic_eq_lem_15176 : s = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [core_arithmetic_eq_lem_15176]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, fun h => core_arithmetic_eq_lem_15176 h.symm⟩
  have log_height_finrank_le_lem_62 : linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s ≠ linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s' := fun h =>
    hs' ((linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective h).symm
  have hX2 : norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') ^ 2 = (matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) + matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n)) := by
    rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_of_zmod_lem_580 PolynomialRingsNs2078 hpS hpS h_mem_hyp_2486 h_mem_hyp_2486 (fun m μ hμ => (hqp m μ hμ).1) (fun m μ hμ => (hqp m μ hμ).1) hE s']
  have hR : norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') ≤ 12 * M ^ 2 := by
    have h1 : dist (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ≤ norm_integral_eq_of_measurable_lem (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') + norm_integral_eq_of_measurable_lem (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') := by
      have h0 := dist_triangle (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') 0 (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L')
      rw [dist_comm (0 : W.M.F)] at h0
      exact h0
    have h2 : norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') = dist (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') :=
      (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) dist_nonneg two_ne_zero).1 (hX2.trans hD.symm)
    linarith
  have h_fin_place_prod_eq_hyp_2 : ConvexMeasureConeNs14 (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') := CoreArithmeticNs2430.convex_measure_prop_of_zmod_lem_274 PolynomialRingsNs2078 hpS h_mem_hyp_2486 hE s'
  have hYX : tensorLiouvilleDef_126 (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') = mvpolyPolyCoeffDef_50 p t lam e om n (wittSubspaceDef_610 om n) om := by
    rw [sum_eq_of_zmod_lem_22 PolynomialRingsNs2078 h_step_hyp_32656 hom hpS h_mem_hyp_2486 hca hqp hE hF hs']
    unfold mvpolyPolyCoeffDef_50
    have e2 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (wittSubspaceDef_610 om n m ⊓ om m))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (pS t lam e om n m - convexMeasureDef_518 t lam e om n m)) =
        ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (om i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_174 t lam e om n i)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 : wittSubspaceDef_610 om n m ⊓ om m = om m := by
        funext μ
        simp only [Pi.inf_apply, wittSubspaceDef_610, if_pos (Finset.mem_range.1 hm)]
        exact inf_eq_right.2 le_self_add
      rw [h1]
      rfl
    rw [e2]
    rfl
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 L (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8) ∧ IsConvexMeasureEqPred184 L' (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8) := by
    rcases id hF with ⟨g, -, hL, hL', -⟩
    refine ⟨fun ω ω' hω => ?_, fun ω ω' hω => ?_⟩ <;>
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hω
      simp only [hL, hL', matrix_linear_prop_of_mvpoly_poly_lem_16, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2]
  have h_step_hyp_20210 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8) (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') :=
    (closed_abs_eq_lem_2 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)).1.box _ (ConvexMeasureConeNs2.mono (h_step_hyp_52888 h_step_hyp_32656) h_eq_hyp_9734.1) _ (ConvexMeasureConeNs2.mono (h_step_hyp_8442 hom) h_eq_hyp_9734.2)
  have h_step_hyp_42442 : tensorLiouvilleDef_126 ((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') = tensorLiouvilleDef_126 (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') := by
    have h0 := (convex_measure_eq_lem_7626 h_step_hyp_5958.symm (convex_measure_eq_lem_3042 h_step_hyp_21332.1) CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170
      (by rw [convex_measure_eq_lem_2852]; exact convex_measure_eq_lem_3042 h_step_hyp_21332.1) (convex_measure_eq_lem_6708 h_step_hyp_21332.1) ((closed_abs_eq_lem_2 Z).1.zero) h_step_hyp_20210 h_fin_place_prod_eq_hyp_2.2).2.1
    rw [convex_measure_eq_zero_lem_128, zero_add, convex_measure_eq_lem_2438] at h0
    rw [convex_measure_eq_lem_5090 (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') (IsMvpolyPolyIdealEqZeroPred12 W Z), h0]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ g : G, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) T.β.η - T.β.η.matrix_linear_le_lem_12 ≤ t * (mvpolyPolyCoeffDef_50 p t lam e om n (wittSubspaceDef_610 om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((mass_2 p n (pS t lam e om n) + mass_2 p n (convexMeasureDef_518 t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') + ε₁)) := by
    intro g
    have h2 := convex_measure_le_lem_668 p log_height_finrank_le_lem_62 (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) 0 T.β.convex_measure_eq_lem_2858
    rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, convex_measure_eq_lem_2852, add_zero] at h2
    have h3 := ConvexMeasureNs1422.convex_measure_le_lem_186 T.β.η (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)))) (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')
    rw [ConvexMeasureNs1422.convex_measure_eq_lem_5472, convex_measure_eq_lem_500 (T.β.η.convex_measure_eq_lem_120 _), convex_measure_eq_lem_1146, h_eq_hyp_1834] at h3
    have h4 := convex_measure_le_lem_812 (hG g g.2) hz θ (y := (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')))
    have hfX : dist (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') ≤ ε₁ := T.β.zmod_le_fld_6 s'
    have h5 := (abs_le.1 (abs_le_lem_896 ((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s'))).2
    have core_arithmetic_eq_lem_23628 := (abs_le.1 (abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s'))).1
    have hnz : norm_integral_eq_of_measurable_lem ((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ≤ 6 * M ^ 2 + M := (convex_measure_le_lem_1508 _ _).trans (by linarith)
    have submodule_le_lem_172 : norm_integral_eq_of_measurable_lem (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) ≤ dist (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') + norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') := dist_triangle _ _ _
    have e1 : norm_integral_eq_of_measurable_lem ((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) * dist (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') ≤ (6 * M ^ 2 + M) * ε₁ :=
      mul_le_mul hnz hfX dist_nonneg (by positivity)
    have e2 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) * dist (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') ≤ M * ε₁ := mul_le_mul val_fld_2406 hfX dist_nonneg prop_fld_1538
    have matrix_linear_eq_lem_9940 := h_le_hyp_9538 s'
    rw [h_step_hyp_42442, hYX] at h5
    have matrix_linear_eq_lem_662 : tensorLiouvilleDef_126 (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)) (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) ≤ (mvpolyPolyCoeffDef_50 p t lam e om n (wittSubspaceDef_610 om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((mass_2 p n (pS t lam e om n) + mass_2 p n (convexMeasureDef_518 t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') + ε₁)) := by
      have m1 := mul_le_mul_of_nonneg_left
        (show (mass_2 p n (pS t lam e om n) + mass_2 p n (convexMeasureDef_518 t lam e om n)) - 6 * η * M ^ 2 - M * ε₁ ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I₀)) (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) by linarith) h_ne_zero_hyp_2022
      have log_sum_prod_exists_lem := mul_le_mul_of_nonneg_left (show norm_integral_eq_of_measurable_lem (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) ≤ norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') + ε₁ by linarith)
        (show (0 : ℝ) ≤ 2 * η by linarith)
      linarith
    have abelian_heights_eq_lem_2914 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662 matrix_linear_exists_lem_1318
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ g : G, t * (mvpolyPolyCoeffDef_50 p t lam e om n (coreArithmeticDef_1432 t lam e om n) (absDef_26 t lam e om n) - ε₁) + t * θ * (-mass_2 p n (pS t lam e om n) - mass_2 p n (convexMeasureDef_518 t lam e om n) - δ) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) T.β.η - T.β.η.matrix_linear_le_lem_12 := by
    intro g
    have hr := T.convex_measure_eq_lem_4730 s hs L L' hF
    simp only [ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_singleton] at hr
    rw [convex_measure_eq_lem_5054, convex_measure_eq_lem_5054]
    have c1 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 T.β.η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z)
      (t.toNNReal • (θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)))
    have c2 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 T.β.η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L')) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z)
    have h_step_hyp_57490 : 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W Z)) T.β.η := by
      rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, convex_measure_eq_lem_1146]
      exact mul_nonneg (NNReal.coe_nonneg _) (T.β.pos _ (ConvexMeasureConeNs2.convex_measure_eq_lem_7594 (convex_measure_eq_lem_6708 h_step_hyp_21332.1) h_step_hyp_21332.1))
    have hng : tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (t.toNNReal • (θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)))) T.β.η =
        t * θ * tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)) T.β.η := by
      rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, h_eq_hyp_1834]
      ring
    have hn := convex_measure_le_of_zmod_lem_2 PolynomialRingsNs2078 T.β I₀ (g : convexMeasureDef_312) h_step_hyp_21332.1
    have hn' := mul_le_mul_of_nonneg_left hn (mul_nonneg matrix_linear_exists_lem_1318 h_ne_zero_hyp_2022)
    linarith
  have core_arithmetic_exists_lem_1208 := convex_measure_le_lem_2734 hX2 (convex_measure_eq_zero_lem_728 _) hR hε0 hη h_sum_le_hyp_80 h_ne_zero_hyp_2022 h_le_hyp_10488 hδ hM
  have hgb : ∀ g : G, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) w ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) w +
        (-(t * tensorLiouvilleDef_126 T.β.η w) + t * norm_integral_eq_of_measurable_lem w * √(200 * M ^ 2 * (η + ε₁))) := by
    intro g
    have hu := mvpoly_poly_ideal_exists_lem_42 g
    have hl := polynomial_rings_le_of_mvpoly_poly_lem_152 g
    have core_arithmetic_eq_of_has_deriv_lem_2 := ConvexMeasureNs1422.convex_measure_le_lem_2010 (t.toNNReal • T.β.η) w (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)))
      (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)))
    rw [ConvexMeasureNs1422.convex_measure_lt_lem_58, ConvexMeasureNs1422.convex_measure_lt_lem_58, convex_measure_eq_lem_1146, convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_eq_zero_lem, h_eq_hyp_1834] at core_arithmetic_eq_of_has_deriv_lem_2
    have h_diff_on_diff_hyp_6 : dist (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)) (((primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)) ≤ dist (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') := by
      have a1 := convex_measure_eq_lem_7224 ((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) (θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)) ((primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) (θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))
      have a2 := convex_measure_eq_lem_7224 (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') (IsMvpolyPolyIdealEqZeroPred12 W Z) (primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') (IsMvpolyPolyIdealEqZeroPred12 W Z)
      rw [dist_self, add_zero] at a1 a2
      exact a1.trans a2
    have hnb : norm_integral_eq_of_measurable_lem T.β.η ≤ norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') + ε₁ := by
      have mvpoly_poly_eq_lem_1986 := ConvexMeasureNs1422.convex_measure_le_lem_186 T.β.η T.β.η (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')
      rw [convex_measure_eq_zero_lem_266, convex_measure_eq_zero_lem_266] at mvpoly_poly_eq_lem_1986
      have polynomial_rings_eq_lem_4406 : norm_integral_eq_of_measurable_lem T.β.η ≤ norm_integral_eq_of_measurable_lem (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) := (pow_le_pow_iff_left₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 mvpoly_poly_eq_lem_1986
      have polynomial_rings_eq_lem_3516 : norm_integral_eq_of_measurable_lem (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) ≤ dist (T.β.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s')) (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') + norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') := dist_triangle _ _ _
      linarith [T.β.zmod_le_fld_6 s']
    have witt_subspace_eq_lem_336 : dist (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)) (((primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀)) ^ 2 ≤ (matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) + matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n)) := hD ▸ pow_le_pow_left₀ dist_nonneg h_diff_on_diff_hyp_6 2
    have core_arithmetic_exists_lem_182 : norm_integral_eq_of_measurable_lem T.β.η ^ 2 ≤ (norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') + ε₁) ^ 2 := pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hnb 2
    have log_height_finrank_eq_zero_of_mvpoly_poly_lem : t * (mvpolyPolyCoeffDef_50 p t lam e om n (coreArithmeticDef_1432 t lam e om n) (absDef_26 t lam e om n) - mvpolyPolyCoeffDef_50 p t lam e om n (wittSubspaceDef_610 om n) om) = t * (matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) + matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n)) := by rw [h_mem_hyp_3566]
    have matrix_linear_ne_zero_lem_334 : t * ((matrixMatrixDef_4 p n (pS t lam e om n) (pS t lam e om n) + matrixMatrixDef_4 p n (convexMeasureDef_518 t lam e om n) (convexMeasureDef_518 t lam e om n)) - (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ + 2 * η * (norm_integral_eq_of_measurable_lem (zmodDef_164 PolynomialRingsNs2078 n (pS t lam e om n) (convexMeasureDef_518 t lam e om n) h_step_hyp_41600 h_zmod_hyp_8 s') + ε₁))) ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) T.β.η -
        ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) T.β.η := by
      linarith
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hQ := convex_measure_le_lem_734 matrix_linear_exists_lem_1318 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 core_arithmetic_exists_lem_1208
    have hs1 := (Real.sqrt_le_sqrt hQ).trans_eq
      (show √(t ^ 2 * (200 * M ^ 2 * (η + ε₁))) = t * √(200 * M ^ 2 * (η + ε₁)) by rw [Real.sqrt_mul t2, Real.sqrt_sq matrix_linear_exists_lem_1318])
    have det_eq_lem_132 := mul_le_mul_of_nonneg_right hs1 (convex_measure_eq_zero_lem_728 w)
    linarith
  unfold zmodDef_384
  calc (𝔼 g : G, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) w)
      ≤ 𝔼 g : G, (ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (coreArithmeticDef_1432 t lam e om n) L ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n (absDef_26 t lam e om n) L') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W Z) ⊞₂ θ • ((g : convexMeasureDef_312) • convexMeasureDef_424 W I₀))) w +
          (-(t * tensorLiouvilleDef_126 T.β.η w) + t * norm_integral_eq_of_measurable_lem w * √(200 * M ^ 2 * (η + ε₁)))) :=
        Finset.expect_le_expect fun g _ => hgb g
    _ = _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      ring

end AnalyticZeroFree
