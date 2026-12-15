module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNs2250
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMem1540
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart11
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart27
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodEq1074
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardEqZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart5
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart22
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1962
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone
open AnalyticZeroFree.Cone.ConvexMeasureNs1348 AnalyticZeroFree.Cone.ConvexMeasureNs794

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : towerBound → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : towerBound → ZMod (p ^ n)}

theorem sum_le_lem_1126 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N' : Finset (OnePoint (AlgClosureLoc6 p))} {z z' : OnePoint (AlgClosureLoc6 p) → M.F}
    {h h' η : CurveReduction p M} (H : ConvexMeasureNs1422.ConvexMeasureNs996 N' z h) (H' : ConvexMeasureNs1422.ConvexMeasureNs996 N' z' h') (hη : η.ConvexMeasureNs310)
    (hD : norm_integral_eq_of_measurable_lem η ^ 2 ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z' η) :
    dist η h ≤ √(norm_integral_eq_of_measurable_lem h' ^ 2 - norm_integral_eq_of_measurable_lem η ^ 2) + ∑ v ∈ N', dist (z v) (z' v) := by
  have hs := H'.coreArithmeticDef_2430 hη
  have h1 : dist η h' ≤ √(norm_integral_eq_of_measurable_lem h' ^ 2 - norm_integral_eq_of_measurable_lem η ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := H.integral_le_lem H'
  calc dist η h ≤ dist η h' + dist h' h := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm h' h]; linarith

theorem sum_le_lem_52 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N' : Finset (OnePoint (AlgClosureLoc6 p))} {z z' : OnePoint (AlgClosureLoc6 p) → M.F}
    {h h' η : CurveReduction p M} (H : ConvexMeasureNs1422.ConvexMeasureNs996 N' z h) (H' : ConvexMeasureNs1422.ConvexMeasureNs996 N' z' h') (hη : η.ConvexMeasureNs310) :
    h.matrix_linear_le_lem_12 ≤ η.matrix_linear_le_lem_12 + norm_integral_eq_of_measurable_lem η * norm_integral_eq_of_measurable_lem h' - norm_integral_eq_of_measurable_lem h ^ 2 + (∑ v ∈ N', dist (z v) (z' v)) * norm_integral_eq_of_measurable_lem h +
      (∑ v ∈ N', norm_integral_eq_of_measurable_lem (z' v)) * dist η h := by
  have heq := H.eq
  have hle := H'.le η hη
  unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs at heq hle
  have hip : tensorLiouvilleDef_126 η h' ≤ norm_integral_eq_of_measurable_lem η * norm_integral_eq_of_measurable_lem h' := (le_abs_self _).trans (abs_le_lem_606 _ _)
  have hc1 : ∀ v ∈ N', ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) h ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 v (z' v) η + dist (z v) (z' v) * norm_integral_eq_of_measurable_lem h + norm_integral_eq_of_measurable_lem (z' v) * dist η h := by
    intro v _
    have a1 := ConvexMeasureNs1422.matrix_linear_le_lem_2242 h v (z v) (z' v)
    have a2 := ConvexMeasureNs1422.convex_measure_le_lem_782 h η v (z' v)
    rw [dist_comm h η] at a2
    linarith
  have hsum := Finset.sum_le_sum hc1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  linarith

theorem convex_measure_le_lem_3702 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N' : Finset (OnePoint (AlgClosureLoc6 p))} {z' : OnePoint (AlgClosureLoc6 p) → M.F}
    {h h' η : CurveReduction p M} (H' : ConvexMeasureNs1422.ConvexMeasureNs996 N' z' h') (hη : η.ConvexMeasureNs310) (s : OnePoint (AlgClosureLoc6 p))
    (x : M.F) {A : ℝ} (hA : norm_integral_eq_of_measurable_lem η ^ 2 + A ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z' η + ConvexMeasureNs1422.convex_measure_le_lem_46 s x η) :
    A - norm_integral_eq_of_measurable_lem η * (norm_integral_eq_of_measurable_lem h' - norm_integral_eq_of_measurable_lem η) - norm_integral_eq_of_measurable_lem x * dist η h ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s x h := by
  have hle := H'.le η hη
  have hip : tensorLiouvilleDef_126 η h' ≤ norm_integral_eq_of_measurable_lem η * norm_integral_eq_of_measurable_lem h' := (le_abs_self _).trans (abs_le_lem_606 _ _)
  have a2 := ConvexMeasureNs1422.convex_measure_le_lem_782 η h s x
  have e : norm_integral_eq_of_measurable_lem η * (norm_integral_eq_of_measurable_lem h' - norm_integral_eq_of_measurable_lem η) = norm_integral_eq_of_measurable_lem η * norm_integral_eq_of_measurable_lem h' - norm_integral_eq_of_measurable_lem η ^ 2 := by ring
  linarith

theorem convex_measure_le_of_abs_lem_12 {a₁ a₂ : ℕ → ℝ → ℝ≥0} (_h₁ : ConvexMeasureNs1910 n a₁) (_h₂ : ConvexMeasureNs1910 n a₂) {δ : ℝ}
    (h_le_hyp_13144 : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ) :
    finrankSubmoduleLogDef p n a₁ a₂ ≤ n * δ ^ 2 * (zmodDef_38 p).real Set.univ := by
  have := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  unfold finrankSubmoduleLogDef
  have h_abs_hyp_36 : ∀ i ∈ Finset.range n,
      primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a₁ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a₂ i)) ≤ δ ^ 2 * (zmodDef_38 p).real Set.univ := by
    intro i _
    unfold primeIntegralPrimeDef_4
    have hle : ∀ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a₁ i) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a₂ i) μ) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
        calc ((a₁ i μ : ℝ) - a₂ i μ) ^ 2 = |(a₁ i μ : ℝ) - a₂ i μ| ^ 2 := (sq_abs _).symm
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i μ hμ) 2
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    calc ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a₁ i) μ : ℝ) - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a₂ i) μ) ^ 2 ∂zmodDef_38 p ≤ ∫ _μ, δ ^ 2 ∂zmodDef_38 p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) (integrable_const _)
            (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (zmodDef_38 p).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc _ ≤ ∑ _i ∈ Finset.range n, δ ^ 2 * (zmodDef_38 p).real Set.univ := Finset.sum_le_sum h_abs_hyp_36
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem card_sum_le_of_abs_zmod_lem {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, ConvexMeasureNs1910 n (a w))
    (hc : ∀ w, ConvexMeasureNs1910 n (c w)) (ha' : ∀ w, ConvexMeasureNs1910 n (a' w)) (hc' : ∀ w, ConvexMeasureNs1910 n (c' w))
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (polynomial_rings_eq_lem_148 : ∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (zmodDef_164 S n (a w) (c w) E₁ E₂ w ⊞₂ y) (zmodDef_164 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (zmodDef_38 p).real Set.univ) * δ) := by
  have matrix_linear_le_lem_796 : ∀ w ∈ N, dist (zmodDef_164 S n (a w) (c w) E₁ E₂ w ⊞₂ y) (zmodDef_164 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      √(2 * n * (zmodDef_38 p).real Set.univ) * δ := by
    intro w _
    refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    rw [show √(2 * n * (zmodDef_38 p).real Set.univ) * δ = √(2 * n * (zmodDef_38 p).real Set.univ * δ ^ 2) by
      rw [Real.sqrt_mul' _ (sq_nonneg δ), Real.sqrt_sq hδ]]
    apply Real.le_sqrt_of_sq_le
    rw [convex_measure_eq_of_zmod_lem_358 S (ha w) (hc w) (ha' w) (hc' w) hE w]
    have h1 := convex_measure_le_of_abs_lem_12 (ha w) (ha' w) hδ (fun m μ hμ => (polynomial_rings_eq_lem_148 w m μ hμ).1)
    have h2 := convex_measure_le_of_abs_lem_12 (hc w) (hc' w) hδ (fun m μ hμ => (polynomial_rings_eq_lem_148 w m μ hμ).2)
    linarith
  calc _ ≤ ∑ _w ∈ N, √(2 * n * (zmodDef_38 p).real Set.univ) * δ := Finset.sum_le_sum matrix_linear_le_lem_796
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_abs_le_of_zmod_lem_2 {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hac : ∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (h_le_hyp_14182 : ∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) {δ : ℝ}
    (polynomial_rings_eq_lem_148 : ∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (m : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    |(sumZmodZmodDef_18 N a c m μ : ℝ) - sumZmodZmodDef_18 N a' c' m μ| ≤ 2 * N.card * δ ∧
      |(primeSumZmodDef_8 N a c m μ : ℝ) - primeSumZmodDef_8 N a' c' m μ| ≤ 2 * N.card * δ := by
  set S := ∑ v ∈ N, (a v m μ + c v m μ) with h_step_hyp_43226
  set S' := ∑ v ∈ N, (a' v m μ + c' v m μ) with h_step_hyp_11308
  have hS : |(S : ℝ) - S'| ≤ N.card * (2 * δ) := by
    rw [h_step_hyp_43226, h_step_hyp_11308]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ N, |((a v m μ : ℝ) + c v m μ) - (a' v m μ + c' v m μ)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := (polynomial_rings_eq_lem_148 v m μ hμ).1
          have h2 := (polynomial_rings_eq_lem_148 v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) + ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg : |(sumZmodZmodDef_20 N (a - c) m μ : ℝ) - sumZmodZmodDef_20 N (a' - c') m μ| ≤ N.card * (2 * δ) := by
    refine (abs_sum_le_of_zmod_lem (a - c) (a' - c') m μ).trans ?_
    calc ∑ v ∈ N, |(((a - c) v m μ : ℝ≥0) : ℝ) - ((a' - c') v m μ : ℝ≥0)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [Pi.sub_apply]
          rw [NNReal.coe_sub (hac v m μ hμ).1, NNReal.coe_sub (h_le_hyp_14182 v m μ hμ).1]
          have h1 := (polynomial_rings_eq_lem_148 v m μ hμ).1
          have h2 := (polynomial_rings_eq_lem_148 v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) - ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_sub _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  simp only [sumZmodZmodDef_18, primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
  rw [← h_step_hyp_43226, ← h_step_hyp_11308]
  set g := sumZmodZmodDef_20 N (a - c) m μ
  set g' := sumZmodZmodDef_20 N (a' - c') m μ
  constructor
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_add]
    rw [show ((S : ℝ) + g) / ((2 : ℝ≥0) : ℝ) - ((S' : ℝ) + g') / ((2 : ℝ≥0) : ℝ) =
      (((S : ℝ) - S') + ((g : ℝ) - g')) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have := abs_add_le ((S : ℝ) - S') ((g : ℝ) - g')
    linarith
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sub_def]
    rw [show max ((S : ℝ) - g) 0 / ((2 : ℝ≥0) : ℝ) - max ((S' : ℝ) - g') 0 / ((2 : ℝ≥0) : ℝ) =
      (max ((S : ℝ) - g) 0 - max ((S' : ℝ) - g') 0) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have h1 := abs_max_sub_max_le_abs ((S : ℝ) - g) ((S' : ℝ) - g') 0
    have h2 : |((S : ℝ) - g) - ((S' : ℝ) - g')| ≤ |(S : ℝ) - S'| + |(g : ℝ) - g'| := by
      rw [show ((S : ℝ) - g) - ((S' : ℝ) - g') = ((S : ℝ) - S') - ((g : ℝ) - g') by ring]
      exact abs_sub _ _
    linarith

theorem convex_measure_prop_of_abs_zmod_lem (hW : IsConvexMeasureIffPred8) {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ w, ConvexMeasureNs1910 n (a w)) (hc : ∀ w, ConvexMeasureNs1910 n (c w))
    (hac : ∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (ha' : ∀ w, ConvexMeasureNs1910 n (a' w)) (hc' : ∀ w, ConvexMeasureNs1910 n (c' w))
    (h_le_hyp_14182 : ∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (polynomial_rings_eq_lem_148 : ∀ w m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (s : OnePoint (ZMod p)) :
    dist (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s) (zmodDef_164 S n (sumZmodZmodDef_18 N a' c') (primeSumZmodDef_8 N a' c') E₁ E₂ s) ≤
      √(2 * n * (zmodDef_38 p).real Set.univ) * (2 * N.card * δ) := by
  have hA := convex_measure_prop_lem_1662 (N := N) hW ha hc hac
  have hC := convex_measure_prop_lem_330 (N := N) hW ha hc hac
  have hA' := convex_measure_prop_lem_1662 (N := N) hW ha' hc' h_le_hyp_14182
  have hC' := convex_measure_prop_lem_330 (N := N) hW ha' hc' h_le_hyp_14182
  rw [show √(2 * n * (zmodDef_38 p).real Set.univ) * (2 * N.card * δ) =
      √(2 * n * (zmodDef_38 p).real Set.univ * (2 * N.card * δ) ^ 2) by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  apply Real.le_sqrt_of_sq_le
  rw [convex_measure_eq_of_zmod_lem_358 S hA hC hA' hC' hE s]
  have h1 := convex_measure_le_of_abs_lem_12 hA hA' (by positivity) (fun m μ hμ => (card_abs_le_of_zmod_lem_2 hac h_le_hyp_14182 polynomial_rings_eq_lem_148 m hμ).1)
  have h2 := convex_measure_le_of_abs_lem_12 hC hC' (by positivity) (fun m μ hμ => (card_abs_le_of_zmod_lem_2 hac h_le_hyp_14182 polynomial_rings_eq_lem_148 m hμ).2)
  nlinarith

end AnalyticZeroFree.ConvexMeasureNs1962
