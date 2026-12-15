module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart51
import Proofs.ConvexMeasure.ConvexMeasureNs140ContEq132Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1274IntegrableAbsIntegralPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart3

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3288
open CoreArithmeticNs3666
universe u

theorem convex_measure_eq_lem_194 (p q r : ℝ) :
    (convexMeasureDef_62 p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  rw [convexMeasureDef_62, Measure.map_map measurable_fst (by fun_prop),
    show (Prod.fst ∘ fun z : ℝ × ℝ => (p * z.1, q * z.1 + r * z.2)) = (fun z => p * z) ∘ Prod.fst
      from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem integral_eq_lem_420 {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} (hm : M.mass_2 = 1) (y : M.F)
    {y' : M.F} (h0 : y'.integrable_integral_eq_of_tendsto_lem = 0) (ϑ : ℝ) :
    diff_matrix_det_eq_lem (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y)
      (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂FilteredRingGrading.complex_analytic_eq_lem_698 y y' := by
  have hX : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (FilteredRingGrading.complex_analytic_eq_lem_698 y y') :=
    (FilteredRingGrading.integrable_eq_lem_210 y y').sub (FilteredRingGrading.integrable_eq_lem_126 y y')
  have pt : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) = fun p => p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 :=
    by
    funext p; rw [max_def, max_def]; split_ifs <;> linarith
  rw [integral_eq_lem_304 hm, pt, integral_add (f := fun p : ℝ × ℝ => p.2 + ϑ)
    ((FilteredRingGrading.integrable_eq_lem_126 y y').add (integrable_const ϑ))
    (ConvexMeasureNs1162.integrable_measurable_integral_eq_lem hX ϑ), integral_add (FilteredRingGrading.integrable_eq_lem_126 y y') (integrable_const ϑ),
    ← FilteredRingGrading.integrable_integral_eq_lem_28 y y', h0, integral_const, FilteredRingGrading.measurable_eq_lem_174, ConvexMeasureNs826.sum_mem_lem_2074, hm]
  simp

variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K}
  {Q : ConvexMeasureNs406 N → Prop} {F : ConvexMeasureNs406 N → M.F} (h : ConvexMeasureNs454 Q F) {I : Finset N} {x x' : ConvexMeasureNs406 N}
include h

theorem convex_measure_exists_lem_120 (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    ∃ q r, FilteredRingGrading.complex_analytic_eq_lem_698 (F x) (F x') = convexMeasureDef_62 x.norm q r ∧
      ConvexMeasureNs406.integralDef_16 I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have hA := hc.1.combinatorics_graph_eq_lem
  obtain ⟨-, h2, h3⟩ := ConvexMeasureNs140.convex_measure_eq_lem_3848 (hA ▸ sq_nonneg _)
    (hc.2.1.combinatorics_graph_eq_lem ▸ sq_nonneg _) (ConvexMeasureNs406.combinatorics_graph_le_lem_2886 hc.1 hc.2.1)
  rw [← hA, Real.sqrt_sq (ConvexMeasureNs406.abs_iff_lem x)] at h2 h3
  refine ⟨_, _, FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b =>
    (convex_measure_eq_lem_5330 _ _ _ a b).trans (h I x x' hx hx' hc _ _ _ hA h2 h3 a b).symm, ?_⟩
  linear_combination ConvexMeasureNs406.combinatorics_graph_eq_lem_4506 hc.1 hc.2.1 + 2 * h2 - hA - h3

theorem convex_measure_eq_lem_124 (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    dist (F x) (F x') = ConvexMeasureNs406.integralDef_16 I x x' := by
  obtain ⟨q, r, hl, hd⟩ := convex_measure_exists_lem_120 h hx hx' hc
  rw [← sq_eq_sq₀ dist_nonneg (show 0 ≤ ConvexMeasureNs406.integralDef_16 I x x' from Real.sqrt_nonneg _), FilteredRingGrading.integral_eq_lem_174,
    hl, integral_eq_lem_18, hd]

theorem convex_measure_eq_lem_7112 (hx : Q x) (hI : x.ConvexMeasureNs1992 I) :
    (F x).schemes_curves_eq_lem_2 = (gaussianReal 0 1).map fun z => x.norm * z := by
  have hc := hI.combinatorics_graph_prop_lem_1300 one_pos one_pos
  rw [ConvexMeasureNs406.convex_measure_eq_lem_7410] at hc
  obtain ⟨q, r, hl, -⟩ := convex_measure_exists_lem_120 h hx hx hc
  rw [FilteredRingGrading.schemes_curves_eq_lem_2, hl, convex_measure_eq_lem_194]

theorem integral_eq_lem_234 (hx : Q x) (hI : x.ConvexMeasureNs1992 I) : (F x).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, convex_measure_eq_lem_7112 h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem witt_subspace_eq_of_matrix_zmod_lem (hx : Q x) (hI : x.ConvexMeasureNs1992 I) : norm_integral_eq_of_measurable_lem (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using
      variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [← sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (ConvexMeasureNs406.abs_iff_lem x), FilteredRingGrading.integral_eq_lem_364, convex_measure_eq_lem_7112 h hx hI,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem convex_measure_eq_lem_6322 (hx : Q x) (hI : x.ConvexMeasureNs1992 I) (b : ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 ((F x).step b) = IsAbsLePred54 x.norm b := by
  rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, ← FilteredRingGrading.convex_measure_eq_lem_1800, convex_measure_eq_lem_7112 h hx hI, ConvexMeasureNs1274.convex_measure_ne_zero_lem_102]

theorem integral_ne_zero_lem_4 (h₀ : Q ConvexMeasureNs406.mvpoly_poly_eq_lem_20) : F ConvexMeasureNs406.mvpoly_poly_eq_lem_20 = 0 := by
  exact convex_measure_iff_lem_82.1 ((witt_subspace_eq_of_matrix_zmod_lem h h₀ (ConvexMeasureNs406.combinatorics_graph_prop_lem_654 (I := ∅))).trans ConvexMeasureNs406.abs_eq_zero_lem_434)

theorem integral_eq_lem_164 (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x') :
    tensorLiouvilleDef_126 (F x) (F x') = ConvexMeasureNs406.integralDef_18 I x x' := by
  rw [tensorLiouvilleDef_126, witt_subspace_eq_of_matrix_zmod_lem h hx hc.1, witt_subspace_eq_of_matrix_zmod_lem h hx' hc.2.1, convex_measure_eq_lem_124 h hx hx' hc, ConvexMeasureNs406.combinatorics_graph_eq_lem_4506 hc.1 hc.2.1,
    hc.1.combinatorics_graph_eq_lem, hc.2.1.combinatorics_graph_eq_lem]
  ring

theorem convex_measure_eq_lem_3224 (hQ : CoreArithmeticModelNs6 Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) :
    F (x.tensorLiouvilleDef_6 ξ) = ξ • F x := by
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hc := matrix_eq_zero_lem_168.combinatorics_graph_prop_lem_1300 pos one_pos
  have d := matrix_eq_zero_lem_168.abs_eq_lem_1332 pos one_pos
  rw [ConvexMeasureNs406.convex_measure_eq_lem_7410] at hc d
  exact ConvexMeasureNs1274.convex_measure_eq_of_abs_lem_14
    (by rw [witt_subspace_eq_of_matrix_zmod_lem h (hQ.scale hx pos) (matrix_eq_zero_lem_168.tensorLiouvilleDef_6 pos), witt_subspace_eq_of_matrix_zmod_lem h hx matrix_eq_zero_lem_168,
      (hQ.plus hx).combinatorics_graph_eq_lem_6066 pos])
    (by rw [convex_measure_eq_lem_124 h (hQ.scale hx pos) hx hc, d, witt_subspace_eq_of_matrix_zmod_lem h hx matrix_eq_zero_lem_168])

theorem convex_measure_eq_lem_3838 (hm : M.mass_2 = 1) (hx : Q x) (hx' : Q x') (hc : ConvexMeasureNs406.CombinatoricsGraphNs962 I x x')
    (ϑ : ℝ) :
    convexMeasureDef_412 F (WittSubspaceNs1120.mvpoly_poly_eq_lem_28 x x' ϑ) = ϑ + integralDef_20 (ConvexMeasureNs406.integralDef_16 I x x') ϑ := by
  obtain ⟨q, r, hl, hd⟩ := convex_measure_exists_lem_120 h hx hx' hc
  simp only [convex_measure_eq_lem_5310, WittSubspaceNs1120.mvpoly_poly_eq_lem_28, apply_ite F]
  rw [integral_eq_lem_420 hm (F x) (integral_eq_lem_234 h hx' hc.2.1) ϑ, hl, integral_eq_lem_142 hd]

theorem convex_measure_eq_lem_676 {w y z : ConvexMeasureNs406 N} (hw : Q w) (hy : Q y) (hz : Q z)
    (wittSubspaceDef_1018 : ConvexMeasureNs406.CombinatoricsGraphNs962 I w y) (wz : ConvexMeasureNs406.CombinatoricsGraphNs962 I w z) (yz : ConvexMeasureNs406.CombinatoricsGraphNs962 I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.ConvexMeasureNs1992 I →
      ConvexMeasureNs406.integralDef_18 I w u = ϱ * ConvexMeasureNs406.integralDef_18 I z u + ConvexMeasureNs406.integralDef_18 I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have matrix_linear_iff_lem_906 := add w wittSubspaceDef_1018.1
  rw [ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I z w, ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I y w] at matrix_linear_iff_lem_906
  have box : norm_integral_eq_of_measurable_lem ((ϱ • F z) ⊞₂ F y) ^ 2 = ConvexMeasureNs406.integralDef_18 I w w := by
    rw [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, witt_subspace_eq_of_matrix_zmod_lem h hz yz.2.1, witt_subspace_eq_of_matrix_zmod_lem h hy yz.1,
      integral_eq_lem_164 h hz hy yz.symm]
    linear_combination (ϱ : ℝ) ^ 2 * yz.2.1.combinatorics_graph_eq_lem + yz.1.combinatorics_graph_eq_lem - matrix_linear_iff_lem_906 - ϱ * add z yz.2.1 -
      add y yz.1 - ϱ * ConvexMeasureNs406.combinatorics_graph_eq_lem_2322 I y z
  refine convex_measure_eq_lem_7478 (le_of_eq ((sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1
    (by rw [box, witt_subspace_eq_of_matrix_zmod_lem h hw wittSubspaceDef_1018.1, wittSubspaceDef_1018.1.combinatorics_graph_eq_lem]))) (le_of_eq ?_)
  rw [box, convex_measure_eq_lem_5064, integral_eq_lem_164 h hw hz wz, integral_eq_lem_164 h hw hy wittSubspaceDef_1018]
  linear_combination matrix_linear_iff_lem_906

end PlacedTensorLiouville.CoreArithmeticNs3288
