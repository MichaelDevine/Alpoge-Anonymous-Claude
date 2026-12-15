module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleTendstoEq602
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNe
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem convex_measure_le_lem_4294 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.convexMeasureDef_370 (D.z v)) (e : ℕ) : d.matrixLinearDef_1292 _ (D.polynomialRingsDef_1168 e) ≤ D'.polynomialRingsDef_1168 e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.matrixLinearDef_1292 _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (matrixDef_736 (D.g v) e).det := (det_ne_zero_of_matrix_lem_50 (D.det v) e).isUnit
  rw [d.convex_measure_eq_of_matrix_lem_86 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (le_iInf (α := N.Sub _) fun j =>
    ((d.matrixLinearDef_1292 _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace Data2
variable (D : Data2 M k)
theorem convex_measure_eq_lem_4358 (p : K × K) (a : ℝ) : (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a = (D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)).convex_measure_eq_lem_120 p := rfl
private theorem convex_measure_eq_lem_4964 (p : K × K) (j : ℕ) : (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j) = (D.matrixLinearDef_1052 (j + 1)).convex_measure_eq_lem_120 p := by
  rw [convex_measure_eq_lem_4358, ConvexMeasureNs168.matrix_linear_ne_zero_lem_478]
theorem convex_measure_ne_zero_lem_170 {p : K × K} (hp : D.MatrixLinearNs2764 p) : D.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.convex_measure_eq_lem_120 p :=
  FilteredRingGrading.ext (funext fun a => by rw [convex_measure_eq_lem_4358, D.matrix_le_lem_62 _ hp, D.matrix_linear_eq_lem_7882 hp])
set_option linter.unusedVariables false in
theorem convex_measure_eq_lem_882 {p : K × K} (hp : p ≠ 0) : ConvexMeasureNs836 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) D.PolynomialRingsNs1248 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [convex_measure_eq_lem_4358, IsArtinGaloisLtPred2, Int.ceil_intCast]
  · have := D.convex_measure_eq_lem_4964 p (2 * D.PolynomialRingsNs1248)
    rwa [ConvexMeasureNs168.matrix_linear_le_lem_1914 D (Nat.lt_succ_self _), MatrixLinearNs1896.convex_measure_eq_lem_1444,
      show (D.PolynomialRingsNs1248 - (2 * D.PolynomialRingsNs1248 : ℕ) : ℝ) = -D.PolynomialRingsNs1248 by push_cast; ring] at this
  · have : D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 + 1) = 0 := by
      rw [IsArtinGaloisLtPred2, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [convex_measure_eq_lem_4358, this, ConvexMeasureNs168.matrix_linear_lt_lem_82, MatrixLinearNs1896.convex_measure_eq_lem_1444]
theorem sum_mem_lem_2044 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) = ∑ j ∈ Finset.range e, ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j)) := by
  have convex_measure_eq_lem_368 : ∀ j, D.rho (j + 1) = ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 (j + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 j) := fun _ => rfl
  simp only [convex_measure_eq_lem_4964, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, matrix_linear_eq_lem_7864, convex_measure_eq_lem_368]
  rw [Finset.sum_range_sub fun e => ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e), CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2, sub_zero]
theorem sum_eq_lem_2154 {p : K × K} (hp : p ≠ 0) : (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem := by
  have hermite := D.sum_eq_lem_2284 0
  rw [zero_add, D.sum_mem_lem_2044 hp, ← (D.convex_measure_eq_lem_882 hp).integral_eq_lem_234, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem sum_mem_lem_1246 {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.PolynomialRingsNs1248), ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 (e + 1)) =
    (norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 + (2 * D.PolynomialRingsNs1248 + 1) * ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem + D.PolynomialRingsNs1248 * (D.PolynomialRingsNs1248 + 1) * M.mass_2) / 2 := by
  have first := (D.convex_measure_eq_lem_882 hp).integral_eq_lem_234
  have split : 2 * ∑ j ∈ Finset.range (2 * D.PolynomialRingsNs1248), ((2 * D.PolynomialRingsNs1248 : ℕ) - j : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j)) =
      ∑ j ∈ Finset.range (2 * D.PolynomialRingsNs1248), (2 * (D.PolynomialRingsNs1248 - j : ℝ) - 1) * ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j)) +
        (2 * D.PolynomialRingsNs1248 + 1) * ∑ j ∈ Finset.range (2 * D.PolynomialRingsNs1248), ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.sum_mem_lem_2044 hp, ConvexMeasureNs168.sum_mem_lem_428]
  rw [(D.convex_measure_eq_lem_882 hp).finrank_abs_zmod_eq_lem, ← D.sum_eq_lem_2154 hp]
  linear_combination split / 2 - (2 * D.PolynomialRingsNs1248 + 1) / 2 * first
set_option linter.unusedSectionVars false in
theorem tendsto_eq_lem_246 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) : Tendsto
    (fun e : ℕ => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b e ⊓ D.polynomialRingsDef_1168 e) - (e - D.PolynomialRingsNs1248) * 𝔟.artinGaloisDef_56) atTop (𝓝 (D.IsInjSumEqPred2 𝔟)) := by
  have IsAbsExistsPred204 := 𝔟.tendsto_eq_of_matrix_det_lem D.g D.det D.IsMatrixLePred24 (fun v => 2 * D.R v) fun v => matrixDef_52 (D.z v) (D.R v)
  have lim := (IsAbsExistsPred204.sub h.tendsto_prop_of_matrix_lem).sub_const (D.PolynomialRingsNs1248 * 𝔟.artinGaloisDef_56)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [det_eq_lem_26, ← Finset.mul_sum, PolynomialRingsNs1248]
    push_cast
    ring
  · simp only [IsInjSumEqPred2, MatrixLinearNs1896.matrixDef_630, PolynomialRingsNs1248, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem convex_measure_le_lem_2606 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {p : K × K} (hp : p ≠ 0) :
    D.IsInjSumEqPred2 𝔟 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 p)) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
  refine le_of_tendsto (D.tendsto_eq_lem_246 h) ((eventually_ge_atTop (2 * D.PolynomialRingsNs1248)).mono fun e he => ?_)
  have card_le_lem_910 := ConvexMeasureNs168.sum_mem_lem_1972 (D.convex_measure_eq_lem_882 hp) (𝔟.convex_measure_eq_lem_120 p) he
  simp only [convex_measure_eq_lem_4964, 𝔟.convex_measure_ne_zero_lem_90 hp] at card_le_lem_910
  linarith [ConvexMeasureNs168.sum_le_lem_870 D 𝔟 hp e]
private theorem convex_measure_eq_lem_3342 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p)) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) = ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) - (e - D.PolynomialRingsNs1248) * D.rho e := by
  have card_le_lem_910 := ConvexMeasureNs168.sum_mem_lem_1972 (D.convex_measure_eq_lem_882 hp) ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p) (Nat.le_add_left (2 * D.PolynomialRingsNs1248) e)
  have low : ∑ j ∈ Finset.range e, ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j)) =
      ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) := by
    rw [D.sum_mem_lem_2044 hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.convex_measure_eq_lem_4964 p j).trans_le (MatrixLinearNs1896.mono_le_lem_2 (ConvexMeasureNs168.matrix_linear_le_lem_606 D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - (e + j : ℕ)) = (D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p := fun j =>
    inf_eq_left.2 ((MatrixLinearNs1896.mono_le_lem_2 (ConvexMeasureNs168.matrix_linear_le_lem_606 D (by omega)) p).trans_eq (D.convex_measure_eq_lem_4964 p _).symm)
  simp only [Finset.sum_range_add, low, high, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, matrix_linear_eq_lem_7864, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at card_le_lem_910
  push_cast at card_le_lem_910
  linarith
theorem convex_measure_eq_lem_5242 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.IsInjSumEqPred2 (D.matrixLinearDef_1052 e) = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p)) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
  refine (D.convex_measure_le_lem_2606 (D.matrix_linear_le_lem_1820 e) hp).antisymm
    (ge_of_tendsto (D.tendsto_eq_lem_246 (D.matrix_linear_le_lem_1820 e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : ConvexMeasureNs826.matrixLinearDef_900 (D.matrix_linear_le_lem_1634 e (e + j)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((D.matrixLinearDef_1052 e).b (e + j) ⊓ D.polynomialRingsDef_1168 (e + j)) :=
    ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_inf (D.abs_le_lem_1786 he) (D.matrix_linear_ne_zero_lem_528 he))
  rw [matrix_linear_eq_lem_7590] at le
  rw [D.convex_measure_eq_lem_3342 e hp, matrix_linear_eq_lem_7864]
  push_cast
  linarith
theorem convex_measure_le_lem_3296 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    D.IsInjSumEqPred2 𝔟 + D.IsInjSumEqPred2 h_step_hyp_22880 ≤ D.IsInjSumEqPred2 (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880) + D.IsInjSumEqPred2 (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_eq_lem_246 h).add (D.tendsto_eq_lem_246 h'))
    ((D.tendsto_eq_lem_246 (h.core_arithmetic_eq_lem_224 h')).add (D.tendsto_eq_lem_246 (h.convex_measure_prop_lem_8 h'))) fun e => ?_
  have matrix_linear_exists_of_matrix_lem_30 := ConvexMeasureNs826.convex_measure_eq_lem_6674 (M := M) (𝔟.b e ⊓ D.polynomialRingsDef_1168 e) (h_step_hyp_22880.b e ⊓ D.polynomialRingsDef_1168 e)
  have join : ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b e ⊓ D.polynomialRingsDef_1168 e ⊔ h_step_hyp_22880.b e ⊓ D.polynomialRingsDef_1168 e) ≤
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).b e ⊓ D.polynomialRingsDef_1168 e) := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone
    (sup_le (inf_le_inf_right _ (MatrixLinearNs1896.convex_measure_le_lem_1144 e)) (inf_le_inf_right _ (MatrixLinearNs1896.sum_le_lem_1336 e)))
  have meet : 𝔟.b e ⊓ D.polynomialRingsDef_1168 e ⊓ (h_step_hyp_22880.b e ⊓ D.polynomialRingsDef_1168 e) = (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).b e ⊓ D.polynomialRingsDef_1168 e := (inf_inf_distrib_right ..).symm
  rw [meet] at matrix_linear_exists_of_matrix_lem_30
  linear_combination join - matrix_linear_exists_of_matrix_lem_30 + (e - D.PolynomialRingsNs1248) * MatrixLinearNs1896.convex_measure_le_lem_1330 h h'
theorem convex_measure_le_lem_1046 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (D' : Data2 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.convexMeasureDef_370 (D.z v)) {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) : D.IsInjSumEqPred2 𝔟 ≤ D'.IsInjSumEqPred2 (𝔟.core_arithmetic_le_of_poly_lem_2 d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.tendsto_le_lem_58 d h
  refine le_of_tendsto_of_tendsto' (D.tendsto_eq_lem_246 h) (D'.tendsto_eq_lem_246 fin) fun e => ?_
  rw [rk, PolynomialRingsNs1248, PolynomialRingsNs1248, hR, ← d.matrix_linear_eq_lem_8036]
  refine sub_le_sub_right (ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (((d.matrixLinearDef_1292 _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 (fun e => d.matrixLinearDef_1292 (Fin e) (𝔟.b e)) e) (convex_measure_le_lem_4294 d D D' hg hR hz e)
omit [Infinite K] in
private theorem integrable_sum_integral_lt_lem (c : CoreArithmeticNs2430 M) :
    Integrable (fun a => D.IsInjSumEqPred2 (c.step a) - if a < 0 then ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem else 0) ∧
      D.PolynomialRingsLemmasNs c = ∫ a, (D.IsInjSumEqPred2 (c.step a) - if a < 0 then ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem else 0) := by
  have con := fun v => ConvexMeasureNs168.integrable_supp_integral_eq_lem c (·.matrixDef_630 (D.g v) (D.z v) (D.R v))
    (by rw [ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 (D.det v) (D.int v), FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578])
    ((ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 (D.det v) (D.int v) ⊤).trans (FilteredRingGrading.convex_measure_eq_lem_2104 _))
  have dg := ConvexMeasureNs168.integrable_supp_integral_eq_lem c MatrixLinearNs1896.matrix_linear_le_lem_12 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.IsInjSumEqPred2 (c.step a) - if a < 0 then ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem else 0) = fun a =>
      ∑ v, ((c.step a).matrixDef_630 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).integrable_integral_eq_of_tendsto_lem else 0) - (c.step a).matrix_linear_le_lem_12 := by
    funext a
    rw [IsInjSumEqPred2, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem convex_measure_le_lem_4268 (c : CoreArithmeticNs2430 M) {p : K × K} (hp : p ≠ 0) : D.PolynomialRingsLemmasNs c ≤ tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 p) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
  obtain ⟨int, eq⟩ := D.integrable_sum_integral_lt_lem c
  obtain ⟨convex_measure_eq_lem_2568, eq'⟩ := ConvexMeasureNs168.integrable_integral_le_lem_6 (c.convex_measure_eq_lem_120 p) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  rw [D.sum_eq_lem_2154 hp] at convex_measure_eq_lem_2568 eq'
  rw [eq, eq']
  exact integral_mono int convex_measure_eq_lem_2568 fun a => sub_le_sub_right (D.convex_measure_le_lem_2606 (c.deg a) hp) _
theorem convex_measure_le_lem_1108 (c : CoreArithmeticNs2430 M) : D.PolynomialRingsLemmasNs c ≤ c.convexMeasureDef_492 D.matrixLinearDef_38 :=
  ge_of_tendsto' (c.tendsto_eq_lem_602 D.matrixLinearDef_38) fun s => D.convex_measure_le_lem_4268 c (convex_measure_ne_zero_lem_80 s)
theorem convex_measure_eq_lem_2138 : D.PolynomialRingsLemmasNs D.matrixLinearDef_38 = D.matrixLinearDef_38.convexMeasureDef_492 D.matrixLinearDef_38 := by
  have hp := convex_measure_ne_zero_lem_80 (K := K) OnePoint.infty
  rw [D.matrixLinearDef_38.matrix_linear_le_lem_1108 hp, ← convex_measure_eq_zero_lem_266, (ConvexMeasureNs168.integrable_integral_le_lem_6 _ _).2, D.sum_eq_lem_2154 hp, (D.integrable_sum_integral_lt_lem _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.convex_measure_eq_lem_5242 _ hp))
end Data2
theorem sum_le_lem_362 (D D' : Data2 M k) (hg : D.g = D'.g) : D.matrixLinearDef_38.matrixDef_626 D'.matrixLinearDef_38 ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : Data2 M k) (c : CoreArithmeticNs2430 M), E.PolynomialRingsLemmasNs c = ∑ v, c.convex_measure_le_lem_46 (E.g v) (E.z v) - c.matrix_linear_le_lem_12 := fun E c => by
    simp only [Data2.PolynomialRingsLemmasNs, fun v => CoreArithmeticNs2430.matrix_linear_eq_lem_8522 (E.det v) c (E.int v)]
  have h₁ := D.convex_measure_le_lem_1108 D'.matrixLinearDef_38
  have h₂ := D'.convex_measure_le_lem_1108 D.matrixLinearDef_38
  have h₃ := D.convex_measure_eq_lem_2138
  have h₄ := D'.convex_measure_eq_lem_2138
  have convexMeasureDef_116 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    CoreArithmeticNs2430.matrix_linear_le_lem_486 (D.det v) D.matrixLinearDef_38 D'.matrixLinearDef_38 (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at convexMeasureDef_116
  rw [ConvexMeasureNs168.convex_measure_le_lem_1574] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact ConvexMeasureNs168.convex_measure_le_lem_214 (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) convexMeasureDef_116)
theorem sum_le_lem_754 (D D' : Data2 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (sum_le_lem_362 D D' hg)
  rw [abs_le_lem_16, D.matrixLinearDef_38.matrix_linear_le_lem_1108 hp, D'.matrixLinearDef_38.matrix_linear_le_lem_1108 hp]
  linarith [D.matrixLinearDef_38.matrix_linear_ne_zero_lem_422 D'.matrixLinearDef_38 hp]
theorem nat_deg_exists_lem_2 (D : Data2 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) y := by
  have step : ∀ S, ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (D.z v) ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := fun S => by
    simpa only [Data2.IsInjSumEqPred2, fun v => ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 (D.det v) (D.int v), (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).2, sub_zero,
      MatrixLinearNs1896.convex_measure_eq_lem_1444] using D.convex_measure_le_lem_2606 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1 hp
  simp only [convex_measure_eq_lem_500 _ y, FilteredRingGrading.integrable_integral_le_lem_6 y]
  rw [← integral_finsetSum _ fun v _ => y.integrable_le_lem_10 _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.integrable_le_lem_10 _) (y.integrable_le_lem_10 _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.sum_eq_lem_2154 hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem convex_measure_eq_lem_2422 (D : Data2 M 2) (p : K × K) (hp : p ≠ 0) : D.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.z 0 ⊞₂ D.z 1 := by
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (fun a b => ?_) (by rw [D.sum_eq_lem_2154 hp, Fin.sum_univ_two])).symm
  have := ConvexMeasureNs168.sum_le_lem_1268 D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem convex_measure_eq_lem_6014 (D : Data2 M 1) (p : K × K) (hp : p ≠ 0) : D.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.z 0 := by
  refine (FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) (by rw [D.sum_eq_lem_2154 hp, Fin.sum_univ_one])).symm
  have := ConvexMeasureNs168.sum_le_lem_1268 D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem convex_measure_eq_zero_lem_1014 (D : Data2 M 0) (p : K × K) (hp : p ≠ 0) : D.matrixLinearDef_38.convex_measure_eq_lem_120 p = 0 := by
  have int : ConvexMeasureNs836 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) 0 := D.convex_measure_eq_lem_882 hp
  refine (FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) (by simp [D.sum_eq_lem_2154 hp, FilteredRingGrading.convex_measure_eq_zero_lem_854])).symm
  rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).anti (by simpa using ha))
  · exact bot_le

end ConvexMeasureNs2026
end PlacedTensorLiouville
