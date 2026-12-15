module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart11
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1972Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearNePart3
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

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
  classical
  unfold Data2.polynomialRingsDef_1168
  refine le_iInf fun v => ((d.matrixLinearDef_1292 _).mono (iInf_le _ v)).trans ?_
  have hu := (det_ne_zero_of_matrix_lem_50 (D.det v) e).isUnit
  rw [d.convex_measure_eq_of_matrix_lem_86 (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu), hg, hR, hz v]
  refine CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ?_
  unfold sum_eq_of_has_deriv_lem
  exact le_iInf fun j => ((d.matrixLinearDef_1292 _).mono (iInf_le _ j)).trans (d.le_comap _ _)
namespace Data2
variable (D : Data2 M k)
theorem convex_measure_eq_lem_4358 (p : K × K) (a : ℝ) : (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step a = (D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)).convex_measure_eq_lem_120 p :=
  (D.matrixLinearDef_38.matrix_linear_eq_lem_9536 p).convex_measure_eq_lem_1106 a
theorem convex_measure_ne_zero_lem_170 {p : K × K} (hp : D.MatrixLinearNs2764 p) : D.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.convex_measure_eq_lem_120 p :=
  FilteredRingGrading.ext (funext fun a => by rw [convex_measure_eq_lem_4358, D.matrix_linear_eq_lem_7882 hp, D.matrix_le_lem_62 _ hp])
set_option linter.unusedVariables false in
theorem convex_measure_eq_lem_882 {p : K × K} (hp : p ≠ 0) : ConvexMeasureNs836 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) D.PolynomialRingsNs1248 := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [convex_measure_eq_lem_4358, convex_measure_eq_lem_4358, IsArtinGaloisLtPred2, IsArtinGaloisLtPred2, Int.ceil_intCast]
  · rw [convex_measure_eq_lem_4358, ConvexMeasureNs168.matrix_linear_le_lem_1914 D (by simp [IsArtinGaloisLtPred2, Int.ceil_neg]; omega),
      MatrixLinearNs1896.convex_measure_eq_lem_1444]
  · rw [convex_measure_eq_lem_4358, show D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 + 1) = 0 by simp [IsArtinGaloisLtPred2], ConvexMeasureNs168.matrix_linear_lt_lem_82,
      MatrixLinearNs1896.convex_measure_eq_lem_1444]
private theorem convex_measure_eq_lem_4964 (p : K × K) (j : ℕ) :
    (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j) = (D.matrixLinearDef_1052 (j + 1)).convex_measure_eq_lem_120 p := by
  rw [convex_measure_eq_lem_4358, ConvexMeasureNs168.matrix_linear_ne_zero_lem_478]
theorem sum_mem_lem_2044 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) = ∑ j ∈ Finset.range e, ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j)) := by
  simp only [convex_measure_eq_lem_4964, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, matrix_linear_eq_lem_7864, rho, Nat.add_one_sub_one]
  rw [Finset.sum_range_sub (fun j => ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 j)), CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2, sub_zero]
theorem sum_eq_lem_2154 {p : K × K} (hp : p ≠ 0) : (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem = ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem := by
  have h := (D.convex_measure_eq_lem_882 hp).integral_eq_lem_234
  have h' := D.sum_eq_lem_2284 0
  rw [zero_add] at h'
  simp only [Nat.cast_zero, zero_mul, zero_add] at h'
  rw [← D.sum_mem_lem_2044 hp, h', Finset.sum_add_distrib, ← Finset.sum_mul] at h
  simp only [PolynomialRingsNs1248, Nat.cast_sum] at h
  linarith
theorem sum_mem_lem_1246 {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.PolynomialRingsNs1248), ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 (e + 1)) =
    (norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) ^ 2 + (2 * D.PolynomialRingsNs1248 + 1) * ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem + D.PolynomialRingsNs1248 * (D.PolynomialRingsNs1248 + 1) * M.mass_2) / 2 := by
  have hI := D.convex_measure_eq_lem_882 hp
  have h1 :=
    ConvexMeasureNs168.sum_mem_lem_428 (fun j => ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j))) (2 * D.PolynomialRingsNs1248)
  simp only [← D.sum_mem_lem_2044 hp] at h1
  rw [h1, hI.finrank_abs_zmod_eq_lem, ← D.sum_eq_lem_2154 hp]
  have h2 := hI.integral_eq_lem_234
  have h3 : ∑ j ∈ Finset.range (2 * D.PolynomialRingsNs1248),
        ((2 * D.PolynomialRingsNs1248 : ℕ) - j : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j)) =
      (∑ j ∈ Finset.range (2 * D.PolynomialRingsNs1248),
          (2 * ((D.PolynomialRingsNs1248 : ℝ) - j) - 1) * ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j)) +
        (2 * D.PolynomialRingsNs1248 + 1) *
          ∑ j ∈ Finset.range (2 * D.PolynomialRingsNs1248), ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - j))) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [h3, ← h2]
  ring
set_option linter.unusedSectionVars false in
theorem tendsto_eq_lem_246 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) : Tendsto
    (fun e : ℕ => ConvexMeasureNs826.matrixLinearDef_900 (M := M) (𝔟.b e ⊓ D.polynomialRingsDef_1168 e) - (e - D.PolynomialRingsNs1248) * 𝔟.artinGaloisDef_56) atTop (𝓝 (D.IsInjSumEqPred2 𝔟)) := by
  have hq : ∑ v, 2 * D.R v = 2 * D.PolynomialRingsNs1248 := by rw [PolynomialRingsNs1248, Finset.mul_sum]
  have hj := 𝔟.tendsto_eq_of_matrix_det_lem D.g D.det D.IsMatrixLePred24 (fun v => 2 * D.R v) fun v => matrixDef_52 (D.z v) (D.R v)
  beta_reduce at hj
  rw [hq] at hj
  simp only [← det_eq_lem_26] at hj
  rw [← Filter.tendsto_add_atTop_iff_nat (2 * D.PolynomialRingsNs1248)]
  convert (hj.sub h.tendsto_prop_of_matrix_lem).sub_const (D.PolynomialRingsNs1248 * 𝔟.artinGaloisDef_56) using 1
  · funext e
    push_cast
    ring
  · simp only [IsInjSumEqPred2, MatrixLinearNs1896.matrixDef_630, Finset.sum_sub_distrib, ← Finset.sum_mul, PolynomialRingsNs1248, Nat.cast_sum]
    ring_nf
theorem convex_measure_le_lem_2606 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) {p : K × K} (hp : p ≠ 0) :
    D.IsInjSumEqPred2 𝔟 ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (𝔟.convex_measure_eq_lem_120 p)) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
  refine le_of_tendsto (D.tendsto_eq_lem_246 h) (eventually_atTop.2 ⟨2 * D.PolynomialRingsNs1248, fun e he => ?_⟩)
  have h1 := ConvexMeasureNs168.sum_mem_lem_1972 (D.convex_measure_eq_lem_882 hp) (𝔟.convex_measure_eq_lem_120 p) he
  have h2 := ConvexMeasureNs168.sum_le_lem_870 D 𝔟 hp e
  simp only [convex_measure_eq_lem_4964, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp] at h1
  linarith
private theorem convex_measure_eq_lem_3342 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p)) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) = ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) - (e - D.PolynomialRingsNs1248) * D.rho e := by
  have h1 :=
    ConvexMeasureNs168.sum_mem_lem_1972 (D.convex_measure_eq_lem_882 hp) ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p) (n := e + 2 * D.PolynomialRingsNs1248) (by omega)
  rw [Finset.sum_range_add] at h1
  have h2 : ∀ i ∈ Finset.range e,
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - i)) =
        ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - i)) := fun i hi => by
    rw [convex_measure_eq_lem_4964,
      inf_eq_right.2 (MatrixLinearNs1896.mono_le_lem_2 (ConvexMeasureNs168.matrix_linear_le_lem_606 D (by simp at hi; omega)) p)]
  have h3 : ∀ i ∈ Finset.range (2 * D.PolynomialRingsNs1248),
      ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p ⊓ (D.matrixLinearDef_38.convex_measure_eq_lem_120 p).step (D.PolynomialRingsNs1248 - (e + i : ℕ))) =
        D.rho e := fun i _ => by
    rw [convex_measure_eq_lem_4964, inf_eq_left.2 (MatrixLinearNs1896.mono_le_lem_2 (ConvexMeasureNs168.matrix_linear_le_lem_606 D (by omega)) p),
      MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, matrix_linear_eq_lem_7864]
  rw [Finset.sum_congr rfl h2, ← D.sum_mem_lem_2044 hp, Finset.sum_congr rfl h3, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, matrix_linear_eq_lem_7864] at h1
  push_cast at h1
  linarith
theorem convex_measure_eq_lem_5242 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.IsInjSumEqPred2 (D.matrixLinearDef_1052 e) = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p)) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
  refine le_antisymm (D.convex_measure_le_lem_2606 (D.matrix_linear_le_lem_1820 e) hp) ?_
  rw [D.convex_measure_eq_lem_3342 e hp]
  refine ge_of_tendsto (D.tendsto_eq_lem_246 (D.matrix_linear_le_lem_1820 e)) (eventually_atTop.2 ⟨e, fun n hn => ?_⟩)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : D.matrix_linear_le_lem_1634 e (e + j) ≤ (D.matrixLinearDef_1052 e).b (e + j) ⊓ D.polynomialRingsDef_1168 (e + j) :=
    le_inf (D.abs_le_lem_1786 (by omega)) (D.matrix_linear_ne_zero_lem_528 (by omega))
  have h2 := ConvexMeasureNs826.core_arithmetic_le_lem_1328 h1
  rw [D.matrix_linear_eq_lem_7590] at h2
  rw [matrix_linear_eq_lem_7864]
  push_cast
  linarith
theorem convex_measure_le_lem_3296 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) (h' : h_step_hyp_22880.ConvexMeasureNs128) :
    D.IsInjSumEqPred2 𝔟 + D.IsInjSumEqPred2 h_step_hyp_22880 ≤ D.IsInjSumEqPred2 (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880) + D.IsInjSumEqPred2 (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880) := by
  refine le_of_tendsto_of_tendsto' ((D.tendsto_eq_lem_246 h).add (D.tendsto_eq_lem_246 h'))
    ((D.tendsto_eq_lem_246 (h.core_arithmetic_eq_lem_224 h')).add (D.tendsto_eq_lem_246 (h.convex_measure_prop_lem_8 h'))) fun e => ?_
  have hm := ConvexMeasureNs826.convex_measure_eq_lem_6674 (𝔟.b e ⊓ D.polynomialRingsDef_1168 e) (h_step_hyp_22880.b e ⊓ D.polynomialRingsDef_1168 e)
  have h1 : 𝔟.b e ⊓ D.polynomialRingsDef_1168 e ⊔ h_step_hyp_22880.b e ⊓ D.polynomialRingsDef_1168 e ≤ (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).b e ⊓ D.polynomialRingsDef_1168 e :=
    sup_le (inf_le_inf_right _ (MatrixLinearNs1896.convex_measure_iff_lem.1 MatrixLinearNs1896.convex_measure_le_lem_1144 e))
      (inf_le_inf_right _ (MatrixLinearNs1896.convex_measure_iff_lem.1 MatrixLinearNs1896.sum_le_lem_1336 e))
  have h2 : 𝔟.b e ⊓ D.polynomialRingsDef_1168 e ⊓ (h_step_hyp_22880.b e ⊓ D.polynomialRingsDef_1168 e) = (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).b e ⊓ D.polynomialRingsDef_1168 e := by
    show _ = 𝔟.b e ⊓ h_step_hyp_22880.b e ⊓ D.polynomialRingsDef_1168 e
    exact (inf_inf_distrib_right _ _ _).symm
  have hr : ((e : ℝ) - D.PolynomialRingsNs1248) * (𝔟.core_arithmetic_eq_lem_224 h_step_hyp_22880).artinGaloisDef_56 + ((e : ℝ) - D.PolynomialRingsNs1248) * (𝔟.convex_measure_prop_lem_8 h_step_hyp_22880).artinGaloisDef_56 =
      ((e : ℝ) - D.PolynomialRingsNs1248) * 𝔟.artinGaloisDef_56 + ((e : ℝ) - D.PolynomialRingsNs1248) * h_step_hyp_22880.artinGaloisDef_56 := by
    rw [← mul_add, ← mul_add, MatrixLinearNs1896.convex_measure_le_lem_1330 h h']
  rw [h2] at hm
  linarith [ConvexMeasureNs826.core_arithmetic_le_lem_1328 h1]
theorem convex_measure_le_lem_1046 {N : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (D' : Data2 N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.convexMeasureDef_370 (D.z v)) {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) : D.IsInjSumEqPred2 𝔟 ≤ D'.IsInjSumEqPred2 (𝔟.core_arithmetic_le_of_poly_lem_2 d) := by
  obtain ⟨hf, hrk, -, -⟩ := 𝔟.tendsto_le_lem_58 d h
  have h_eq_hyp_1778 : D'.PolynomialRingsNs1248 = D.PolynomialRingsNs1248 := by simp [PolynomialRingsNs1248, hR]
  refine le_of_tendsto_of_tendsto' (D.tendsto_eq_lem_246 h) (D'.tendsto_eq_lem_246 hf) fun e => ?_
  rw [hrk, h_eq_hyp_1778]
  have hs : d.matrixLinearDef_1292 (Fin e) (𝔟.b e) ≤ (𝔟.core_arithmetic_le_of_poly_lem_2 d).b e :=
    CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 (fun e => d.matrixLinearDef_1292 (Fin e) (𝔟.b e)) e
  have h1 : d.matrixLinearDef_1292 _ (𝔟.b e ⊓ D.polynomialRingsDef_1168 e) ≤ (𝔟.core_arithmetic_le_of_poly_lem_2 d).b e ⊓ D'.polynomialRingsDef_1168 e :=
    ((d.matrixLinearDef_1292 _).mono.map_inf_le _ _).trans (inf_le_inf hs (convex_measure_le_lem_4294 d D D' hg hR hz e))
  linarith [ConvexMeasureNs826.core_arithmetic_le_lem_1328 h1, d.matrix_linear_eq_lem_8036 _ (𝔟.b e ⊓ D.polynomialRingsDef_1168 e)]
omit [Infinite K] in
private theorem integrable_sum_integral_lt_lem (c : CoreArithmeticNs2430 M) :
    Integrable (fun a => D.IsInjSumEqPred2 (c.step a) - if a < 0 then ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem else 0) ∧
      D.PolynomialRingsLemmasNs c = ∫ a, (D.IsInjSumEqPred2 (c.step a) - if a < 0 then ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem else 0) := by
  have hi : ∀ v, Integrable fun a =>
      (c.step a).matrixDef_630 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).integrable_integral_eq_of_tendsto_lem else 0 := fun v =>
    ConvexMeasureNs168.integrable_supp_integral_eq_lem c (fun 𝔟 : MatrixLinearNs1896 M => 𝔟.matrixDef_630 (D.g v) (D.z v) (D.R v))
      ((ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 (D.det v) (D.int v) ⊥).trans
        (by rw [FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]))
      ((ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 (D.det v) (D.int v) ⊤).trans (FilteredRingGrading.convex_measure_eq_lem_2104 _))
  have hd : Integrable fun a => (c.step a).matrix_linear_le_lem_12 := by
    simpa using
      ConvexMeasureNs168.integrable_supp_integral_eq_lem c MatrixLinearNs1896.matrix_linear_le_lem_12 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 ⊥).2 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 ⊤).2
  have he : ∀ a, D.IsInjSumEqPred2 (c.step a) - (if a < 0 then ∑ v, (D.z v).integrable_integral_eq_of_tendsto_lem else 0) =
      ∑ v, ((c.step a).matrixDef_630 (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).integrable_integral_eq_of_tendsto_lem else 0) -
        (c.step a).matrix_linear_le_lem_12 := by
    intro a
    split_ifs <;> simp [IsInjSumEqPred2, Finset.sum_sub_distrib, sub_right_comm]
  simp only [he]
  refine ⟨(integrable_finsetSum _ fun v _ => hi v).sub hd, ?_⟩
  rw [integral_sub (integrable_finsetSum _ fun v _ => hi v) hd,
    integral_finsetSum _ fun v _ => hi v]
  rfl
private theorem convex_measure_le_lem_4268 (c : CoreArithmeticNs2430 M) {p : K × K} (hp : p ≠ 0) :
    D.PolynomialRingsLemmasNs c ≤ tensorLiouvilleDef_126 (c.convex_measure_eq_lem_120 p) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := by
  obtain ⟨hi, he⟩ := D.integrable_sum_integral_lt_lem c
  obtain ⟨hi', matrix_linear_eq_zero_lem_1192⟩ := ConvexMeasureNs168.integrable_integral_le_lem_6 (c.convex_measure_eq_lem_120 p) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  rw [D.sum_eq_lem_2154 hp] at hi' matrix_linear_eq_zero_lem_1192
  rw [he, matrix_linear_eq_zero_lem_1192]
  refine integral_mono hi hi' fun a => ?_
  simp only [CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
  exact sub_le_sub_right (D.convex_measure_le_lem_2606 (c.deg a) hp) _
theorem convex_measure_le_lem_1108 (c : CoreArithmeticNs2430 M) : D.PolynomialRingsLemmasNs c ≤ c.convexMeasureDef_492 D.matrixLinearDef_38 :=
  ge_of_tendsto' (CoreArithmeticNs2430.tendsto_eq_lem_602 c D.matrixLinearDef_38) fun s => D.convex_measure_le_lem_4268 c (convex_measure_ne_zero_lem_80 s)
theorem convex_measure_eq_lem_2138 : D.PolynomialRingsLemmasNs D.matrixLinearDef_38 = D.matrixLinearDef_38.convexMeasureDef_492 D.matrixLinearDef_38 := by
  have hp : ((1 : K), (0 : K)) ≠ 0 := by simp
  refine le_antisymm (D.convex_measure_le_lem_1108 _) (le_of_eq ?_)
  rw [CoreArithmeticNs2430.matrix_linear_le_lem_1108 _ hp, ← convex_measure_eq_zero_lem_266, (D.integrable_sum_integral_lt_lem _).2,
    (ConvexMeasureNs168.integrable_integral_le_lem_6 _ _).2, D.sum_eq_lem_2154 hp]
  congr 1
  funext a
  rw [convex_measure_eq_lem_4358, ← D.convex_measure_eq_lem_5242 _ hp]
  rfl
end Data2
theorem sum_le_lem_362 (D D' : Data2 M k) (hg : D.g = D'.g) : D.matrixLinearDef_38.matrixDef_626 D'.matrixLinearDef_38 ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have hD : ∀ c : CoreArithmeticNs2430 M, D.PolynomialRingsLemmasNs c = ∑ v, c.convex_measure_le_lem_46 (D.g v) (D.z v) - c.matrix_linear_le_lem_12 := fun c => by
    rw [Data2.PolynomialRingsLemmasNs, Finset.sum_congr rfl fun v _ => (CoreArithmeticNs2430.matrix_linear_eq_lem_8522 (D.det v) c (D.int v)).symm]
  have hD' : ∀ c : CoreArithmeticNs2430 M, D'.PolynomialRingsLemmasNs c = ∑ v, c.convex_measure_le_lem_46 (D.g v) (D'.z v) - c.matrix_linear_le_lem_12 := fun c => by
    rw [Data2.PolynomialRingsLemmasNs,
      Finset.sum_congr rfl fun v _ => (CoreArithmeticNs2430.matrix_linear_eq_lem_8522 (D'.det v) c (D'.int v)).symm, hg]
  have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    CoreArithmeticNs2430.matrix_linear_le_lem_486 (D.det v) D.matrixLinearDef_38 D'.matrixLinearDef_38 (D.z v) (D'.z v)
  rw [← Finset.sum_mul] at hs
  simp only [Finset.sum_sub_distrib] at hs
  have a1 := hD D'.matrixLinearDef_38 ▸ D.convex_measure_le_lem_1108 D'.matrixLinearDef_38
  have a2 := hD' D.matrixLinearDef_38 ▸ D'.convex_measure_le_lem_1108 D.matrixLinearDef_38
  have a3 := hD D.matrixLinearDef_38 ▸ D.convex_measure_eq_lem_2138
  have polynomial_rings_le_lem_1128 := hD' D'.matrixLinearDef_38 ▸ D'.convex_measure_eq_lem_2138
  have hc := ConvexMeasureNs168.convex_measure_le_lem_1574 D.matrixLinearDef_38 D'.matrixLinearDef_38
  unfold CoreArithmeticNs2430.matrixDef_626 at hs ⊢
  exact ConvexMeasureNs168.convex_measure_le_lem_214 (Finset.sum_nonneg fun v _ => dist_nonneg) (by linarith)
theorem sum_le_lem_754 (D D' : Data2 M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) (D'.matrixLinearDef_38.convex_measure_eq_lem_120 p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine le_trans ?_ (sum_le_lem_362 D D' hg)
  refine Real.le_sqrt_of_sq_le ?_
  rw [abs_le_lem_16, ← CoreArithmeticNs2430.matrix_linear_le_lem_1108 _ hp, ← CoreArithmeticNs2430.matrix_linear_le_lem_1108 _ hp]
  linarith [CoreArithmeticNs2430.matrix_linear_ne_zero_lem_422 D.matrixLinearDef_38 D'.matrixLinearDef_38 hp]
theorem nat_deg_exists_lem_2 (D : Data2 M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, tensorLiouvilleDef_126 (D.z v) y ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) y := by
  have hS : ∀ S : M.Sub Unit,
      ∑ v, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (D.z v) ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) (D.matrixLinearDef_38.convex_measure_eq_lem_120 p) := fun S => by
    have := D.convex_measure_le_lem_2606 (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).1 hp
    rwa [Data2.IsInjSumEqPred2, (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 S).2, sub_zero, MatrixLinearNs1896.convex_measure_eq_lem_1444,
      Finset.sum_congr rfl fun v _ => ConvexMeasureNs168.convex_measure_eq_of_matrix_det_lem_30 (D.det v) (D.int v) S] at this
  have core_arithmetic_eq_lem_15176 := fun v => ConvexMeasureNs168.integrable_integral_le_lem_6 y (D.z v)
  obtain ⟨hi, he⟩ := ConvexMeasureNs168.integrable_integral_le_lem_6 y (D.matrixLinearDef_38.convex_measure_eq_lem_120 p)
  rw [convex_measure_eq_lem_500, he, Finset.sum_congr rfl fun v _ => (convex_measure_eq_lem_500 _ _).trans (core_arithmetic_eq_lem_15176 v).2,
    ← integral_finsetSum _ fun v _ => (core_arithmetic_eq_lem_15176 v).1]
  refine integral_mono (integrable_finsetSum _ fun v _ => (core_arithmetic_eq_lem_15176 v).1) hi fun a => ?_
  have := hS (y.step a)
  simp only [Finset.sum_sub_distrib, D.sum_eq_lem_2154 hp]
  split_ifs <;> simp <;> linarith
theorem convex_measure_eq_lem_2422 (D : Data2 M 2) (p : K × K) (hp : p ≠ 0) : D.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.z 0 ⊞₂ D.z 1 := by
  refine (FilteredRingGrading.convex_measure_eq_lem_494 (fun a b => ?_) ?_).symm
  · have h := ConvexMeasureNs168.sum_le_lem_1268 D ![a, b] p
    rw [Fin.sum_univ_two] at h
    refine le_trans (le_iInf fun v => ?_) h
    fin_cases v
    exacts [inf_le_left, inf_le_right]
  · rw [D.sum_eq_lem_2154 hp, Fin.sum_univ_two]
theorem convex_measure_eq_lem_6014 (D : Data2 M 1) (p : K × K) (hp : p ≠ 0) : D.matrixLinearDef_38.convex_measure_eq_lem_120 p = D.z 0 := by
  refine (FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) ?_).symm
  · simpa using ConvexMeasureNs168.sum_le_lem_1268 D (fun _ => a) p
  · rw [D.sum_eq_lem_2154 hp, Fin.sum_univ_one]
theorem convex_measure_eq_zero_lem_1014 (D : Data2 M 0) (p : K × K) (hp : p ≠ 0) : D.matrixLinearDef_38.convex_measure_eq_lem_120 p = 0 := by
  have hI := D.convex_measure_eq_lem_882 hp
  rw [show D.PolynomialRingsNs1248 = 0 by simp [Data2.PolynomialRingsNs1248]] at hI
  refine (FilteredRingGrading.convex_measure_le_lem_550 (fun a => ?_) ?_).symm
  · rw [FilteredRingGrading.convex_measure_ne_zero_lem_168]
    split_ifs with ha
    · exact hI.2.1.symm.trans_le ((D.matrixLinearDef_38.convex_measure_eq_lem_120 p).anti (by simpa using ha))
    · exact bot_le
  · rw [D.sum_eq_lem_2154 hp, FilteredRingGrading.convex_measure_eq_zero_lem_854]
    simp
end ConvexMeasureNs2026
end PlacedTensorLiouville
