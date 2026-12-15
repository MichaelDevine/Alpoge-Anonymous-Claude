module

public import Proofs.MatrixLinear.TopWittSubspaceEq
public import Proofs.ConvexMeasure.MatrixLinearNs370Approx

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Top
open CoreArithmeticNs3666
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K} {c : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V' : N.F}

section Shift
variable {V : M.F} (h : ConvexMeasureNs826.TensorLiouvilleNs98 c V V')
include h
theorem matrix_linear_eq_lem_9108 (x : M.F) : tensorLiouvilleDef_126 (c.convexMeasureDef_370 x) V' = -tensorLiouvilleDef_126 x V := by
  linarith [(h.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (h.polynomial_rings_prop_lem_2038 x), h.integral_eq_lem_164 x]
theorem core_arithmetic_eq_lem_9036 (x y : M.F) : tensorLiouvilleDef_126 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 y ⊞₂ V') = tensorLiouvilleDef_126 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 y) - tensorLiouvilleDef_126 x V := by
  rw [h.matrix_linear_eq_lem_3368.symm.convex_measure_le_lem_3684 (h.polynomial_rings_prop_lem_2038 y).symm (h.polynomial_rings_prop_lem_2038 x).symm, matrix_linear_eq_lem_9108 h, sub_eq_add_neg]
theorem matrix_linear_eq_lem_2190 : norm_integral_eq_of_measurable_lem V' = norm_integral_eq_of_measurable_lem V := (convex_measure_eq_lem_916 h.matrix_linear_eq_lem_3368).1.trans (convex_measure_eq_lem_2442 c V)
theorem matrix_linear_eq_lem_906 (x y : M.F) :
    tensorLiouvilleDef_126 (c.convexMeasureDef_370 x ⊞₂ V') (c.convexMeasureDef_370 y ⊞₂ V') = tensorLiouvilleDef_126 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 y) - tensorLiouvilleDef_126 x V - tensorLiouvilleDef_126 y V + norm_integral_eq_of_measurable_lem V ^ 2 := by
  have low := h.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_6714 (h.polynomial_rings_prop_lem_2038 x).symm h.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_3640
  rw [h.matrix_linear_eq_lem_3368.symm.convex_measure_le_lem_3684 (h.polynomial_rings_prop_lem_2038 y).symm low, convex_measure_eq_lem_500, core_arithmetic_eq_lem_9036 h, convex_measure_eq_lem_500 _ V', convex_measure_eq_lem_5090, matrix_linear_le_lem_970, matrix_linear_eq_lem_2190 h,
    convex_measure_eq_lem_500 V', matrix_linear_eq_lem_9108 h, convex_measure_eq_lem_500]
  ring
theorem matrix_linear_prop_lem_1128 {n n' x : M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs n n') (hV : FilteredRingGrading.WittSubspacePointsNs4 n n' V) (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x) :
    FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 n) (c.convexMeasureDef_370 n') ∧ FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 n) (c.convexMeasureDef_370 n') (c.convexMeasureDef_370 x ⊞₂ V') := by
  obtain ⟨matrix_linear_eq_lem_3368, -, abs_le_lem_984⟩ := convex_measure_prop_lem_1612 h ho hV
  exact ⟨matrix_linear_eq_lem_3368, matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (convex_measure_eq_lem_402 c matrix_linear_eq_lem_3368 hx).1 abs_le_lem_984⟩
end Shift

variable {p : ℕ} [Fact p.Prime] {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {Q : MatrixLinearNs2836 a} (hQ : Q.CoreArithmeticNs2236) {E B B' C : IsMultiplicativeSpectrumPoint p}
  [FiniteDimensional (ZMod p) E] (h : ConvexMeasureNs826.TensorLiouvilleNs98 c (witt_subspace_eq_lem_40 Q E) V') {u v : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p}
include hQ h

theorem tensor_liouville_eq_lem_952 (le : B ≤ E) :
    norm_integral_eq_of_measurable_lem (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q B) ⊞₂ V') ^ 2 = cont_measurable_norm_eq_lem Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← convex_measure_eq_zero_lem_266, matrix_linear_eq_lem_906 h, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_2442, finrank_zmod_ne_zero_lem hQ, finrank_zmod_ne_zero_lem hQ, finrank_zmod_eq_lem hQ le]
  ring
theorem finrank_zmod_le_lem (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    cont_measurable_norm_eq_lem Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      tensorLiouvilleDef_126 (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q B) ⊞₂ V') (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [matrix_linear_eq_lem_906 h, finrank_zmod_ne_zero_lem hQ, finrank_zmod_eq_lem hQ le, finrank_zmod_eq_lem hQ le']
  linarith [finrank_zmod_le_lem_4 hQ hC hC', convex_measure_le_lem_2206 c (witt_subspace_eq_lem_40 Q B) (witt_subspace_eq_lem_40 Q B')]
theorem matrix_linear_le_lem_1976 (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) : 0 ≤ tensorLiouvilleDef_126 (c.convexMeasureDef_370 (Q.F u)) (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have sub : poly_eq_lem_2 u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [core_arithmetic_eq_lem_9036 h, ← matrix_linear_eq_lem_8068 hQ u0, finrank_zmod_eq_lem hQ (sub.trans le), ← finrank_zmod_eq_lem hQ sub]
  exact sub_nonneg.2 (convex_measure_le_lem_2206 c _ _)
theorem tensor_liouville_eventually_lem_10 (hu : u ∈ E) (hφ : φ u ≠ 0) :
    FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 (Q.F u)) (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have out : u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum : Q.F u ⊞₂ witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ) = witt_subspace_eq_lem_40 Q E := by rw [← matrix_linear_ne_zero_of_zmod_lem_18 hQ out, matrix_linear_eq_lem_4916 hu hφ]
  have core_arithmetic_ne_zero_lem_468 : c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q E) = c.convexMeasureDef_370 (Q.F u) ⊞₂ c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ)) := by
    have u0 := zmod_exists_lem_38 out
    have sub : poly_eq_lem_2 u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine FilteredRingGrading.convex_measure_eq_lem_4706 _ _ _ (h.convex_measure_eq_lem_4656 ?_)
    rw [sum, ← matrix_linear_eq_lem_8068 hQ u0, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 _ (witt_subspace_eq_lem_40 Q (poly_eq_lem_2 u)), convex_measure_eq_lem_500 (witt_subspace_eq_lem_40 Q E), finrank_zmod_ne_zero_lem hQ,
      finrank_zmod_eq_lem hQ sub, finrank_zmod_eq_lem hQ inf_le_left, finrank_span_singleton u0, finrank_zmod_eq_lem_8 hu hφ]
    push_cast
    ring
  rw [FilteredRingGrading.ConvexMeasureShiftNs, ← h.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_1594 (h.polynomial_rings_prop_lem_2038 _).symm (h.polynomial_rings_prop_lem_2038 _).symm, ← core_arithmetic_ne_zero_lem_468]
  exact h.matrix_linear_eq_lem_3368
theorem tensor_liouville_eq_zero_lem_12 (hu : u ∈ E) (core_arithmetic_eq_lem_15176 : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    tensorLiouvilleDef_126 (c.convexMeasureDef_370 (Q.F u)) (c.convexMeasureDef_370 (Q.F v)) = 0 ∧
      tensorLiouvilleDef_126 (c.convexMeasureDef_370 (Q.F u)) (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have h₂ := (tensor_liouville_eventually_lem_10 hQ h core_arithmetic_eq_lem_15176 h₁).convex_measure_iff_lem_230 (c.convexMeasureDef_370 (Q.F u))
  have h₃ := matrix_linear_le_lem_1976 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (matrix_linear_le_lem_1130 Q u0 fun e => h₁ (by rw [e, map_zero])).trans (convex_measure_le_lem_2206 c _ (Q.F v))
  constructor <;> linarith
theorem tensor_liouville_eq_zero_lem_66 (hu : u ∈ E) (core_arithmetic_eq_lem_15176 : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    tensorLiouvilleDef_126 (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂ (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have d₁ := finrank_zmod_eq_lem_8 hu hφ
  have d₂ := finrank_zmod_eq_lem_8 core_arithmetic_eq_lem_15176 h₁
  have d₃ := finrank_zmod_eq_lem_8 (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := finrank_zmod_le_lem hQ h inf_le_left inf_le_left l₁ l₂
  have le := (tensor_liouville_eventually_lem_10 hQ h hu hφ).convex_measure_iff_lem_230 (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  rw [convex_measure_eq_lem_500, (tensor_liouville_eq_zero_lem_12 hQ h hu core_arithmetic_eq_lem_15176 (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, convex_measure_eq_lem_500] at le
  have n₁ := tensor_liouville_eq_lem_952 hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := tensor_liouville_eq_lem_952 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := tensor_liouville_eq_lem_952 hQ h l₃
  have p₁ := finrank_zmod_le_lem hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := finrank_zmod_le_lem hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E : ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ) : ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ) : ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ) : ℝ) = m₃ at *
  obtain rfl : m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (convex_measure_eq_lem_7478 (le_of_sq_le_sq ?_ (convex_measure_eq_zero_lem_728 _)) ?_).symm⟩ <;> rw [convex_measure_le_lem_3988 (_ ⊞₂ V'), zero] <;> linarith

end PlacedTensorLiouville.MatrixLinearNs370.Top
