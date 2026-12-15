module

public import Proofs.MatrixLinear.TopWittSubspaceEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ApproxPart2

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
  rw [h.matrix_linear_eq_lem_3368.symm.convex_measure_le_lem_3684 (h.polynomial_rings_prop_lem_2038 y).symm (h.polynomial_rings_prop_lem_2038 x).symm, matrix_linear_eq_lem_9108 h x]; ring
theorem matrix_linear_eq_lem_2190 : norm_integral_eq_of_measurable_lem V' = norm_integral_eq_of_measurable_lem V := by
  rw [(convex_measure_eq_lem_916 h.matrix_linear_eq_lem_3368).1, convex_measure_eq_lem_2442]
theorem matrix_linear_eq_lem_906 (x y : M.F) : tensorLiouvilleDef_126 (c.convexMeasureDef_370 x ⊞₂ V') (c.convexMeasureDef_370 y ⊞₂ V') =
    tensorLiouvilleDef_126 (c.convexMeasureDef_370 x) (c.convexMeasureDef_370 y) - tensorLiouvilleDef_126 x V - tensorLiouvilleDef_126 y V + norm_integral_eq_of_measurable_lem V ^ 2 := by
  have o := h.matrix_linear_eq_lem_3368.symm
  have card_le_lem_444 := (h.polynomial_rings_prop_lem_2038 x).symm
  have matrix_linear_eventually_of_submodule_lem_4 := (h.polynomial_rings_prop_lem_2038 y).symm
  rw [o.convex_measure_le_lem_3684 matrix_linear_eventually_of_submodule_lem_4 (o.convex_measure_eq_lem_6714 card_le_lem_444 o.convex_measure_eq_lem_3640), convex_measure_eq_lem_500 _ (c.convexMeasureDef_370 y), o.convex_measure_le_lem_3684 card_le_lem_444 matrix_linear_eventually_of_submodule_lem_4,
    convex_measure_eq_lem_500 (c.convexMeasureDef_370 x ⊞₂ V') V', o.convex_measure_le_lem_3684 card_le_lem_444 o.convex_measure_eq_lem_3640, convex_measure_eq_zero_lem_266, matrix_linear_eq_lem_2190 h,
    convex_measure_eq_lem_500 V' (c.convexMeasureDef_370 x), matrix_linear_eq_lem_9108 h, matrix_linear_eq_lem_9108 h, convex_measure_eq_lem_500 (c.convexMeasureDef_370 y)]; ring
theorem matrix_linear_prop_lem_1128 {n n' x : M.F} (ho : FilteredRingGrading.ConvexMeasureShiftNs n n') (hV : FilteredRingGrading.WittSubspacePointsNs4 n n' V)
    (hx : FilteredRingGrading.WittSubspacePointsNs4 n n' x) :
    FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 n) (c.convexMeasureDef_370 n') ∧ FilteredRingGrading.WittSubspacePointsNs4 (c.convexMeasureDef_370 n) (c.convexMeasureDef_370 n') (c.convexMeasureDef_370 x ⊞₂ V') := by
  obtain ⟨o, -, matrix_linear_eventually_lem_148⟩ := convex_measure_prop_lem_1612 h ho hV
  exact ⟨o, o.convex_measure_eq_lem_6714 (convex_measure_eq_lem_402 c o hx).1 matrix_linear_eventually_lem_148⟩

end Shift

variable {p : ℕ} [Fact p.Prime] {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {Q : MatrixLinearNs2836 a} (hQ : Q.CoreArithmeticNs2236) {E B B' C : IsMultiplicativeSpectrumPoint p}
  [FiniteDimensional (ZMod p) E] (h : ConvexMeasureNs826.TensorLiouvilleNs98 c (witt_subspace_eq_lem_40 Q E) V') {u v : ArtinGaloisStruct14 p} {φ ψ : PolynomialRingsNs232 p}
include hQ h
theorem tensor_liouville_eq_lem_952 (le : B ≤ E) :
    norm_integral_eq_of_measurable_lem (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q B) ⊞₂ V') ^ 2 = cont_measurable_norm_eq_lem Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  rw [convex_measure_le_lem_3988, convex_measure_eq_lem_2442, matrix_linear_eq_lem_2190 h, finrank_zmod_ne_zero_lem hQ, finrank_zmod_ne_zero_lem hQ, matrix_linear_eq_lem_9108 h, finrank_zmod_eq_lem hQ le]
  ring
theorem finrank_zmod_le_lem (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    cont_measurable_norm_eq_lem Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      tensorLiouvilleDef_126 (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q B) ⊞₂ V') (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q B') ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have : FiniteDimensional (ZMod p) B' := finiteDimensional_of_le le'
  rw [matrix_linear_eq_lem_906 h, finrank_zmod_ne_zero_lem hQ, finrank_zmod_eq_lem hQ le, finrank_zmod_eq_lem hQ le']
  linarith [(finrank_zmod_le_lem_4 hQ hC hC').trans (convex_measure_le_lem_2206 c (witt_subspace_eq_lem_40 Q B) (witt_subspace_eq_lem_40 Q B'))]
theorem matrix_linear_le_lem_1976 (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) :
    0 ≤ tensorLiouvilleDef_126 (c.convexMeasureDef_370 (Q.F u)) (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q B) ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have hl : poly_eq_lem_2 u ≤ B := (span_singleton_le_iff_mem u B).mpr hu
  have h1 := finrank_zmod_eq_lem hQ hl
  have h2 := finrank_zmod_eq_lem hQ (hl.trans le)
  rw [matrix_linear_eq_lem_8068 hQ u0] at h1 h2; rw [core_arithmetic_eq_lem_9036 h]
  linarith [convex_measure_le_lem_2206 c (Q.F u) (witt_subspace_eq_lem_40 Q B)]
theorem tensor_liouville_eventually_lem_10 (hu : u ∈ E) (hφ : φ u ≠ 0) :
    FilteredRingGrading.ConvexMeasureShiftNs (c.convexMeasureDef_370 (Q.F u)) (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have hd : u ∉ E ⊓ LinearMap.ker φ := fun m => hφ m.2
  have u0 : u ≠ 0 := fun e => hφ (e ▸ map_zero φ)
  have hsum := matrix_linear_ne_zero_of_zmod_lem_18 hQ hd
  rw [matrix_linear_eq_lem_4916 hu hφ] at hsum
  have hdim := finrank_zmod_eq_lem_8 (B := E) hu hφ
  have h0 := (matrix_linear_eq_zero_of_zmod_lem_12 Q _).matrix_linear_eq_zero_lem_1342 hQ hd
  have hu1 := finrank_zmod_eq_lem hQ ((span_singleton_le_iff_mem u E).2 hu)
  rw [matrix_linear_eq_lem_8068 hQ u0, finrank_span_singleton u0] at hu1
  have h_step_hyp_19934 : tensorLiouvilleDef_126 (witt_subspace_eq_lem_40 Q E) (Q.F u ⊞₂ witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ)) =
      tensorLiouvilleDef_126 (witt_subspace_eq_lem_40 Q E) (Q.F u) + tensorLiouvilleDef_126 (witt_subspace_eq_lem_40 Q E) (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ)) := by
    rw [← hsum, convex_measure_eq_zero_lem_266, finrank_zmod_ne_zero_lem hQ, convex_measure_eq_lem_500 _ (Q.F u), hu1, convex_measure_eq_lem_500 (witt_subspace_eq_lem_40 Q E),
      finrank_zmod_eq_lem hQ inf_le_left, hdim]; ring
  have hip : tensorLiouvilleDef_126 (c.convexMeasureDef_370 (Q.F u)) (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ))) = 0 := by
    simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, convex_measure_eq_lem_2442, h.convex_measure_eq_lem_4656 h_step_hyp_19934]
    simpa [CoreArithmeticNs3666.tensorLiouvilleDef_126] using h0
  refine convex_measure_eq_zero_lem_138 ?_ ?_
  · rw [← pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero, tensor_liouville_eq_lem_952 hQ h inf_le_left,
      convex_measure_eq_lem_2442, matrix_linear_eq_lem_3124 Q u0, hdim]; ring
  · rw [core_arithmetic_eq_lem_9036 h, hip, convex_measure_eq_lem_2442, matrix_linear_eq_lem_3124 Q u0, hu1]; simp
theorem tensor_liouville_eq_zero_lem_12 (hu : u ∈ E) (core_arithmetic_eq_lem_15176 : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    tensorLiouvilleDef_126 (c.convexMeasureDef_370 (Q.F u)) (c.convexMeasureDef_370 (Q.F v)) = 0 ∧
      tensorLiouvilleDef_126 (c.convexMeasureDef_370 (Q.F u)) (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have ha := (matrix_linear_le_lem_1130 Q u0 fun e : v = 0 => h₁ (e ▸ map_zero ψ)).trans
    (convex_measure_le_lem_2206 c (Q.F u) (Q.F v))
  have hb := matrix_linear_le_lem_1976 hQ h inf_le_left (⟨hu, h₀⟩ : u ∈ E ⊓ LinearMap.ker ψ) u0
  have hs := (tensor_liouville_eventually_lem_10 hQ h core_arithmetic_eq_lem_15176 h₁).convex_measure_iff_lem_230 (c.convexMeasureDef_370 (Q.F u))
  constructor <;> linarith
theorem tensor_liouville_eq_zero_lem_66 (hu : u ∈ E) (core_arithmetic_eq_lem_15176 : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    tensorLiouvilleDef_126 (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V')
             (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂
          (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have hu' : u ∈ E ⊓ LinearMap.ker ψ := ⟨hu, h₀⟩
  have h_diff_hyp_18 := finrank_zmod_eq_lem_8 (B := E) hu hφ
  have h_eq_hyp_6418 := finrank_zmod_eq_lem_8 (B := E) core_arithmetic_eq_lem_15176 h₁
  have discrDef_14 := finrank_zmod_eq_lem_8 hu' hφ
  obtain ⟨h_step_hyp_9190, h_eq_hyp_9542⟩ : E ⊓ LinearMap.ker φ ≤ E ∧ E ⊓ LinearMap.ker ψ ≤ E := ⟨inf_le_left, inf_le_left⟩
  have h_step_hyp_906 : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := inf_le_left.trans h_eq_hyp_9542
  have h_le_hyp_12708 := le_inf h_step_hyp_906 (inf_le_right : _ ≤ LinearMap.ker φ)
  have lo := finrank_zmod_le_lem hQ h h_step_hyp_9190 h_eq_hyp_9542 h_le_hyp_12708 inf_le_left
  have a1 := finrank_zmod_le_lem hQ h h_step_hyp_906 h_step_hyp_9190 le_rfl h_le_hyp_12708
  have a2 := finrank_zmod_le_lem hQ h h_step_hyp_906 h_eq_hyp_9542 le_rfl inf_le_left
  have n1 := tensor_liouville_eq_lem_952 hQ h h_step_hyp_906
  have polynomial_rings_not_lem_24 := tensor_liouville_eq_lem_952 hQ h h_step_hyp_9190
  have convexMeasureDef_106 := tensor_liouville_eq_lem_952 hQ h h_eq_hyp_9542
  have hs := (tensor_liouville_eventually_lem_10 hQ h hu hφ).convex_measure_iff_lem_230 (c.convexMeasureDef_370 (witt_subspace_eq_lem_40 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  have h0 := (tensor_liouville_eq_zero_lem_12 hQ h hu core_arithmetic_eq_lem_15176 (fun e => hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [eq_sub_of_add_eq discrDef_14.symm, eq_sub_of_add_eq h_diff_hyp_18.symm,
    eq_sub_of_add_eq h_eq_hyp_6418.symm] at lo a1 a2 n1 polynomial_rings_not_lem_24 convexMeasureDef_106
  rw [convex_measure_eq_lem_500] at h0; rw [h0, zero_add, convex_measure_eq_lem_500] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (convex_measure_eq_lem_7478 (le_of_pow_le_pow_left₀ two_ne_zero (convex_measure_eq_zero_lem_728 _) ?_) ?_).symm⟩
  · rw [n1, convex_measure_le_lem_3988]; linarith
  · rw [convex_measure_le_lem_3988]; linarith

end PlacedTensorLiouville.MatrixLinearNs370.Top
