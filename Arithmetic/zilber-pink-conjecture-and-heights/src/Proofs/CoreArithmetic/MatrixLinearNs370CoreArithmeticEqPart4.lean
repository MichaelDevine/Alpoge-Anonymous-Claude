module
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticNs3906Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticLePart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_eq_lem_9638 : (detDef_18 (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl

theorem core_arithmetic_eq_lem_15888 (a : K) : (detDef_18 (a : OnePoint K)).1 = !![1, 0; a, 1] := rfl

theorem matrix_eq_zero_lem_8 : detDef_18 (K := K) OnePoint.infty = convexMeasureDef_324 detDef_2 detDef_8 1 := by
  apply Subtype.ext
  rw [core_arithmetic_eq_lem_9638]
  change _ = (detDef_2 (1 : K)).1 * (detDef_8 (-1⁻¹ : K)).1 * (detDef_2 (1 : K)).1
  simp [detDef_2, detDef_8]

theorem matrix_exists_lem_72 (g : SpecialLinearGroup (Fin 2) K) : ((detDef_18 (artin_galois_eq_lem_56 (g 0 0) (g 1 0)))⁻¹ * g) 1 0 = 0 := by
  by_cases h : g 0 0 = 0
  · rw [show artin_galois_eq_lem_56 (g 0 0) (g 1 0) = OnePoint.infty by simp [artin_galois_eq_lem_56, h]]
    simp [core_arithmetic_eq_lem_9638, adjugate_fin_two, Matrix.mul_apply, h]
  · rw [show artin_galois_eq_lem_56 (g 0 0) (g 1 0) = ((g 1 0 / g 0 0 : K) : OnePoint K) by simp [artin_galois_eq_lem_56, h]]
    simp [core_arithmetic_eq_lem_15888, adjugate_fin_two, Matrix.mul_apply]
    field_simp
    ring

theorem core_arithmetic_eq_lem_12270 {s s' : OnePoint K} (h : s ≠ s') :
    ∃ g : SpecialLinearGroup (Fin 2) K, artin_galois_eq_lem_56 (g 0 0) (g 1 0) = s ∧ artin_galois_eq_lem_56 (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b =>
      exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [artin_galois_eq_lem_56], by simp [artin_galois_eq_lem_56]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨detDef_2 a, by simp [artin_galois_eq_lem_56, detDef_2], by simp [artin_galois_eq_lem_56, detDef_2]⟩
    | coe b =>
      have hab : b - a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b - a)⁻¹; a, (b - a)⁻¹ * b], by simp [det_fin_two]; field_simp⟩, ?_, ?_⟩
      · simp [artin_galois_eq_lem_56]
      · simp [artin_galois_eq_lem_56, hab]
        field_simp

theorem core_arithmetic_eq_zero_lem_410 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) : convexMeasureDef_570 u (0 : M.F) = 0 := ConvexMeasureNs826.convex_measure_eq_zero_lem_734 _ _

theorem core_arithmetic_eq_lem_23316 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} {T : M.Sub Unit} (h : Stab u.1 T) : convexMeasureDef_570 u (FilteredRingGrading.propIndicator T) = FilteredRingGrading.propIndicator T :=
  convex_measure_eq_lem_4248 fun a => by
    rw [FilteredRingGrading.convex_measure_le_lem_1502]
    split_ifs
    exacts [le_top, h, (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_1906 _).le]

theorem core_arithmetic_eq_lem_17006 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ) {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') : FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_570 u x) (convexMeasureDef_570 u x') := by
  unfold FilteredRingGrading.ConvexMeasureShiftNs at h ⊢
  rw [← convex_measure_eq_lem_6478, h, core_arithmetic_eq_zero_lem_410]

theorem core_arithmetic_prop_lem_2748 {u : M.toCoreArithmeticNs170.matrixLinearDef_1282ˣ} {x x' : M.F} {T : M.Sub Unit} (hT : Stab u.1 T)
    (h : FilteredRingGrading.ConvexMeasureShiftNs2 x x' T) : FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_570 u x) (convexMeasureDef_570 u x') T := by
  unfold FilteredRingGrading.ConvexMeasureShiftNs2 at h ⊢
  rw [← core_arithmetic_eq_lem_23316 hT, convex_measure_eq_lem_5900, convex_measure_eq_lem_5900]
  exact h
end PlacedTensorLiouville.MatrixLinearNs370
