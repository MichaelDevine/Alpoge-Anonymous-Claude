module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSub
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrix76

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3730
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

theorem matrix_linear_eq_zero_lem_1078 (A : M.toCoreArithmeticNs170.Sub ι) : M.rel A A = 0 := M.convex_measure_eq_zero_lem_766 le_rfl
theorem matrix_linear_eq_lem_12718 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.matrix_eq_lem, matrix_eq_lem_2506] using M.rel_map 1 A B
theorem core_arithmetic_eq_lem_5254 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, matrix_linear_eq_lem_12718]
theorem matrix_linear_le_lem_34 {A B B' : M.toCoreArithmeticNs170.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.prop_fld_2318, h, M.prop_fld_2318]
theorem convex_measure_le_lem_2076 {A A' : M.toCoreArithmeticNs170.Sub ι} (h : A ≤ A') (B : M.toCoreArithmeticNs170.Sub ι) : M.rel A B ≤ M.rel A' B := by
  simpa [M.convex_measure_eq_zero_lem_766 h] using M.convex_measure_le_lem_2974 A A' B
theorem convex_measure_le_lem_3936 (A : M.toCoreArithmeticNs170.Sub ι) {B B' : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  simpa [M.convex_measure_eq_zero_lem_766 h] using M.convex_measure_le_lem_2974 A B B'
theorem matrix_linear_eq_of_matrix_lem_10 (t : Matrix κ ι R) (A : M.toCoreArithmeticNs170.Sub ι) (B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.tensorLiouvilleDef_10 t) := by rw [← M.rel_map, matrix_linear_eq_lem_12718]
theorem core_arithmetic_eq_of_matrix_lem_388 (t : Matrix κ ι R) (A B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ tensorLiouvilleDef_10 t ⊥) := by rw [matrix_linear_eq_of_matrix_lem_10, ideal_eq_of_mvpoly_poly_lem]
theorem core_arithmetic_eq_of_matrix_lem_652 (t : Matrix κ ι R) {A B : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ tensorLiouvilleDef_10 t ⊥) := by
  rw [core_arithmetic_eq_of_matrix_lem_388, ← M.prop_fld_2318, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
theorem core_arithmetic_eq_of_matrix_lem_782 (t : Matrix κ ι R) {A B : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ tensorLiouvilleDef_10 t ⊥) B := by
  rw [M.core_arithmetic_eq_of_matrix_lem_652 t h, M.rel_add (le_sup_left : B ≤ B ⊔ A ⊓ tensorLiouvilleDef_10 t ⊥) (sup_le h inf_le_left),
    core_arithmetic_eq_lem_5254]
theorem core_arithmetic_eq_of_matrix_lem_630 (t : Matrix κ ι R) {A B : M.toCoreArithmeticNs170.Sub ι} (h : (A ⊔ B) ⊓ tensorLiouvilleDef_10 t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← matrix_linear_eq_lem_12718, ← Sub.core_arithmetic_prop_of_matrix_lem_2, M.core_arithmetic_eq_of_matrix_lem_652 t le_sup_right, h, sup_bot_eq, matrix_linear_eq_lem_12718]
theorem core_arithmetic_eq_of_matrix_lem_112 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B :=
  M.core_arithmetic_eq_of_matrix_lem_630 t (by rw [core_arithmetic_eq_of_matrix_lem_10 h, inf_bot_eq])
theorem core_arithmetic_eq_lem_420 (A B : M.toCoreArithmeticNs170.Sub ι) (A' B' : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.convex_measure_eq_lem_4092 A') (B.convex_measure_eq_lem_4092 B') = M.rel A B + M.rel A' B' := by
  have hl : ∀ (X : M.toCoreArithmeticNs170.Sub ι) (X' : M.toCoreArithmeticNs170.Sub κ), (X.convex_measure_eq_lem_4092 X').map (matrixDef_76 R Sum.inl) = X := fun X X' =>
    submodule_iff_lem_212 fun y => by
      simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, core_arithmetic_iff_lem_188]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr : ∀ (X : M.toCoreArithmeticNs170.Sub ι) (X' : M.toCoreArithmeticNs170.Sub κ), (X.convex_measure_eq_lem_4092 X').map (matrixDef_76 R Sum.inr) = X' := fun X X' =>
    submodule_iff_lem_212 fun y => by
      simp only [polynomial_rings_iff_lem_6, matrix_linear_iff_lem_678, core_arithmetic_iff_lem_188]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁ : M.rel (A.convex_measure_eq_lem_4092 A') ((A ⊓ B).convex_measure_eq_lem_4092 A') = M.rel A B := by
    rw [← hl A A', matrix_linear_eq_of_matrix_lem_10, hl]
    refine M.matrix_linear_le_lem_34 (submodule_iff_lem_212 fun x => ?_)
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, matrix_linear_iff_of_matrix_lem, core_arithmetic_iff_lem_188]
    tauto
  have h₂ : M.rel ((A ⊓ B).convex_measure_eq_lem_4092 A') ((A ⊓ B).convex_measure_eq_lem_4092 (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', matrix_linear_eq_of_matrix_lem_10, hr]
    refine M.matrix_linear_le_lem_34 (submodule_iff_lem_212 fun x => ?_)
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_678, matrix_linear_iff_of_matrix_lem, core_arithmetic_iff_lem_188]
    tauto
  rw [← M.prop_fld_2318, matrix_linear_eq_lem_5138, M.rel_add (matrix_linear_le_lem_498 le_rfl inf_le_left) (matrix_linear_le_lem_498 inf_le_left le_rfl), h₁, h₂]
end CoreArithmeticNs3730

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem matrix_le_lem_220 (A : M.Sub ι) : 0 ≤ matrixLinearDef_900 A := ENNReal.toReal_nonneg
theorem core_arithmetic_le_lem_1328 {A B : M.Sub ι} (h : A ≤ B) : matrixLinearDef_900 A ≤ matrixLinearDef_900 B := tendsto_mono_exists_lem_2.monotone h
theorem core_arithmetic_le_lem_3452 {A B : M.Sub ι} (h : A ≤ B) (h' : matrixLinearDef_900 B ≤ matrixLinearDef_900 A) : A = B :=
  h.eq_or_lt.resolve_right fun hlt => (tendsto_mono_exists_lem_2 hlt).not_ge h'
theorem core_arithmetic_le_lem_3296 {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = matrixLinearDef_900 A - matrixLinearDef_900 B := by
  rw [matrixLinearDef_900, M.rel_add (bot_le : ⊥ ≤ B) h, ENNReal.toReal_add (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_ne_of_matrix_lem _ _), matrixLinearDef_900,
    add_sub_cancel_right]
theorem convex_measure_eq_lem_1834 {A B : M.Sub ι} (h : B ≤ A) : ConvexMeasureNs2062.convexMeasureDef_34 A B = matrixLinearDef_900 A - matrixLinearDef_900 B := by
  rw [ConvexMeasureNs2062.convexMeasureDef_34, sup_eq_left.2 h, inf_eq_right.2 h, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]
theorem core_arithmetic_le_of_matrix_lem_80 (t : Matrix κ ι R) (A B : M.Sub ι) :
    ConvexMeasureNs2062.convexMeasureDef_34 (A.map t : M.Sub κ) (B.map t) + ConvexMeasureNs2062.convexMeasureDef_34 (A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) (B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) ≤
      ConvexMeasureNs2062.convexMeasureDef_34 A B := by
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, convex_measure_eq_lem_1920]
  have h₁ := convex_measure_eq_of_matrix_lem_64 t (A ⊔ B)
  have h₂ := convex_measure_eq_of_matrix_lem_64 t (A ⊓ B)
  have h₃ := core_arithmetic_le_lem_1328 (M := M) (CoreArithmeticNs170.Sub.matrix_le_lem t A B)
  have h₄ : matrixLinearDef_900 (A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ ⊔ B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) ≤ matrixLinearDef_900 ((A ⊔ B) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) :=
    core_arithmetic_le_lem_1328 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end ConvexMeasureNs826

end PlacedTensorLiouville
