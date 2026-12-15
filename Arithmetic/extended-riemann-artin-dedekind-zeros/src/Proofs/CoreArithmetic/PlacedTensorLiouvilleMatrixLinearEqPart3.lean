module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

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
  simpa using M.rel_map (1 : Matrix ι ι R) A B

theorem core_arithmetic_eq_lem_5254 (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (B ⊔ A) B = M.rel A B := by
  rw [sup_comm, matrix_linear_eq_lem_12718]

theorem matrix_linear_le_lem_34 {A B B' : M.toCoreArithmeticNs170.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.prop_fld_2318 A B, h, M.prop_fld_2318]

theorem convex_measure_le_lem_2076 {A A' : M.toCoreArithmeticNs170.Sub ι} (h : A ≤ A') (B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← matrix_linear_eq_lem_12718 M A, ← matrix_linear_eq_lem_12718 M A', M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem convex_measure_le_lem_3936 (A : M.toCoreArithmeticNs170.Sub ι) {B B' : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.prop_fld_2318 A B, ← M.prop_fld_2318 A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem matrix_linear_eq_of_matrix_lem_10 (t : Matrix κ ι R) (A : M.toCoreArithmeticNs170.Sub ι) (B : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.tensorLiouvilleDef_10 t) := by
  rw [← M.rel_map, matrix_linear_eq_lem_12718]

theorem core_arithmetic_eq_of_matrix_lem_388 (t : Matrix κ ι R) (A B : M.toCoreArithmeticNs170.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ tensorLiouvilleDef_10 t ⊥) := by
  rw [matrix_linear_eq_of_matrix_lem_10, ideal_eq_of_mvpoly_poly_lem]

theorem core_arithmetic_eq_of_matrix_lem_652 (t : Matrix κ ι R) {A B : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ tensorLiouvilleDef_10 t ⊥) := by
  rw [core_arithmetic_eq_of_matrix_lem_388]
  apply matrix_linear_le_lem_34
  rw [sup_comm B (A ⊓ _), inf_sup_assoc_of_le _ h, inf_left_idem, sup_comm]

theorem core_arithmetic_eq_of_matrix_lem_782 (t : Matrix κ ι R) {A B : M.toCoreArithmeticNs170.Sub ι} (h : B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t) + M.rel (A ⊓ tensorLiouvilleDef_10 t ⊥) B := by
  rw [core_arithmetic_eq_of_matrix_lem_652 M t h, M.rel_add le_sup_left (sup_le h inf_le_left), core_arithmetic_eq_lem_5254]

theorem core_arithmetic_eq_of_matrix_lem_630 (t : Matrix κ ι R) {A B : M.toCoreArithmeticNs170.Sub ι}
    (h : (A ⊔ B) ⊓ tensorLiouvilleDef_10 t ⊥ = ⊥) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [core_arithmetic_eq_of_matrix_lem_388]
  apply matrix_linear_le_lem_34
  conv_lhs => rw [← inf_of_le_left (le_sup_left : A ≤ A ⊔ B), inf_assoc, sup_comm B,
    ← inf_sup_assoc_of_le _ (le_sup_right : B ≤ A ⊔ B), h, bot_sup_eq]

theorem core_arithmetic_eq_of_matrix_lem_112 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A B : M.toCoreArithmeticNs170.Sub ι) : M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [core_arithmetic_eq_of_matrix_lem_388, core_arithmetic_eq_of_matrix_lem_10 h, sup_bot_eq]

private theorem core_arithmetic_eq_lem_7740 (X : M.toCoreArithmeticNs170.Sub ι) (Y Z : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (X.convex_measure_eq_lem_4092 Y) ((⊤ : M.toCoreArithmeticNs170.Sub ι).convex_measure_eq_lem_4092 Z) = M.rel Y Z := by
  rw [matrix_linear_eq_lem_10700 ⊤ Z, matrix_mem_lem, top_inf_eq, ← matrix_linear_eq_of_matrix_lem_10]
  congr
  ext y
  simp only [matrix_linear_iff_lem_948, matrix_linear_iff_lem_678]
  exact ⟨fun ⟨x, ⟨_, hx⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩

private theorem core_arithmetic_eq_lem_2682 (X W : M.toCoreArithmeticNs170.Sub ι) (Y : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (X.convex_measure_eq_lem_4092 Y) (W.convex_measure_eq_lem_4092 (⊤ : M.toCoreArithmeticNs170.Sub κ)) = M.rel X W := by
  rw [matrix_linear_eq_lem_10700 W ⊤, matrix_mem_lem, inf_top_eq, ← matrix_linear_eq_of_matrix_lem_10]
  congr
  ext y
  simp only [matrix_linear_iff_lem_948, matrix_linear_iff_lem_678]
  exact ⟨fun ⟨x, ⟨hx, _⟩, e⟩ => e ▸ hx, fun hy => ⟨Sum.elim y 0, ⟨hy, Y.1.zero_mem⟩, rfl⟩⟩

theorem core_arithmetic_eq_lem_420 (A B : M.toCoreArithmeticNs170.Sub ι) (A' B' : M.toCoreArithmeticNs170.Sub κ) :
    M.rel (A.convex_measure_eq_lem_4092 A') (B.convex_measure_eq_lem_4092 B') = M.rel A B + M.rel A' B' := by
  rw [← M.prop_fld_2318 (A.convex_measure_eq_lem_4092 A'), matrix_linear_eq_lem_5138,
    M.rel_add (matrix_linear_le_lem_498 le_rfl inf_le_left) (matrix_linear_le_lem_498 inf_le_left le_rfl),
    ← core_arithmetic_eq_lem_2682 M A B A', ← core_arithmetic_eq_lem_7740 M (A ⊓ B) A' B',
    ← M.prop_fld_2318 _ (B.convex_measure_eq_lem_4092 ⊤), ← M.prop_fld_2318 _ ((⊤ : M.toCoreArithmeticNs170.Sub ι).convex_measure_eq_lem_4092 B')]
  simp only [matrix_linear_eq_lem_5138, inf_top_eq]
end CoreArithmeticNs3730

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_le_lem_220 (A : M.Sub ι) : 0 ≤ matrixLinearDef_900 A := ENNReal.toReal_nonneg

theorem core_arithmetic_le_lem_1328 {A B : M.Sub ι} (h : A ≤ B) : matrixLinearDef_900 A ≤ matrixLinearDef_900 B := tendsto_mono_exists_lem_2.monotone h

theorem core_arithmetic_le_lem_3452 {A B : M.Sub ι} (h : A ≤ B) (h' : matrixLinearDef_900 B ≤ matrixLinearDef_900 A) : A = B :=
  h.eq_of_not_lt fun hl => (tendsto_mono_exists_lem_2 hl).not_ge h'

theorem core_arithmetic_le_lem_3296 {A B : M.Sub ι} (h : B ≤ A) : (M.rel A B).toReal = matrixLinearDef_900 A - matrixLinearDef_900 B := by
  unfold matrixLinearDef_900
  rw [M.rel_add bot_le h, ENNReal.toReal_add (core_arithmetic_ne_of_matrix_lem A B) (core_arithmetic_ne_of_matrix_lem B ⊥),
    add_sub_cancel_right]

theorem convex_measure_eq_lem_1834 {A B : M.Sub ι} (h : B ≤ A) : ConvexMeasureNs2062.convexMeasureDef_34 A B = matrixLinearDef_900 A - matrixLinearDef_900 B := by
  simp [ConvexMeasureNs2062.convexMeasureDef_34, h, convex_measure_eq_lem_1920]

theorem core_arithmetic_le_of_matrix_lem_80 (t : Matrix κ ι R) (A B : M.Sub ι) :
    ConvexMeasureNs2062.convexMeasureDef_34 (A.map t : M.Sub κ) (B.map t) +
      ConvexMeasureNs2062.convexMeasureDef_34 (A ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) (B ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) ≤ ConvexMeasureNs2062.convexMeasureDef_34 A B := by
  simp only [ConvexMeasureNs2062.convexMeasureDef_34, convex_measure_eq_lem_1920, ← CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2, inf_inf_inf_comm, inf_idem]
  linarith [convex_measure_eq_of_matrix_lem_64 t (A ⊔ B), convex_measure_eq_of_matrix_lem_64 t (A ⊓ B), core_arithmetic_le_lem_1328 (CoreArithmeticNs170.Sub.matrix_le_lem t A B),
    core_arithmetic_le_lem_1328 (M := M) (sup_le (inf_le_inf_right (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) (le_sup_left (b := B)))
      (inf_le_inf_right _ (le_sup_right (a := A))))]
end ConvexMeasureNs826

end PlacedTensorLiouville
