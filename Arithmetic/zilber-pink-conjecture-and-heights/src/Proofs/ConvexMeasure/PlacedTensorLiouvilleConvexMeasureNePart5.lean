module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart85
import Proofs.CoreArithmetic.CoreArithmeticNs926PiConvexMeasureNePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R]
theorem convex_measure_ne_zero_lem_16 (M : ConvexMeasureNs826.{u} R) (c : ℝ≥0) : ConvexMeasureStruct74 M.toCoreArithmeticNs170 fun A B => c * M.rel A B :=
  CoreArithmeticNs926.convex_measure_ne_zero_lem_16 M.toCoreArithmeticNs3730 c
theorem convex_measure_eq_lem_2410 (M : ConvexMeasureNs826.{u} R) (c : ℝ≥0) (hc : c ≠ 0) :
    ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 M.toCoreArithmeticNs170 (fun A B => c * M.rel A B) (convex_measure_ne_zero_lem_16 M c)) :=
  CoreArithmeticNs926.convex_measure_eq_lem_2410 M c hc _
def mvpolyPolyDegDef (M : ConvexMeasureNs826.{u} R) (c : ℝ≥0) (hc : c ≠ 0) : ConvexMeasureNs826.{u} R :=
  ConvexMeasureNs826.convexMeasureDef_16 (CoreArithmeticNs3730.convexMeasureDef_16 M.toCoreArithmeticNs170 (fun A B => c * M.rel A B) (convex_measure_ne_zero_lem_16 M c))
    (convex_measure_eq_lem_2410 M c hc)
theorem convex_measure_prop_lem_1324 (M : ConvexMeasureNs826.{u} R) (c : ℝ≥0) (hc : c ≠ 0) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    matrixLinearDef_900 (M := M.mvpolyPolyDegDef c hc) S = c * matrixLinearDef_900 S :=
  ENNReal.toReal_mul.trans (congrArg (· * _) (ENNReal.coe_toReal c))
end ConvexMeasureNs826

namespace CoreArithmeticNs3872
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3872.{u} R) {κ : Type} [Fintype κ] (A B : M.toCoreArithmeticNs170.Sub κ)
  (hBA : B ≤ A)
theorem convex_measure_eq_lem_3138 : ConvexMeasureStruct74 (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA) fun S T =>
    M.rel (⟨CoreArithmeticNs170.submoduleSubmoduleDef_12 A B S.1, S.2⟩ : M.toCoreArithmeticNs170.Sub (_ × κ)) ⟨CoreArithmeticNs170.submoduleSubmoduleDef_12 A B T.1, T.2⟩ :=
  CoreArithmeticNs926.convex_measure_eq_lem_3138 M.toCoreArithmeticNs3730 A B hBA
theorem convex_measure_eq_lem_6876 (h : M.rel A B ≠ ∞) : ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA) (fun S T =>
    M.rel (⟨CoreArithmeticNs170.submoduleSubmoduleDef_12 A B S.1, S.2⟩ : M.toCoreArithmeticNs170.Sub (_ × κ)) ⟨CoreArithmeticNs170.submoduleSubmoduleDef_12 A B T.1, T.2⟩)
    (convex_measure_eq_lem_3138 M A B hBA)) :=
  CoreArithmeticNs926.convex_measure_eq_lem_6876 M A B hBA h _
def cont_measurable_norm_eq_lem (h : M.rel A B ≠ ∞) : ConvexMeasureNs826.{u} R := ConvexMeasureNs826.convexMeasureDef_16 (CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.cont_measurable_norm_eq_lem A B hBA) (fun S T =>
    M.rel (⟨CoreArithmeticNs170.submoduleSubmoduleDef_12 A B S.1, S.2⟩ : M.toCoreArithmeticNs170.Sub (_ × κ)) ⟨CoreArithmeticNs170.submoduleSubmoduleDef_12 A B T.1, T.2⟩)
    (convex_measure_eq_lem_3138 M A B hBA))
  (convex_measure_eq_lem_6876 M A B hBA h)
variable {M A B hBA} {h : M.rel A B ≠ ∞} {ι ι' : Type} [Fintype ι] [Fintype ι']
def lift (S : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι) : M.toCoreArithmeticNs170.Sub (ι × κ) := CoreArithmeticNs170.matrixLinearDef_156 (hBA := hBA) S
def tensor_liouville_le_lem_2 (hBA : B ≤ A) (h : M.rel A B ≠ ∞) (X : M.toCoreArithmeticNs170.Sub (ι × κ)) : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι :=
  CoreArithmeticNs170.matrixLinearDef_1050 hBA X
theorem convex_measure_iff_lem_162 (S T : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι) :
    (M.cont_measurable_norm_eq_lem A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
theorem inj_iff_lem {S T : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι} : lift S ≤ lift T ↔ S ≤ T := CoreArithmeticNs170.matrix_linear_iff_lem_46
theorem inj_eq_lem_8 : Function.Injective (lift : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (inj_iff_lem.1 e.le) (inj_iff_lem.1 e.ge)
theorem submodule_eq_lem_6 (S T : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι) : lift (S ⊓ T) = lift S ⊓ lift T :=
  CoreArithmeticNs170.matrix_linear_eq_lem_3242 S T
theorem convex_measure_eq_lem_76 (S T : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι) : lift (S ⊔ T) = lift S ⊔ lift T :=
  CoreArithmeticNs170.matrix_linear_eq_lem_6420 S T
theorem matrix_linear_eq_lem_76 : lift (⊤ : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι) = A.polynomial_rings_eq_lem_4394 ι := CoreArithmeticNs170.matrix_linear_eq_lem_5642
theorem convex_measure_eq_lem_102 : lift (⊥ : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι) = B.polynomial_rings_eq_lem_4394 ι := CoreArithmeticNs170.matrix_eq_lem_2008
open Classical in
theorem matrix_eq_lem_4 (t : Matrix ι' ι R) (S : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι) :
    lift (S.map t : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊔ B.polynomial_rings_eq_lem_4394 ι' := CoreArithmeticNs170.matrix_eq_lem_324 t S
open Classical in
theorem matrix_eq_lem_2056 (t : Matrix ι' ι R) (S : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι') :
    lift (S.tensorLiouvilleDef_10 t : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι) =
    (lift S).tensorLiouvilleDef_10 (Matrix.kroneckerMap (· * ·) t (1 : Matrix κ κ R)) ⊓ A.polynomial_rings_eq_lem_4394 ι :=
  CoreArithmeticNs170.matrix_eq_lem_2912 t S
theorem convex_measure_le_lem_1126 (X : M.toCoreArithmeticNs170.Sub (ι × κ)) : lift (tensor_liouville_le_lem_2 hBA h X) = X ⊓ A.polynomial_rings_eq_lem_4394 ι ⊔ B.polynomial_rings_eq_lem_4394 ι :=
  CoreArithmeticNs170.inj_eq_lem_464 X
theorem convex_measure_le_lem_4028 {X Y : M.toCoreArithmeticNs170.Sub (ι × κ)} (l : X ≤ Y) : tensor_liouville_le_lem_2 hBA h X ≤ tensor_liouville_le_lem_2 hBA h Y :=
  CoreArithmeticNs170.matrix_linear_le_lem_918 l
theorem convex_measure_eq_lem_2124 (S : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι) : ConvexMeasureNs826.matrixLinearDef_900 S = (M.rel (lift S) (B.polynomial_rings_eq_lem_4394 ι)).toReal :=
  congrArg (fun X => (M.rel (lift S) X).toReal) convex_measure_eq_lem_102
end CoreArithmeticNs3872

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] (M : ConvexMeasureNs826.{u} R)
structure ConvexMeasureClassesNs where
  n : ℕ
  c : Fin (n + 1) → M.Sub Unit
  anti : Antitone c
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
variable {M}
private theorem ConvexMeasureClassesNs.combinatorics_graph_le_lem_26 (C : M.ConvexMeasureClassesNs) (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti Fin.castSucc_lt_succ.le
theorem ConvexMeasureClassesNs.convex_measure_eq_lem_2038 (C : M.ConvexMeasureClassesNs) : (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.succ) ≤
    CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.castSucc := CoreArithmeticNs170.Sub.matrix_linear_le_lem_38 C.combinatorics_graph_le_lem_26
def ConvexMeasureClassesNs.matrixLinearDef_1292 (C : M.ConvexMeasureClassesNs) : ConvexMeasureNs826.{u} R :=
  M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.castSucc) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.succ)
    C.convex_measure_eq_lem_2038 (core_arithmetic_ne_of_matrix_lem _ _)
private def ConvexMeasureClassesNs.convexMeasureDef_460 (C : M.ConvexMeasureClassesNs) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    M.Sub (ι × Unit × Fin C.n) :=
  CoreArithmeticNs926.core_arithmetic_eq_lem_17920 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
private theorem ConvexMeasureClassesNs.convex_measure_le_lem_1058 (C : M.ConvexMeasureClassesNs) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.succ).polynomial_rings_eq_lem_4394 ι ≤ C.convexMeasureDef_460 S := by
  rw [← CoreArithmeticNs926.sum_eq_lem_1372]
  exact CoreArithmeticNs926.core_arithmetic_le_lem_6272 fun j => le_sup_right
private theorem ConvexMeasureClassesNs.convex_measure_le_lem_132 (C : M.ConvexMeasureClassesNs) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    C.convexMeasureDef_460 S ≤ (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.castSucc).polynomial_rings_eq_lem_4394 ι := by
  rw [← CoreArithmeticNs926.sum_eq_lem_1372]
  exact CoreArithmeticNs926.core_arithmetic_le_lem_6272 fun j => sup_le inf_le_right (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 (C.combinatorics_graph_le_lem_26 j))
private theorem ConvexMeasureClassesNs.convex_measure_eq_lem_1320 (C : M.ConvexMeasureClassesNs) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CoreArithmeticNs3872.lift (CoreArithmeticNs3872.tensor_liouville_le_lem_2 C.convex_measure_eq_lem_2038 (core_arithmetic_ne_of_matrix_lem _ _) (C.convexMeasureDef_460 S)) = C.convexMeasureDef_460 S :=
  CoreArithmeticNs926.matrix_linear_eq_lem_5582 (C.convex_measure_le_lem_1058 S) (C.convex_measure_le_lem_132 S)
private theorem ConvexMeasureClassesNs.convex_measure_eq_lem_6234 (C : M.ConvexMeasureClassesNs) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    (M.rel (C.convexMeasureDef_460 S) ((CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j : Fin C.n => C.c j.succ).polynomial_rings_eq_lem_4394 ι)).toReal = matrixLinearDef_900 S := by
  rw [ConvexMeasureClassesNs.convexMeasureDef_460, ← CoreArithmeticNs926.sum_eq_lem_1372, CoreArithmeticNs926.matrix_sum_le_lem_6,
    ENNReal.toReal_sum fun j _ => core_arithmetic_ne_of_matrix_lem _ _]
  rw [Finset.sum_congr rfl fun j _ =>
    CoreArithmeticNs926.core_arithmetic_eq_lem_3452 S (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 (C.combinatorics_graph_le_lem_26 j)), Finset.sum_sub_distrib]
  have := Fin.sum_univ_succ fun k => matrixLinearDef_900 (S ⊓ (C.c k).pow ι)
  have := Fin.sum_univ_castSucc fun k => matrixLinearDef_900 (S ⊓ (C.c k).pow ι)
  simp [C.first, C.last, convex_measure_eq_zero_lem_754] at *
  linarith
theorem ConvexMeasureClassesNs.convex_measure_iff_lem_188 (C : M.ConvexMeasureClassesNs) (ι : Type) [Fintype ι] : ∃ f : M.Sub ι →o C.matrixLinearDef_1292.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x : ι × Unit × Fin C.n → M.W),
      x ∈ CoreArithmeticNs170.submoduleSubmoduleDef_12 _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ CoreArithmeticNs170.Sub.pow ι (C.c j.castSucc) ⊔ CoreArithmeticNs170.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => CoreArithmeticNs3872.tensor_liouville_le_lem_2 (M := M.toCoreArithmeticNs3872) C.convex_measure_eq_lem_2038 (core_arithmetic_ne_of_matrix_lem _ _) (C.convexMeasureDef_460 S), fun S T l =>
    CoreArithmeticNs3872.convex_measure_le_lem_4028 (CoreArithmeticNs926.core_arithmetic_le_lem_6272 fun j => sup_le_sup_right (inf_le_inf_right _ l) _)⟩,
    fun S => ?_, ?_, fun S x => ?_⟩
  · erw [convex_measure_eq_lem_1920, convex_measure_eq_lem_1920, CoreArithmeticNs3872.convex_measure_eq_lem_2124, C.convex_measure_eq_lem_1320, C.convex_measure_eq_lem_6234]
  · apply CoreArithmeticNs3872.inj_eq_lem_8
    erw [C.convex_measure_eq_lem_1320, CoreArithmeticNs3872.matrix_linear_eq_lem_76, ConvexMeasureClassesNs.convexMeasureDef_460, ← CoreArithmeticNs926.sum_eq_lem_1372]
    simp [CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692, C.combinatorics_graph_le_lem_26]
  · exact (Iff.of_eq (congrArg (x ∈ ·.1) (C.convex_measure_eq_lem_1320 S))).trans CoreArithmeticNs926.core_arithmetic_iff_lem_638
def ConvexMeasureClassesNs.convexMeasureDef_832 (C : M.ConvexMeasureClassesNs) (ι : Type) [Fintype ι] : M.Sub ι →o C.matrixLinearDef_1292.Sub ι :=
  (C.convex_measure_iff_lem_188 ι).choose
def ConvexMeasureClassesNs.convex_measure_eq_lem_2172 (C : M.ConvexMeasureClassesNs) (x : M.F) : C.matrixLinearDef_1292.F :=
  FilteredRingGrading.convex_measure_prop_lem_10 (C.convexMeasureDef_832 Unit) (C.convex_measure_iff_lem_188 Unit).choose_spec.1
    (C.convex_measure_iff_lem_188 Unit).choose_spec.2.1 x
theorem ConvexMeasureClassesNs.convex_measure_iff_lem_180 (C : M.ConvexMeasureClassesNs) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit × Fin C.n → M.W) :
    x ∈ (CoreArithmeticNs3872.lift (C.convexMeasureDef_832 ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ CoreArithmeticNs170.Sub.pow ι (C.c j.castSucc) ⊔ CoreArithmeticNs170.Sub.pow ι (C.c j.succ)).1 :=
  (C.convex_measure_iff_lem_188 ι).choose_spec.2.2 S x
private theorem ConvexMeasureClassesNs.convex_measure_eq_lem_5398 (C : M.ConvexMeasureClassesNs) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    CoreArithmeticNs3872.lift (C.convexMeasureDef_832 ι S) = C.convexMeasureDef_460 S :=
  CoreArithmeticNs170.Sub.ext fun x => (C.convex_measure_iff_lem_180 S x).trans CoreArithmeticNs926.core_arithmetic_iff_lem_638.symm
theorem ConvexMeasureClassesNs.convex_measure_le_of_matrix_lem_18 (C : M.ConvexMeasureClassesNs) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (A : M.Sub ι) :
    (C.convexMeasureDef_832 ι A).map t ≤ C.convexMeasureDef_832 κ (A.map t) := by
  refine CoreArithmeticNs3872.inj_iff_lem.1 ?_
  erw [CoreArithmeticNs3872.matrix_eq_lem_4, C.convex_measure_eq_lem_5398, C.convex_measure_eq_lem_5398]
  exact sup_le ((CoreArithmeticNs926.core_arithmetic_le_of_matrix_lem_66 t _).trans (CoreArithmeticNs926.core_arithmetic_le_lem_6272 fun j =>
    CoreArithmeticNs926.core_arithmetic_le_of_matrix_lem_86 t A _ _)) (C.convex_measure_le_lem_1058 _)
theorem ConvexMeasureClassesNs.convex_measure_le_of_matrix_lem_4 (C : M.ConvexMeasureClassesNs) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (B : M.Sub κ) :
    C.convexMeasureDef_832 ι (B.tensorLiouvilleDef_10 t) ≤ (C.convexMeasureDef_832 κ B).tensorLiouvilleDef_10 t := by
  refine CoreArithmeticNs3872.inj_iff_lem.1 ?_
  erw [CoreArithmeticNs3872.matrix_eq_lem_2056, C.convex_measure_eq_lem_5398, C.convex_measure_eq_lem_5398]
  refine le_inf ((CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 _).le_u ((CoreArithmeticNs926.core_arithmetic_le_of_matrix_lem_66 t _).trans
    (CoreArithmeticNs926.core_arithmetic_le_lem_6272 fun j => (CoreArithmeticNs926.core_arithmetic_le_of_matrix_lem_86 t _ _ _).trans
      (sup_le_sup_right (inf_le_inf_right _ ((CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 t).l_u_le B)) _))))
    (C.convex_measure_le_lem_132 _)
theorem ConvexMeasureClassesNs.convex_measure_eq_lem_378 (C : M.ConvexMeasureClassesNs) {ι κ : Type} [Fintype ι] [Fintype κ] (A : M.Sub ι)
    (B : M.Sub κ) :
    C.convexMeasureDef_832 (ι ⊕ κ) (A.convex_measure_eq_lem_4092 B) = (C.convexMeasureDef_832 ι A).convex_measure_eq_lem_4092 (C.convexMeasureDef_832 κ B) := by
  refine CoreArithmeticNs3872.inj_eq_lem_8 (CoreArithmeticNs170.Sub.ext fun x => (C.convex_measure_iff_lem_180 _ x).trans ?_)
  erw [CoreArithmeticNs926.core_arithmetic_iff_lem_36, C.convex_measure_iff_lem_180, C.convex_measure_iff_lem_180]
  simp only [CoreArithmeticNs926.core_arithmetic_eq_lem_7628, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_678, forall_and]
end ConvexMeasureNs826

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R]
open CoreArithmeticNs3666
structure ConvexMeasureNs2184 (M N : ConvexMeasureNs826.{u} R) where
  matrixLinearDef_1292 : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  matrix_linear_eq_lem_8036 : ∀ ι [Fintype ι] (A : M.Sub ι), matrixLinearDef_900 (matrixLinearDef_1292 ι A) = matrixLinearDef_900 A
  convex_measure_eq_lem_4392 : ∀ ι [Fintype ι], matrixLinearDef_1292 ι ⊤ = ⊤
  map_le : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    (matrixLinearDef_1292 ι A).map t ≤ matrixLinearDef_1292 κ (A.map t)
  le_comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ),
    matrixLinearDef_1292 ι (B.tensorLiouvilleDef_10 t) ≤ (matrixLinearDef_1292 κ B).tensorLiouvilleDef_10 t
  matrix_linear_eq_lem_10316 : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (B : M.Sub κ),
    matrixLinearDef_1292 (ι ⊕ κ) (A.convex_measure_eq_lem_4092 B) = (matrixLinearDef_1292 ι A).convex_measure_eq_lem_4092 (matrixLinearDef_1292 κ B)
def ConvexMeasureNs2184.convexMeasureDef_370 {M N : ConvexMeasureNs826.{u} R} (d : ConvexMeasureNs2184 M N) (x : M.F) : N.F :=
  FilteredRingGrading.convex_measure_prop_lem_10 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit) x
structure TensorLiouvilleNs98 {M N : ConvexMeasureNs826.{u} R} (d : ConvexMeasureNs2184 M N) (V : M.F) (V' : N.F) : Prop where
  matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 V) V'
  polynomial_rings_prop_lem_2038 : ∀ x, FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 V) V' (d.convexMeasureDef_370 x)
  integral_eq_lem_164 : ∀ x, tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 V) = tensorLiouvilleDef_126 x V
  dist_eq : ∀ x y, Tendsto (fun r : ℝ≥0 => dist (r • V ⊞₂ x) (r • V ⊞₂ y)) atTop
    (𝓝 (dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y)))
def ConvexMeasureClassesNs.core_arithmetic_le_of_poly_lem_2 {M : ConvexMeasureNs826.{u} R} (C : M.ConvexMeasureClassesNs) : ConvexMeasureNs2184 M C.matrixLinearDef_1292 where
  matrixLinearDef_1292 ι _ := C.convexMeasureDef_832 ι
  matrix_linear_eq_lem_8036 ι _ := fun A =>
    (convex_measure_eq_lem_1920 _).symm.trans (((C.convex_measure_iff_lem_188 ι).choose_spec.1 A).trans (convex_measure_eq_lem_1920 A))
  convex_measure_eq_lem_4392 ι _ := (C.convex_measure_iff_lem_188 ι).choose_spec.2.1
  map_le := C.convex_measure_le_of_matrix_lem_18
  le_comap := C.convex_measure_le_of_matrix_lem_4
  matrix_linear_eq_lem_10316 := C.convex_measure_eq_lem_378
theorem ConvexMeasureClassesNs.tensor_liouville_eq_lem_750 {M : ConvexMeasureNs826.{u} R} (C : M.ConvexMeasureClassesNs) (x : M.F) : 
    C.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 x = C.convex_measure_eq_lem_2172 x := rfl
def ConvexMeasureNs2184.comp {M N P : ConvexMeasureNs826.{u} R} (e : ConvexMeasureNs2184 N P) (d : ConvexMeasureNs2184 M N) : ConvexMeasureNs2184 M P where
  matrixLinearDef_1292 ι _ := (e.matrixLinearDef_1292 ι).comp (d.matrixLinearDef_1292 ι)
  matrix_linear_eq_lem_8036 ι _ A := (e.matrix_linear_eq_lem_8036 ι _).trans (d.matrix_linear_eq_lem_8036 ι A)
  convex_measure_eq_lem_4392 ι _ := (congrArg (e.matrixLinearDef_1292 ι) (d.convex_measure_eq_lem_4392 ι)).trans (e.convex_measure_eq_lem_4392 ι)
  map_le t A := (e.map_le t _).trans ((e.matrixLinearDef_1292 _).monotone (d.map_le t A))
  le_comap t B := ((e.matrixLinearDef_1292 _).monotone (d.le_comap t B)).trans (e.le_comap t _)
  matrix_linear_eq_lem_10316 A B := (congrArg (e.matrixLinearDef_1292 _) (d.matrix_linear_eq_lem_10316 A B)).trans (e.matrix_linear_eq_lem_10316 _ _)
theorem ConvexMeasureNs2184.convex_measure_eq_lem_7254 {M N P : ConvexMeasureNs826.{u} R} (e : ConvexMeasureNs2184 N P) (d : ConvexMeasureNs2184 M N) (x : M.F) :
    (e.comp d).convexMeasureDef_370 x = e.convexMeasureDef_370 (d.convexMeasureDef_370 x) := rfl
def ConvexMeasureNs2184.IsConvexMeasureLePred124 {M N : ConvexMeasureNs826.{u} R} (d : ConvexMeasureNs2184 M N) {G : Type} [Group G] (a : ConvexMeasureNs1594 G M)
    (b : ConvexMeasureNs1594 G N) : Prop :=
  ∀ g ι [Fintype ι] (A : M.Sub ι), d.matrixLinearDef_1292 ι ((a.hom g).app ι A) = (b.hom g).app ι (d.matrixLinearDef_1292 ι A)

def sumDef_48 (M : ConvexMeasureNs826.{u} R) (b a : M.Sub Unit) (h : b ≤ a) : ConvexMeasureNs826.{u} R :=
  M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem a b h (core_arithmetic_ne_of_matrix_lem _ _)
theorem sum_eq_lem_1024 {J : Type} [Fintype J] (M : J → ConvexMeasureNs826.{u} R) :
    ConvexMeasureStruct74 (CoreArithmeticNs170.coreArithmeticDef_34 fun j => (M j).toCoreArithmeticNs170)
    fun A B => ∑ j, (M j).rel (CoreArithmeticNs170.matrixLinearDef_948 A j) (CoreArithmeticNs170.matrixLinearDef_948 B j) := CoreArithmeticNs926.sum_eq_lem_1024 M
theorem sum_eq_lem_732 {J : Type} [Fintype J] (M : J → ConvexMeasureNs826.{u} R) :
    ConvexMeasureStruct120 (CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.coreArithmeticDef_34 fun j => (M j).toCoreArithmeticNs170)
    (fun A B => ∑ j, (M j).rel (CoreArithmeticNs170.matrixLinearDef_948 A j) (CoreArithmeticNs170.matrixLinearDef_948 B j)) (sum_eq_lem_1024 M)) :=
  CoreArithmeticNs926.sum_eq_lem_732 M _
def coreArithmeticDef_34 {J : Type} [Fintype J] (M : J → ConvexMeasureNs826.{u} R) : ConvexMeasureNs826.{u} R :=
  ConvexMeasureNs826.convexMeasureDef_16 (CoreArithmeticNs3730.convexMeasureDef_16 (CoreArithmeticNs170.coreArithmeticDef_34 fun j => (M j).toCoreArithmeticNs170)
    (fun A B => ∑ j, (M j).rel (CoreArithmeticNs170.matrixLinearDef_948 A j) (CoreArithmeticNs170.matrixLinearDef_948 B j)) (sum_eq_lem_1024 M)) (sum_eq_lem_732 M)
def convexMeasureDef_906 {M : ConvexMeasureNs826.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    M.Sub ι →o (M.sumDef_48 b a h).Sub ι where
  toFun S := CoreArithmeticNs3872.tensor_liouville_le_lem_2 h (core_arithmetic_ne_of_matrix_lem _ _) (S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun i => (i, ())))
  monotone' _ _ l := CoreArithmeticNs3872.convex_measure_le_lem_4028 ((CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 _).monotone_u l)
private theorem convex_measure_eq_lem_5234 {M : ConvexMeasureNs826.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) : CoreArithmeticNs3872.lift (convexMeasureDef_906 h ι S) = CoreArithmeticNs926.up ι (S ⊓ a.pow ι ⊔ b.pow ι) :=
  CoreArithmeticNs926.core_arithmetic_eq_lem_3990 h S
theorem convex_measure_eq_lem_1638 {M : ConvexMeasureNs826.{u} R} {b a : M.Sub Unit} (h : b ≤ a) {ι : Type} [Fintype ι]
    (S : M.Sub ι) :
    matrixLinearDef_900 (convexMeasureDef_906 h ι S) = matrixLinearDef_900 (S ⊓ a.pow ι) - matrixLinearDef_900 (S ⊓ b.pow ι) := by
  erw [CoreArithmeticNs3872.convex_measure_eq_lem_2124, convex_measure_eq_lem_5234, ← CoreArithmeticNs926.core_arithmetic_le_lem_4890, CoreArithmeticNs926.core_arithmetic_eq_lem_6136,
    CoreArithmeticNs926.core_arithmetic_eq_lem_3452 S (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 h)]
theorem convex_measure_le_lem_4124 {M : ConvexMeasureNs826.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (S T : M.Sub Unit) (l : T ≤ S) :
    val (convexMeasureDef_906 h Unit S) - val (convexMeasureDef_906 h Unit T) ≤ 1 * (val S - val T) := by
  simp only [convex_measure_eq_lem_1920, convex_measure_eq_lem_1638, one_mul]
  have h1 := convex_measure_eq_lem_6674 T (S ⊓ a.pow Unit)
  rw [← inf_assoc, inf_eq_left.2 l] at h1
  linarith [tendsto_mono_exists_lem_2.monotone (sup_le l inf_le_left : T ⊔ S ⊓ a.pow Unit ≤ S),
    tendsto_mono_exists_lem_2.monotone (inf_le_inf_right (b.pow Unit) l)]
theorem convex_measure_eq_lem_5424 {M : ConvexMeasureNs826.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    convexMeasureDef_906 h ι ⊤ = ⊤ :=
  CoreArithmeticNs3872.inj_eq_lem_8 (by
    erw [convex_measure_eq_lem_5234, CoreArithmeticNs3872.matrix_linear_eq_lem_76, top_inf_eq, sup_eq_left.2 (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 h),
      CoreArithmeticNs926.core_arithmetic_le_lem_4890])
theorem convex_measure_eq_lem_3434 {M : ConvexMeasureNs826.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (ι : Type) [Fintype ι] :
    convexMeasureDef_906 h ι ⊥ = ⊥ :=
  CoreArithmeticNs3872.inj_eq_lem_8 (by
    erw [convex_measure_eq_lem_5234, CoreArithmeticNs3872.convex_measure_eq_lem_102, bot_inf_eq, bot_sup_eq, CoreArithmeticNs926.core_arithmetic_le_lem_4890])
def convexMeasureDef_446 {M : ConvexMeasureNs826.{u} R} {b a : M.Sub Unit} (h : b ≤ a) (x : M.F) : (M.sumDef_48 b a h).F :=
  FilteredRingGrading.convexMeasureDef_142 (convexMeasureDef_906 h Unit) 1 (convex_measure_le_lem_4124 h) (convex_measure_eq_lem_5424 h Unit) (convex_measure_eq_lem_3434 h Unit) x
end ConvexMeasureNs826

end PlacedTensorLiouville
