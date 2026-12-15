module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs600
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {R : Type} [CommRing R] {M N : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section ConvexMeasureNs2184
variable (d : ConvexMeasureNs2184 M N)
theorem convex_measure_eq_of_matrix_lem_86 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
    d.matrixLinearDef_1292 κ (A.map t) = (d.matrixLinearDef_1292 ι A).map t := by
  refine (core_arithmetic_le_lem_3452 (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.matrix_linear_eq_lem_8036, core_arithmetic_prop_of_matrix_lem_88 (core_arithmetic_eq_of_matrix_lem_10 h), core_arithmetic_prop_of_matrix_lem_88 (core_arithmetic_eq_of_matrix_lem_10 h), d.matrix_linear_eq_lem_8036]

theorem convex_measure_eq_lem_6510 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.matrixLinearDef_1292 (ι × J) (Sub.coreArithmeticDef_34 A) = Sub.coreArithmeticDef_34 fun j => d.matrixLinearDef_1292 ι (A j) := by
  refine core_arithmetic_le_lem_3452 (fun x hx => Sub.matrix_linear_iff_lem_6.2 fun j => ?_) (le_of_eq ?_)
  · have le : Sub.coreArithmeticDef_34 A ≤ (A j).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun i => (i, j)) := fun y hy => matrix_linear_iff_lem_450.2 (Sub.matrix_linear_iff_lem_6.1 hy j)
    exact matrix_linear_iff_lem_450.1 (d.le_comap _ _ ((d.matrixLinearDef_1292 _).mono le hx))
  · simp only [d.matrix_linear_eq_lem_8036, card_sum_eq_lem_26]

end ConvexMeasureNs2184

section h_step_hyp_4948
variable {b a : M.Sub Unit} {h : b ≤ a}
def InjSurjStruct (X : (M.sumDef_48 b a h).Sub ι) : M.Sub ι := ideal_prime_eq_zero_lem (CoreArithmeticNs3872.lift X)

theorem core_arithmetic_eq_lem_19672 (X Y : (M.sumDef_48 b a h).Sub ι) : InjSurjStruct (X ⊓ Y) = InjSurjStruct X ⊓ InjSurjStruct Y :=
  (congrArg ideal_prime_eq_zero_lem (CoreArithmeticNs3872.submodule_eq_lem_6 X Y)).trans (matrix_eq_lem_48 _ _)

theorem matrix_eq_lem_2522 (X Y : (M.sumDef_48 b a h).Sub ι) : InjSurjStruct (X ⊔ Y) = InjSurjStruct X ⊔ InjSurjStruct Y :=
  (congrArg ideal_prime_eq_zero_lem (CoreArithmeticNs3872.convex_measure_eq_lem_76 X Y)).trans (convex_measure_eq_lem_140 _ _)

theorem core_arithmetic_eq_lem_11518 : InjSurjStruct (⊤ : (M.sumDef_48 b a h).Sub ι) = a.pow ι := (congrArg ideal_prime_eq_zero_lem CoreArithmeticNs3872.matrix_linear_eq_lem_76).trans (convex_measure_eq_lem_5942 a)

theorem matrix_eq_lem_1676 : InjSurjStruct (⊥ : (M.sumDef_48 b a h).Sub ι) = b.pow ι := (congrArg ideal_prime_eq_zero_lem CoreArithmeticNs3872.convex_measure_eq_lem_102).trans (convex_measure_eq_lem_5942 b)

theorem core_arithmetic_eq_of_matrix_lem_280 (t : Matrix κ ι R) (X : (M.sumDef_48 b a h).Sub ι) :
    InjSurjStruct (X.map t : (M.sumDef_48 b a h).Sub κ) = (InjSurjStruct X).map t ⊔ b.pow κ :=
  (congrArg ideal_prime_eq_zero_lem (matrix_eq_lem_4 t X)).trans (by rw [convex_measure_eq_lem_140, convex_measure_eq_of_matrix_lem_2, convex_measure_eq_lem_5942, InjSurjStruct])

theorem matrix_linear_eq_of_submodule_inj_lem (t : Matrix κ ι R) (X : (M.sumDef_48 b a h).Sub κ) :
    InjSurjStruct (X.tensorLiouvilleDef_10 t : (M.sumDef_48 b a h).Sub ι) = (InjSurjStruct X).tensorLiouvilleDef_10 t ⊓ a.pow ι :=
  (congrArg ideal_prime_eq_zero_lem (matrix_eq_lem_2056 t X)).trans (by rw [matrix_eq_lem_48, convex_measure_eq_of_matrix_lem_146, convex_measure_eq_lem_5942, InjSurjStruct])

theorem core_arithmetic_le_lem_3848 (X : (M.sumDef_48 b a h).Sub ι) : b.pow ι ≤ InjSurjStruct X :=
  (convex_measure_eq_lem_5942 b).symm.trans_le (convex_measure_le_lem_538 (convex_measure_le_lem_2436 X))

theorem core_arithmetic_le_lem_3298 (X : (M.sumDef_48 b a h).Sub ι) : InjSurjStruct X ≤ a.pow ι :=
  (convex_measure_le_lem_538 (matrix_le_lem_140 X)).trans_eq (convex_measure_eq_lem_5942 a)

theorem convex_measure_eq_lem_5520 (X : (M.sumDef_48 b a h).Sub ι) : matrixLinearDef_900 X = matrixLinearDef_900 (InjSurjStruct X) - matrixLinearDef_900 (M := M) (b.pow ι) := by
  rw [InjSurjStruct, convex_measure_ne_lem_68, ← convex_measure_eq_lem_5942, convex_measure_ne_lem_68]
  exact convex_measure_eq_lem_4012 X

theorem core_arithmetic_eq_lem_16930 (S : M.Sub ι) : InjSurjStruct (convexMeasureDef_906 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg ideal_prime_eq_zero_lem (CoreArithmeticNs3872.convex_measure_le_lem_1126 _)).trans (by rw [convex_measure_eq_lem_140, matrix_eq_lem_48, matrix_eq_lem_2422, convex_measure_eq_lem_5942, convex_measure_eq_lem_5942])
end h_step_hyp_4948

variable (C : M.ConvexMeasureClassesNs)
theorem submodule_le_of_witt_mvpoly_lem (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ

def abs_exists_lem_108 (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.matrixLinearDef_1292.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CoreArithmeticNs3872.lift X

variable {C} in
theorem inj_iff_lem {X Y : C.matrixLinearDef_1292.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := CoreArithmeticNs3872.inj_iff_lem

variable {C} in
theorem convex_measure_eq_lem_44 {X Y : C.matrixLinearDef_1292.Sub ι} (h : lift C X = lift C Y) : X = Y := CoreArithmeticNs3872.inj_eq_lem_8 h

theorem submodule_eq_lem_6 (X Y : C.matrixLinearDef_1292.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := CoreArithmeticNs3872.submodule_eq_lem_6 X Y

theorem convex_measure_eq_lem_76 (X Y : C.matrixLinearDef_1292.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := CoreArithmeticNs3872.convex_measure_eq_lem_76 X Y

theorem matrix_linear_eq_lem_76 : lift C (⊤ : C.matrixLinearDef_1292.Sub ι) = core_arithmetic_eq_lem_17920 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  CoreArithmeticNs3872.matrix_linear_eq_lem_76.trans (matrix_eq_lem_2696 _)

theorem convex_measure_eq_lem_102 : lift C (⊥ : C.matrixLinearDef_1292.Sub ι) = core_arithmetic_eq_lem_17920 fun j : Fin C.n => (C.c j.succ).pow ι :=
  CoreArithmeticNs3872.convex_measure_eq_lem_102.trans (matrix_eq_lem_2696 _)

theorem convex_measure_eq_lem_5398 (S : M.Sub ι) : lift C (C.convexMeasureDef_832 ι S) = core_arithmetic_eq_lem_17920 (abs_exists_lem_108 C S) :=
  submodule_iff_lem_212 fun x => (C.convex_measure_iff_lem_180 S x).trans core_arithmetic_iff_lem_638.symm

theorem sum_eq_lem_2394 {X : C.matrixLinearDef_1292.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = core_arithmetic_eq_lem_17920 Y) :
    matrixLinearDef_900 X = ∑ j, (matrixLinearDef_900 (Y j) - matrixLinearDef_900 (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← sum_eq_lem_920, ← sum_eq_lem_920, ← h, ← matrix_eq_lem_2696]
  exact convex_measure_eq_lem_4012 X

theorem sum_eq_lem_2466 (S T : M.Sub ι) : matrixLinearDef_900 (C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι T) =
    ∑ j, (matrixLinearDef_900 (abs_exists_lem_108 C S j ⊓ abs_exists_lem_108 C T j) - matrixLinearDef_900 (M := M) ((C.c j.succ).pow ι)) :=
  sum_eq_lem_2394 C (by rw [submodule_eq_lem_6, convex_measure_eq_lem_5398, convex_measure_eq_lem_5398, convex_measure_eq_lem_2382])

theorem matrix_linear_eq_lem_11376 (S T : M.Sub ι) : matrixLinearDef_900 (C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι T) =
    ∑ j, matrixLinearDef_900 (convexMeasureDef_906 (submodule_le_of_witt_mvpoly_lem C j) ι S ⊓ convexMeasureDef_906 (submodule_le_of_witt_mvpoly_lem C j) ι T) := by
  rw [sum_eq_lem_2466]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [convex_measure_eq_lem_5520, core_arithmetic_eq_lem_19672, core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930, abs_exists_lem_108, abs_exists_lem_108]

theorem convex_measure_eq_lem_5202 {G : Type} [Group G] (a : ConvexMeasureNs826.ConvexMeasureNs1594 G M) (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : ConvexMeasureNs826.ConvexMeasureNs1594 G C.matrixLinearDef_1292, C.core_arithmetic_le_of_poly_lem_2.IsConvexMeasureLePred124 a b ∧
      ∀ g ι [Fintype ι] S, CoreArithmeticNs3872.lift ((b.hom g).app ι S) = (a.hom g).app _ (CoreArithmeticNs3872.lift S) := by
  obtain ⟨b, hb⟩ := a.toConvexMeasureNs1594.matrix_linear_eq_lem_146 C.convex_measure_eq_lem_2038 (fun g => by simp only [Hom.matrix_linear_eq_lem_9818, h])
    (fun g => by simp only [Hom.matrix_linear_eq_lem_9818, h])
  refine ⟨⟨b, fun g => convex_measure_prop_lem_404 fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.convex_measure_eq_lem_6806 g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine convex_measure_eq_lem_44 ((convex_measure_eq_lem_5398 C _).trans (Eq.trans ?_ (hb g ι (C.convexMeasureDef_832 ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.convexMeasureDef_832 ι S))
  rw [convex_measure_eq_lem_5398, convex_measure_eq_lem_1352]
  simp only [abs_exists_lem_108, Hom.matrix_linear_eq_lem_1716, Hom.matrix_linear_eq_lem_1646, Hom.matrix_linear_eq_lem_890, h]
  rfl

theorem matrix_linear_eq_lem_8872 (S : M.Sub ι) : matrixLinearDef_900 (C.convexMeasureDef_832 ι S) = matrixLinearDef_900 S := C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 ι S

theorem convex_measure_prop_lem_762 {X Y : M.Sub Unit} (h : IsCompl X Y) (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.convexMeasureDef_832 Unit X) (C.convexMeasureDef_832 Unit Y) := by
  have sup : C.convexMeasureDef_832 Unit X ⊔ C.convexMeasureDef_832 Unit Y = ⊤ := by
    refine top_unique (inj_iff_lem.1 ?_)
    rw [matrix_linear_eq_lem_76, convex_measure_eq_lem_76, convex_measure_eq_lem_5398, convex_measure_eq_lem_5398, ← convex_measure_eq_lem_3394]
    refine core_arithmetic_le_lem_6272 fun j => ?_
    simp only [abs_exists_lem_108, matrix_mem_lem_262]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ?_), codisjoint_iff.2 sup⟩
  have h₁ := convex_measure_eq_lem_6674 (C.convexMeasureDef_832 Unit X) (C.convexMeasureDef_832 Unit Y)
  have h₂ := convex_measure_eq_lem_6674 X Y
  have h₃ : matrixLinearDef_900 (⊤ : C.matrixLinearDef_1292.Sub Unit) = matrixLinearDef_900 (⊤ : M.Sub Unit) :=
    (congrArg matrixLinearDef_900 (C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_4392 _)).symm.trans (matrix_linear_eq_lem_8872 C ⊤)
  rw [sup, matrix_linear_eq_lem_8872, matrix_linear_eq_lem_8872] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, convex_measure_eq_zero_lem_754] at h₂
  rw [convex_measure_eq_lem_1920]
  linarith

theorem convex_measure_prop_lem_1028 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hc : ∀ j, FilteredRingGrading.ConvexMeasureShiftNs2 n n' (C.c j)) :
    FilteredRingGrading.ConvexMeasureShiftNs (C.convex_measure_eq_lem_2172 n) (C.convex_measure_eq_lem_2172 n') := by
  have atoms : {a : ℝ | 0 < n.schemes_curves_eq_lem_2 {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.schemes_curves_eq_lem_2) measurable_id
  refine FilteredRingGrading.convex_measure_prop_lem_1336 (atoms.dense_compl ℝ) fun a ha => ?_
  have ha : n.schemes_curves_eq_lem_2 {a} = 0 := by simpa using ha
  exact convex_measure_prop_lem_762 C (h.convex_measure_prop_lem_14 ha) fun j => (h.convex_measure_iff_lem_22 _).1 (hc j) a ha
end ConvexMeasureNs600

end PlacedTensorLiouville
