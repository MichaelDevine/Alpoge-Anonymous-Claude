module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs600
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {R : Type} [CommRing R] {M N : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem matrix_linear_prop_of_matrix_lem_60 {P : ConvexMeasureNs826.{u} R} [DecidableEq ι] {t : Matrix κ ι R}
    {s : Matrix ι κ R} (h : s * t = 1) : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := P.toCoreArithmeticNs170) t ⊥ = ⊥ := by
  ext x
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, matrix_eq_lem_10, matrix_eq_lem_10, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun hx => by rw [← core_arithmetic_eq_lem_248 (R := R) x, ← h, core_arithmetic_eq_lem_24950, hx, map_zero], (· ▸ map_zero _)⟩

section ConvexMeasureNs2184
variable (d : ConvexMeasureNs2184 M N)

theorem convex_measure_eq_of_matrix_lem_86 [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) :
    d.matrixLinearDef_1292 κ (A.map t) = (d.matrixLinearDef_1292 ι A).map t := by
  refine (core_arithmetic_le_lem_3452 (d.map_le t A) ?_).symm
  rw [d.matrix_linear_eq_lem_8036, core_arithmetic_prop_of_matrix_lem_88 (matrix_linear_prop_of_matrix_lem_60 (P := M) h),
    core_arithmetic_prop_of_matrix_lem_88 (matrix_linear_prop_of_matrix_lem_60 (P := N) h), d.matrix_linear_eq_lem_8036]

theorem convex_measure_eq_lem_6510 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.matrixLinearDef_1292 (ι × J) (Sub.coreArithmeticDef_34 A) = Sub.coreArithmeticDef_34 fun j => d.matrixLinearDef_1292 ι (A j) := by
  refine core_arithmetic_le_lem_3452 ?_ (by simp only [card_sum_eq_lem_26, d.matrix_linear_eq_lem_8036, le_refl])
  rw [submodule_eq_lem_2, submodule_eq_lem_2]
  exact Finset.le_inf fun j _ =>
    ((d.matrixLinearDef_1292 _).monotone (Finset.inf_le (Finset.mem_univ j))).trans (d.le_comap _ _)

end ConvexMeasureNs2184

section h_step_hyp_4948
variable {b a : M.Sub Unit} {h : b ≤ a}
def InjSurjStruct (X : (M.sumDef_48 b a h).Sub ι) : M.Sub ι := ideal_prime_eq_zero_lem (CoreArithmeticNs3872.lift X)

theorem core_arithmetic_eq_lem_19672 (X Y : (M.sumDef_48 b a h).Sub ι) : InjSurjStruct (X ⊓ Y) = InjSurjStruct X ⊓ InjSurjStruct Y :=
  (congrArg ideal_prime_eq_zero_lem (CoreArithmeticNs3872.submodule_eq_lem_6 X Y)).trans (matrix_eq_lem_48 _ _)

theorem matrix_eq_lem_2522 (X Y : (M.sumDef_48 b a h).Sub ι) : InjSurjStruct (X ⊔ Y) = InjSurjStruct X ⊔ InjSurjStruct Y :=
  (congrArg ideal_prime_eq_zero_lem (CoreArithmeticNs3872.convex_measure_eq_lem_76 X Y)).trans (convex_measure_eq_lem_140 _ _)

theorem core_arithmetic_eq_lem_11518 : InjSurjStruct (⊤ : (M.sumDef_48 b a h).Sub ι) = a.pow ι :=
  (congrArg ideal_prime_eq_zero_lem CoreArithmeticNs3872.matrix_linear_eq_lem_76).trans (convex_measure_eq_lem_5942 a)

theorem matrix_eq_lem_1676 : InjSurjStruct (⊥ : (M.sumDef_48 b a h).Sub ι) = b.pow ι :=
  (congrArg ideal_prime_eq_zero_lem CoreArithmeticNs3872.convex_measure_eq_lem_102).trans (convex_measure_eq_lem_5942 b)

theorem core_arithmetic_eq_of_matrix_lem_280 (t : Matrix κ ι R) (X : (M.sumDef_48 b a h).Sub ι) :
    InjSurjStruct (X.map t : (M.sumDef_48 b a h).Sub κ) = (InjSurjStruct X).map t ⊔ b.pow κ :=
  (congrArg ideal_prime_eq_zero_lem (ConvexMeasureNs600.matrix_eq_lem_4 t X)).trans (by rw [convex_measure_eq_lem_140, convex_measure_eq_of_matrix_lem_2, convex_measure_eq_lem_5942]; rfl)

theorem matrix_linear_eq_of_submodule_inj_lem (t : Matrix κ ι R) (X : (M.sumDef_48 b a h).Sub κ) :
    InjSurjStruct (X.tensorLiouvilleDef_10 t : (M.sumDef_48 b a h).Sub ι) = (InjSurjStruct X).tensorLiouvilleDef_10 t ⊓ a.pow ι :=
  (congrArg ideal_prime_eq_zero_lem (ConvexMeasureNs600.matrix_eq_lem_2056 t X)).trans (by rw [matrix_eq_lem_48, convex_measure_eq_of_matrix_lem_146, convex_measure_eq_lem_5942]; rfl)

theorem core_arithmetic_le_lem_3848 (X : (M.sumDef_48 b a h).Sub ι) : b.pow ι ≤ InjSurjStruct X :=
  (convex_measure_eq_lem_5942 b).ge.trans (convex_measure_le_lem_538 (convex_measure_le_lem_2436 X))

theorem core_arithmetic_le_lem_3298 (X : (M.sumDef_48 b a h).Sub ι) : InjSurjStruct X ≤ a.pow ι :=
  (convex_measure_le_lem_538 (matrix_le_lem_140 X)).trans (convex_measure_eq_lem_5942 a).le

theorem convex_measure_eq_lem_5520 (X : (M.sumDef_48 b a h).Sub ι) : matrixLinearDef_900 X = matrixLinearDef_900 (InjSurjStruct X) - matrixLinearDef_900 (M := M) (b.pow ι) :=
  (convex_measure_eq_lem_4012 X).trans (by rw [InjSurjStruct, ← convex_measure_eq_lem_5942 b, ConvexMeasureNs600.convex_measure_ne_lem_68, ConvexMeasureNs600.convex_measure_ne_lem_68])

theorem core_arithmetic_eq_lem_16930 (S : M.Sub ι) : InjSurjStruct (convexMeasureDef_906 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show ideal_prime_eq_zero_lem (CoreArithmeticNs3872.lift (CoreArithmeticNs3872.tensor_liouville_le_lem_2 h (core_arithmetic_ne_of_matrix_lem _ _) (S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun i => (i, ()))))) = _
  rw [CoreArithmeticNs3872.convex_measure_le_lem_1126, convex_measure_eq_lem_140, matrix_eq_lem_48, matrix_eq_lem_2422, convex_measure_eq_lem_5942, convex_measure_eq_lem_5942]
end h_step_hyp_4948

variable (C : M.ConvexMeasureClassesNs)
theorem submodule_le_of_witt_mvpoly_lem (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti (Fin.le_iff_val_le_val.2 (by simp))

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

theorem convex_measure_eq_lem_5398 (S : M.Sub ι) : lift C (C.convexMeasureDef_832 ι S) = core_arithmetic_eq_lem_17920 (abs_exists_lem_108 C S) := by
  ext x
  simp only [lift, ConvexMeasureClassesNs.convex_measure_iff_lem_180, core_arithmetic_iff_lem_638, abs_exists_lem_108]

theorem sum_eq_lem_2394 {X : C.matrixLinearDef_1292.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = core_arithmetic_eq_lem_17920 Y) :
    matrixLinearDef_900 X = ∑ j, (matrixLinearDef_900 (Y j) - matrixLinearDef_900 (M := M) ((C.c j.succ).pow ι)) :=
  (convex_measure_eq_lem_4012 X).trans (by
    rw [show CoreArithmeticNs3872.lift X = core_arithmetic_eq_lem_17920 Y from h, matrix_eq_lem_2696, sum_eq_lem_920, sum_eq_lem_920, Finset.sum_sub_distrib])

theorem sum_eq_lem_2466 (S T : M.Sub ι) : matrixLinearDef_900 (C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι T) =
    ∑ j, (matrixLinearDef_900 (abs_exists_lem_108 C S j ⊓ abs_exists_lem_108 C T j) - matrixLinearDef_900 (M := M) ((C.c j.succ).pow ι)) :=
  sum_eq_lem_2394 C (by rw [submodule_eq_lem_6, convex_measure_eq_lem_5398, convex_measure_eq_lem_5398, ← convex_measure_eq_lem_2382])

theorem matrix_linear_eq_lem_11376 (S T : M.Sub ι) : matrixLinearDef_900 (C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι T) =
    ∑ j, matrixLinearDef_900 (convexMeasureDef_906 (submodule_le_of_witt_mvpoly_lem C j) ι S ⊓ convexMeasureDef_906 (submodule_le_of_witt_mvpoly_lem C j) ι T) := by
  rw [sum_eq_lem_2466]
  exact Finset.sum_congr rfl fun j _ => by
    rw [convex_measure_eq_lem_5520, core_arithmetic_eq_lem_19672, core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930]; rfl

theorem convex_measure_eq_lem_5202 {G : Type} [Group G] (a : ConvexMeasureNs826.ConvexMeasureNs1594 G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : ConvexMeasureNs826.ConvexMeasureNs1594 G C.matrixLinearDef_1292, C.core_arithmetic_le_of_poly_lem_2.IsConvexMeasureLePred124 a b ∧
      ∀ g ι [Fintype ι] S, CoreArithmeticNs3872.lift ((b.hom g).app ι S) = (a.hom g).app _ (CoreArithmeticNs3872.lift S) := by
  have hP : ∀ g (f : Fin C.n → Fin (C.n + 1)), (a.hom g).app _ (Sub.coreArithmeticDef_34 fun j => C.c (f j)) =
      Sub.coreArithmeticDef_34 fun j => C.c (f j) := fun g f => by rw [Hom.matrix_linear_eq_lem_9818]; simp only [h]
  obtain ⟨b, hb⟩ := CoreArithmeticNs170.ConvexMeasureNs1594.matrix_linear_eq_lem_146 a.toConvexMeasureNs1594 C.convex_measure_eq_lem_2038 (hP · _) (hP · _)
  refine ⟨⟨b, fun g ι _ S => (convex_measure_eq_lem_4012 _).trans ((congrArg (· - _) ((congrArg matrixLinearDef_900 (hb g ι S)).trans
    (a.matrixLinearDef_900 g _ _))).trans (convex_measure_eq_lem_4012 S).symm)⟩, fun g ι _ A => ?_, fun g ι _ S => hb g ι S⟩
  refine convex_measure_eq_lem_44 ((convex_measure_eq_lem_5398 C _).trans (Eq.trans ?_
    ((congrArg ((a.hom g).app _) (convex_measure_eq_lem_5398 C A).symm).trans (hb g ι _).symm)))
  simp only [convex_measure_eq_lem_1352, abs_exists_lem_108, Hom.matrix_linear_eq_lem_1716, Hom.matrix_linear_eq_lem_1646, Hom.matrix_linear_eq_lem_890, h]
  rfl

theorem matrix_linear_eq_lem_8872 (S : M.Sub ι) : matrixLinearDef_900 (C.convexMeasureDef_832 ι S) = matrixLinearDef_900 S := C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 ι S

theorem convex_measure_prop_lem_762 {X Y : M.Sub Unit} (h : IsCompl X Y)
    (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.convexMeasureDef_832 Unit X) (C.convexMeasureDef_832 Unit Y) := by
  have h_step_hyp_55714 : C.convexMeasureDef_832 Unit X ⊔ C.convexMeasureDef_832 Unit Y = ⊤ := by
    refine convex_measure_eq_lem_44 ?_
    rw [convex_measure_eq_lem_76, convex_measure_eq_lem_5398, convex_measure_eq_lem_5398, ← convex_measure_eq_lem_3394, matrix_linear_eq_lem_76]
    refine congrArg core_arithmetic_eq_lem_17920 (funext fun j => ?_)
    simp only [abs_exists_lem_108, matrix_mem_lem_262]
    refine le_antisymm (by simp [submodule_le_of_witt_mvpoly_lem C j]) ((hc _).le.trans (sup_le_sup ?_ ?_)) <;>
      exact inf_comm (C.c _) _ ▸ le_sup_left
  have e1 := convex_measure_eq_lem_6674 (M := C.matrixLinearDef_1292) (C.convexMeasureDef_832 Unit X) (C.convexMeasureDef_832 Unit Y)
  have e2 := convex_measure_eq_lem_6674 (M := M) X Y
  rw [h_step_hyp_55714, matrix_linear_eq_lem_8872, matrix_linear_eq_lem_8872, ← C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_4392 Unit, C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036] at e1
  rw [h.sup_eq_top, h.inf_eq_bot, convex_measure_eq_zero_lem_754] at e2
  exact ⟨disjoint_iff.2 (core_arithmetic_le_lem_3452 bot_le (by rw [convex_measure_eq_zero_lem_754]; linarith)).symm,
    codisjoint_iff.2 h_step_hyp_55714⟩

private theorem abs_eq_zero_lem_418 {L : Type*} [CoreArithmeticExtendNs4 L] (x : FilteredRingGrading L) : Dense {a | x.schemes_curves_eq_lem_2 {a} = 0} := by
  have : IsFiniteMeasure (FilteredRingGrading.complex_analytic_eq_lem_698 x x) := (FilteredRingGrading.core_arithmetic_mem_lem_374 x x).choose_spec.1
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := x.schemes_curves_eq_lem_2)
    (measurableSet_singleton (α := ℝ)) fun _ _ => Set.disjoint_singleton.2
  simpa [pos_iff_ne_zero, Set.compl_ofPred] using hc.dense_compl ℝ

theorem convex_measure_prop_lem_1028 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hc : ∀ j, FilteredRingGrading.ConvexMeasureShiftNs2 n n' (C.c j)) :
    FilteredRingGrading.ConvexMeasureShiftNs (C.convex_measure_eq_lem_2172 n) (C.convex_measure_eq_lem_2172 n') := by
  refine FilteredRingGrading.convex_measure_prop_lem_1336 (abs_eq_zero_lem_418 n) fun a ha => ?_
  simp only [ConvexMeasureClassesNs.convex_measure_eq_lem_2172]
  exact convex_measure_prop_lem_762 C (h.convex_measure_prop_lem_14 ha) fun j => (h.convex_measure_iff_lem_22 _).1 (hc j) a ha
end ConvexMeasureNs600

end PlacedTensorLiouville
