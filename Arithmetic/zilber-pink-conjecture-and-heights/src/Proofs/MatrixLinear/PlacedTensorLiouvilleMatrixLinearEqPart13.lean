module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart71

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

private theorem matrix_linear_eq_lem_8894 {α : Type*} [Lattice α] [IsModularLattice α] {S T a b : α} (hba : b ≤ a)
    (ha : a ≤ T ∨ T ≤ a) (hb : b ≤ T ∨ T ≤ b) : S ⊓ T ⊓ a ⊔ b = (S ⊓ a ⊔ b) ⊓ (T ⊓ a ⊔ b) := by
  rcases ha with ha | ha
  · simp [inf_assoc, ha, hba]
  rcases hb with hb | hb
  · rw [inf_eq_left.2 ha, inf_eq_left.2 (inf_le_right.trans ha), sup_eq_left.2 hb, sup_comm (S ⊓ a),
      sup_inf_assoc_of_le _ hb, inf_assoc, inf_eq_right.2 ha, sup_comm]
  · simp [(inf_le_left.trans inf_le_right).trans hb, inf_le_left.trans hb]

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem matrix_linear_eq_lem_7532 (U : M.Sub Unit) : U.pow Unit = U := by
  ext x
  exact ⟨fun h => Sub.submodule_iff_lem_6.1 h (), fun h => Sub.submodule_iff_lem_6.2 fun _ => h⟩

def core_arithmetic_eq_lem_17920 (T : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.coreArithmeticDef_34 T).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun p : ι × J => (p.1, (), p.2))

private theorem convex_measure_eq_lem_3226 (T : J → M.Sub ι) :
    core_arithmetic_eq_lem_17920 T = (Sub.coreArithmeticDef_34 T).map (IsCoreArithmeticExistsPred526 R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.matrix_linear_eq_of_matrix_lem_1352 (by rw [matrix_eq_lem_2946]; exact matrix_eq_lem_1206) (by rw [matrix_eq_lem_2946]; exact matrix_eq_lem_1206)
    _).symm

theorem core_arithmetic_iff_lem_638 {T : J → M.Sub ι} {x} : x ∈ (core_arithmetic_eq_lem_17920 T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 := by
  rw [core_arithmetic_eq_lem_17920, Sub.matrix_linear_iff_lem_450, Sub.matrix_linear_iff_lem_6]
  rfl

theorem convex_measure_eq_lem_2382 (S T : J → M.Sub ι) : core_arithmetic_eq_lem_17920 S ⊓ core_arithmetic_eq_lem_17920 T = core_arithmetic_eq_lem_17920 fun j => S j ⊓ T j := by
  ext x
  simp only [Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, core_arithmetic_iff_lem_638, forall_and]

theorem core_arithmetic_le_lem_6272 {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : core_arithmetic_eq_lem_17920 S ≤ core_arithmetic_eq_lem_17920 T :=
  Sub.convex_measure_iff_lem.2 fun _ hx => core_arithmetic_iff_lem_638.2 fun j => Sub.convex_measure_iff_lem.1 (h j) (core_arithmetic_iff_lem_638.1 hx j)

theorem convex_measure_eq_lem_3394 (S T : J → M.Sub ι) : core_arithmetic_eq_lem_17920 S ⊔ core_arithmetic_eq_lem_17920 T = core_arithmetic_eq_lem_17920 fun j => S j ⊔ T j := by
  rw [convex_measure_eq_lem_3226, convex_measure_eq_lem_3226, convex_measure_eq_lem_3226, ← Sub.core_arithmetic_prop_of_matrix_lem_2, Sub.submodule_eq_lem_424]

theorem matrix_eq_lem_2696 (U : J → M.Sub Unit) : (Sub.coreArithmeticDef_34 U).polynomial_rings_eq_lem_4394 ι = core_arithmetic_eq_lem_17920 fun j => (U j).pow ι := by
  ext x
  simp only [Sub.core_arithmetic_iff_of_matrix_lem_14, Sub.matrix_linear_iff_lem_6, core_arithmetic_iff_lem_638, Sub.submodule_iff_lem_6]
  exact forall_comm

theorem _root_.PlacedTensorLiouville.CoreArithmeticNs170.Hom.convex_measure_eq_lem_1352 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (core_arithmetic_eq_lem_17920 T) = core_arithmetic_eq_lem_17920 fun j => φ.app ι (T j) := by
  rw [convex_measure_eq_lem_3226, convex_measure_eq_lem_3226, φ.core_arithmetic_eq_lem_4674, φ.matrix_linear_eq_lem_9818]
end CoreArithmeticNs170.Sub

namespace CoreArithmeticNs3872
variable {R : Type} [CommRing R] {M : CoreArithmeticNs3872.{u} R} {κ : Type} [Fintype κ] {A B : M.toCoreArithmeticNs170.Sub κ}
  {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem matrix_linear_iff_lem_552 (U : (M.cont_measurable_norm_eq_lem A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι)).1 ↔
      ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨hx, hU⟩ i => ⟨fun _ => hx i, CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 hU i⟩,
    fun H => ⟨fun i => (H i).1 (), CoreArithmeticNs170.Sub.submodule_iff_lem_6.2 fun i => (H i).2⟩⟩
end CoreArithmeticNs3872

namespace ConvexMeasureNs826.ConvexMeasureClassesNs
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} (C : M.ConvexMeasureClassesNs) {ι : Type} [Fintype ι]
open CoreArithmeticNs170.Sub CoreArithmeticNs3666

def InjSurjStruct (S : C.matrixLinearDef_1292.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CoreArithmeticNs3872.lift S
theorem inj_iff_lem_4 {S T : C.matrixLinearDef_1292.Sub ι} : C.InjSurjStruct S ≤ C.InjSurjStruct T ↔ S ≤ T := CoreArithmeticNs3872.inj_iff_lem
theorem inj_eq_lem_16 : Function.Injective (C.InjSurjStruct (ι := ι)) := CoreArithmeticNs3872.inj_eq_lem_8
theorem core_arithmetic_eq_lem_19672 (S T : C.matrixLinearDef_1292.Sub ι) : C.InjSurjStruct (S ⊓ T) = C.InjSurjStruct S ⊓ C.InjSurjStruct T := CoreArithmeticNs3872.submodule_eq_lem_6 S T
theorem matrix_eq_lem_2522 (S T : C.matrixLinearDef_1292.Sub ι) : C.InjSurjStruct (S ⊔ T) = C.InjSurjStruct S ⊔ C.InjSurjStruct T := CoreArithmeticNs3872.convex_measure_eq_lem_76 S T

theorem matrix_linear_eq_lem_9484 (S : M.Sub ι) :
    C.InjSurjStruct (C.convexMeasureDef_832 ι S) = core_arithmetic_eq_lem_17920 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι := by
  ext x
  exact (C.convex_measure_iff_lem_180 S x).trans core_arithmetic_iff_lem_638.symm

theorem matrix_linear_le_lem_2254 (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
  matrix_linear_le_lem_1692 (C.submodule_le_of_witt_mvpoly_lem j)

theorem matrix_linear_eq_lem_2278 {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.convexMeasureDef_832 ι (S ⊓ T) = C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι T := by
  apply C.inj_eq_lem_16
  rw [core_arithmetic_eq_lem_19672, matrix_linear_eq_lem_9484, matrix_linear_eq_lem_9484, matrix_linear_eq_lem_9484, convex_measure_eq_lem_2382]
  congr 1
  funext j
  exact matrix_linear_eq_lem_8894 (C.matrix_linear_le_lem_2254 j) (h j.castSucc) (h j.succ)

theorem matrix_linear_eq_lem_10666 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) = FilteredRingGrading.complex_analytic_eq_lem_698 x y := by
  refine (FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => ?_).symm
  rw [FilteredRingGrading.tendsto_eq_lem_66]
  show val (C.convexMeasureDef_832 Unit (x.step a) ⊓ C.convexMeasureDef_832 Unit (y.step b)) = _
  rw [← C.matrix_linear_eq_lem_2278 fun j => by rw [matrix_linear_eq_lem_7532]; exact h j b]
  exact (C.convex_measure_iff_lem_188 Unit).choose_spec.1 _

theorem matrix_linear_eq_lem_7500 (x : M.F) {y : M.F}
    (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    tensorLiouvilleDef_126 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) = tensorLiouvilleDef_126 x y := by
  rw [FilteredRingGrading.integral_eq_lem_164, FilteredRingGrading.integral_eq_lem_164, C.matrix_linear_eq_lem_10666 x h]

open Classical in
def witt_subspace_eq_lem_1396 (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit :=
  if p j then C.c j.castSucc else C.c j.succ

theorem matrix_linear_le_lem_1384 (p) (j : Fin C.n) : C.c j.succ ≤ C.witt_subspace_eq_lem_1396 p j := by
  unfold witt_subspace_eq_lem_1396; split_ifs <;> simp [C.submodule_le_of_witt_mvpoly_lem j]
theorem matrix_linear_le_lem_1744 (p) (j : Fin C.n) : C.witt_subspace_eq_lem_1396 p j ≤ C.c j.castSucc := by
  unfold witt_subspace_eq_lem_1396; split_ifs <;> simp [C.submodule_le_of_witt_mvpoly_lem j]
theorem matrix_linear_eq_lem_13474 {p} {j : Fin C.n} (h : p j) : C.witt_subspace_eq_lem_1396 p j = C.c j.castSucc := by
  simp [witt_subspace_eq_lem_1396, h]
theorem matrix_linear_eq_lem_11008 {p} {j : Fin C.n} (h : ¬p j) : C.witt_subspace_eq_lem_1396 p j = C.c j.succ := by
  simp [witt_subspace_eq_lem_1396, h]

def poly_tot_deg_mem_of_mvpoly_lem (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.matrixLinearDef_1292.Sub ι :=
  CoreArithmeticNs3872.tensor_liouville_le_lem_2 C.convex_measure_eq_lem_2038 (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_eq_lem_17920 fun j => (C.witt_subspace_eq_lem_1396 p j).pow ι)

private theorem core_arithmetic_eq_lem_7062 {p q : Fin C.n → Prop} (h : ∀ j, p j ↔ q j) :
    C.poly_tot_deg_mem_of_mvpoly_lem ι p = C.poly_tot_deg_mem_of_mvpoly_lem ι q := by
  obtain rfl : p = q := funext fun j => propext (h j)
  rfl

theorem core_arithmetic_eq_lem_11518 : C.InjSurjStruct (⊤ : C.matrixLinearDef_1292.Sub ι) = core_arithmetic_eq_lem_17920 fun j => (C.c j.castSucc).pow ι :=
  CoreArithmeticNs3872.matrix_linear_eq_lem_76.trans (matrix_eq_lem_2696 _)
theorem matrix_eq_lem_1676 : C.InjSurjStruct (⊥ : C.matrixLinearDef_1292.Sub ι) = core_arithmetic_eq_lem_17920 fun j => (C.c j.succ).pow ι :=
  CoreArithmeticNs3872.convex_measure_eq_lem_102.trans (matrix_eq_lem_2696 _)

theorem matrix_linear_eq_lem_12086 (p : Fin C.n → Prop) :
    C.InjSurjStruct (C.poly_tot_deg_mem_of_mvpoly_lem ι p) = core_arithmetic_eq_lem_17920 fun j => (C.witt_subspace_eq_lem_1396 p j).pow ι := by
  rw [InjSurjStruct, poly_tot_deg_mem_of_mvpoly_lem, CoreArithmeticNs3872.convex_measure_le_lem_1126, matrix_eq_lem_2696, matrix_eq_lem_2696, convex_measure_eq_lem_2382, convex_measure_eq_lem_3394]
  congr 1
  funext j
  rw [inf_eq_left.2 (matrix_linear_le_lem_1692 (C.matrix_linear_le_lem_1744 p j)), sup_eq_left.2 (matrix_linear_le_lem_1692 (C.matrix_linear_le_lem_1384 p j))]

theorem matrix_linear_iff_lem_1282 (p : Fin C.n → Prop) : (C.poly_tot_deg_mem_of_mvpoly_lem Unit p).pow ι = C.poly_tot_deg_mem_of_mvpoly_lem ι p := by
  apply C.inj_eq_lem_16
  ext x
  rw [C.matrix_linear_eq_lem_12086, core_arithmetic_iff_lem_638]
  refine (CoreArithmeticNs3872.matrix_linear_iff_lem_552 (C.poly_tot_deg_mem_of_mvpoly_lem Unit p) x).trans ?_
  simp only [show CoreArithmeticNs3872.lift (C.poly_tot_deg_mem_of_mvpoly_lem Unit p) = _ from C.matrix_linear_eq_lem_12086 p, core_arithmetic_iff_lem_638, matrix_linear_eq_lem_7532, submodule_iff_lem_6]
  exact forall_comm

theorem core_arithmetic_eq_lem_24246 (p q : Fin C.n → Prop) :
    C.poly_tot_deg_mem_of_mvpoly_lem ι p ⊔ C.poly_tot_deg_mem_of_mvpoly_lem ι q = C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => p j ∨ q j := by
  apply C.inj_eq_lem_16
  rw [matrix_eq_lem_2522, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, convex_measure_eq_lem_3394]
  congr 1
  funext j
  rw [← submodule_eq_lem_430]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [witt_subspace_eq_lem_1396, hp, hq, C.submodule_le_of_witt_mvpoly_lem j]

theorem matrix_linear_lt_lem_218 (p q : Fin C.n → Prop) :
    C.poly_tot_deg_mem_of_mvpoly_lem ι p ⊓ C.poly_tot_deg_mem_of_mvpoly_lem ι q = C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => p j ∧ q j := by
  apply C.inj_eq_lem_16
  rw [core_arithmetic_eq_lem_19672, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, convex_measure_eq_lem_2382]
  congr 1
  funext j
  rw [← submodule_eq_lem_288]
  congr 1
  by_cases hp : p j <;> by_cases hq : q j <;>
    simp [witt_subspace_eq_lem_1396, hp, hq, C.submodule_le_of_witt_mvpoly_lem j]

theorem matrix_linear_eq_lem_7244 {p : Fin C.n → Prop} (h : ∀ j, p j) : C.poly_tot_deg_mem_of_mvpoly_lem ι p = ⊤ := by
  apply C.inj_eq_lem_16
  rw [matrix_linear_eq_lem_12086, core_arithmetic_eq_lem_11518]
  simp [witt_subspace_eq_lem_1396, h]
theorem matrix_linear_mem_lem_2680 {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.poly_tot_deg_mem_of_mvpoly_lem ι p = ⊥ := by
  apply C.inj_eq_lem_16
  rw [matrix_linear_eq_lem_12086, matrix_eq_lem_1676]
  simp [witt_subspace_eq_lem_1396, h]

theorem matrix_linear_mem_lem_74 (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.poly_tot_deg_mem_of_mvpoly_lem ι (· = j) = C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => j ∈ s ∧ p j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [C.matrix_linear_mem_lem_2680 fun j h => by simp at h]
    simp
  | @insert a s ha ih =>
    rw [Finset.iSup_insert, ih]
    by_cases hp : p a <;>
      simp only [hp, iSup_pos, iSup_neg, not_false_eq_true, core_arithmetic_eq_lem_24246, bot_sup_eq] <;>
      exact C.core_arithmetic_eq_lem_7062 fun j => by aesop

theorem matrix_linear_eq_lem_1454 (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.convexMeasureDef_832 ι S = C.convexMeasureDef_832 ι S ⊓ C.poly_tot_deg_mem_of_mvpoly_lem ι p ⊔ C.convexMeasureDef_832 ι S ⊓ C.poly_tot_deg_mem_of_mvpoly_lem ι q := by
  apply C.inj_eq_lem_16
  rw [matrix_eq_lem_2522, core_arithmetic_eq_lem_19672, core_arithmetic_eq_lem_19672, matrix_linear_eq_lem_9484, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, convex_measure_eq_lem_2382, convex_measure_eq_lem_2382,
    convex_measure_eq_lem_3394]
  congr 1
  funext j
  rcases h j with h | h <;> simp [C.matrix_linear_eq_lem_13474 h, C.matrix_linear_le_lem_2254 j]

def matrixLinearDef_390 (v : Fin C.n → ℝ) : C.matrixLinearDef_1292.F := FilteredRingGrading.core_arithmetic_eq_lem_224 Finset.univ (fun j => C.poly_tot_deg_mem_of_mvpoly_lem Unit (· = j)) v (by
  simpa using (C.matrix_linear_mem_lem_74 (ι := Unit) Finset.univ fun _ => True).trans
    (C.matrix_linear_eq_lem_7244 fun j => ⟨Finset.mem_univ j, trivial⟩))

theorem matrix_linear_le_lem_2356 (v : Fin C.n → ℝ) (a : ℝ) :
    (C.matrixLinearDef_390 v).step a = C.poly_tot_deg_mem_of_mvpoly_lem Unit fun j => a ≤ v j := by
  rw [matrixLinearDef_390, FilteredRingGrading.convex_measure_le_lem_3512, matrix_linear_mem_lem_74]
  exact C.core_arithmetic_eq_lem_7062 fun j => by simp

theorem matrix_linear_le_lem_352 (v : Fin C.n → ℝ) (a : ℝ) :
    (convexMeasureDef_772 ι (C.matrixLinearDef_390 v)).step a = C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => a ≤ v j := by
  rw [convex_measure_eq_lem_3978, matrix_linear_le_lem_2356, matrix_linear_iff_lem_1282]

theorem matrix_linear_le_lem_1534 {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => a ≤ v j) (C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => -a ≤ -v j) := by
  have e : ∀ j, -a ≤ -v j ↔ ¬a ≤ v j := fun j => by
    rw [neg_le_neg_iff, not_le]
    exact ⟨fun h => lt_of_le_of_ne h fun e => ha ⟨j, e⟩, le_of_lt⟩
  refine IsCompl.of_eq ?_ ?_
  · rw [matrix_linear_lt_lem_218]
    exact C.matrix_linear_mem_lem_2680 fun j h => (e j).1 h.2 h.1
  · rw [core_arithmetic_eq_lem_24246]
    exact C.matrix_linear_eq_lem_7244 fun j => (em _).imp id fun h => (e j).2 h

theorem matrix_linear_eq_lem_3322 (v : Fin C.n → ℝ) : FilteredRingGrading.ConvexMeasureShiftNs (C.matrixLinearDef_390 v) (C.matrixLinearDef_390 fun j => -v j) :=
  FilteredRingGrading.convex_measure_prop_lem_1336 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [matrix_linear_le_lem_2356, matrix_linear_le_lem_2356]
    exact C.matrix_linear_le_lem_1534 ha

theorem matrix_linear_eq_lem_11202 (v : Fin C.n → ℝ) :
    FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_772 ι (C.matrixLinearDef_390 v)) (convexMeasureDef_772 ι (C.matrixLinearDef_390 fun j => -v j)) :=
  FilteredRingGrading.convex_measure_prop_lem_1336 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [matrix_linear_le_lem_352, matrix_linear_le_lem_352]
    exact C.matrix_linear_le_lem_1534 ha

theorem matrix_linear_eq_lem_6536 (v : Fin C.n → ℝ) (S : M.Sub ι) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι (C.matrixLinearDef_390 v)) (convexMeasureDef_772 ι (C.matrixLinearDef_390 fun j => -v j)) (C.convexMeasureDef_832 ι S) := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_22 (C.matrix_linear_eq_lem_11202 v)]
  intro a _
  rw [matrix_linear_le_lem_352, matrix_linear_le_lem_352]
  exact C.matrix_linear_eq_lem_1454 S fun j => (le_total a (v j)).imp id neg_le_neg

theorem matrix_linear_eq_lem_2792 (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (C.matrixLinearDef_390 v) (C.matrixLinearDef_390 fun j => -v j) (C.convexMeasureDef_832 Unit S) := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_iff_lem_22 (C.matrix_linear_eq_lem_3322 v)]
  intro a _
  rw [matrix_linear_le_lem_2356, matrix_linear_le_lem_2356]
  exact C.matrix_linear_eq_lem_1454 S fun j => (le_total a (v j)).imp id neg_le_neg

theorem matrix_linear_eq_lem_13276 {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.convex_measure_eq_lem_2172 V = C.matrixLinearDef_390 v := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  rw [matrix_linear_le_lem_2356]
  show C.convexMeasureDef_832 Unit (V.step a) = _
  apply C.inj_eq_lem_16
  rw [matrix_linear_eq_lem_9484, matrix_linear_eq_lem_12086]
  congr 1
  funext j
  simp only [matrix_linear_eq_lem_7532]
  by_cases hj : a ≤ v j
  · simp [witt_subspace_eq_lem_1396, hj, (h₁ j).trans (V.anti hj), C.submodule_le_of_witt_mvpoly_lem j]
  · simpa [witt_subspace_eq_lem_1396, hj] using inf_le_left.trans (h₂ j a (not_le.1 hj))

theorem matrix_linear_eq_lem_13592 {G : Type} [Group G] {a : ConvexMeasureNs1594 G M} {b : ConvexMeasureNs1594 G C.matrixLinearDef_1292}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, CoreArithmeticNs3872.lift ((b.hom g).app ι S) = (a.hom g).app _ (CoreArithmeticNs3872.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.convexMeasureDef_370 g (C.matrixLinearDef_390 v) = C.matrixLinearDef_390 v := by
  refine FilteredRingGrading.ext (funext fun c => ?_)
  rw [ConvexMeasureNs1594.convex_measure_eq_lem_1106, matrix_linear_le_lem_2356]
  apply C.inj_eq_lem_16
  rw [matrix_linear_eq_lem_12086, InjSurjStruct, hb, show CoreArithmeticNs3872.lift (C.poly_tot_deg_mem_of_mvpoly_lem Unit _) = _ from C.matrix_linear_eq_lem_12086 _, CoreArithmeticNs170.Hom.convex_measure_eq_lem_1352]
  congr 1
  funext j
  rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_890]
  congr 1
  unfold witt_subspace_eq_lem_1396
  split_ifs <;> exact ha g _
end ConvexMeasureNs826.ConvexMeasureClassesNs

end PlacedTensorLiouville
