module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart27

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι J : Type} [Fintype ι] [Fintype J]

theorem matrix_linear_eq_lem_7532 (U : M.Sub Unit) : U.pow Unit = U :=
  Sub.ext fun _ => submodule_iff_lem_6.trans ⟨fun h => h (), fun h _ => h⟩

def core_arithmetic_eq_lem_17920 (T : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.coreArithmeticDef_34 T).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun p : ι × J => (p.1, (), p.2))

theorem core_arithmetic_iff_lem_638 {T : J → M.Sub ι} {x} : x ∈ (core_arithmetic_eq_lem_17920 T).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (T j).1 :=
  matrix_linear_iff_lem_450.trans matrix_linear_iff_lem_6

theorem convex_measure_eq_lem_2382 (S T : J → M.Sub ι) : core_arithmetic_eq_lem_17920 S ⊓ core_arithmetic_eq_lem_17920 T = core_arithmetic_eq_lem_17920 fun j => S j ⊓ T j :=
  Sub.ext fun x => by simp only [matrix_linear_eq_lem_22, Submodule.mem_inf, core_arithmetic_iff_lem_638, forall_and]

theorem core_arithmetic_le_lem_6272 {S T : J → M.Sub ι} (h : ∀ j, S j ≤ T j) : core_arithmetic_eq_lem_17920 S ≤ core_arithmetic_eq_lem_17920 T := matrix_le_lem_8 _ (matrix_linear_le_lem_38 h)

theorem convex_measure_eq_lem_3394 (S T : J → M.Sub ι) : core_arithmetic_eq_lem_17920 S ⊔ core_arithmetic_eq_lem_17920 T = core_arithmetic_eq_lem_17920 fun j => S j ⊔ T j := by
  refine le_antisymm (sup_le (core_arithmetic_le_lem_6272 fun _ => le_sup_left) (core_arithmetic_le_lem_6272 fun _ => le_sup_right)) fun x hx => ?_
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (core_arithmetic_iff_lem_638.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, core_arithmetic_iff_lem_638.2 ha, fun p => b p.2.2 p.1, core_arithmetic_iff_lem_638.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem matrix_eq_lem_2696 (U : J → M.Sub Unit) : (Sub.coreArithmeticDef_34 U).polynomial_rings_eq_lem_4394 ι = core_arithmetic_eq_lem_17920 fun j => (U j).pow ι :=
  Sub.ext fun x => by
    simp only [core_arithmetic_iff_of_matrix_lem_14, matrix_linear_iff_lem_6, core_arithmetic_iff_lem_638, submodule_iff_lem_6]
    exact forall_comm

theorem _root_.PlacedTensorLiouville.CoreArithmeticNs170.Hom.convex_measure_eq_lem_1352 {N : CoreArithmeticNs170.{u} R} (φ : M.Hom N) (T : J → M.Sub ι) :
    φ.app _ (core_arithmetic_eq_lem_17920 T) = core_arithmetic_eq_lem_17920 fun j => φ.app ι (T j) := by
  rw [core_arithmetic_eq_lem_17920, φ.matrix_fld_26, φ.matrix_linear_eq_lem_9818, core_arithmetic_eq_lem_17920]
end CoreArithmeticNs170.Sub

namespace CoreArithmeticNs3872
variable {R : Type} [CommRing R] {M : CoreArithmeticNs3872.{u} R} {κ : Type} [Fintype κ] {A B : M.toCoreArithmeticNs170.Sub κ} {hBA : B ≤ A}
  {h : M.rel A B ≠ ∞} {ι : Type} [Fintype ι]
theorem matrix_linear_iff_lem_552 (U : (M.cont_measurable_norm_eq_lem A B hBA h).Sub Unit) (x : ι × κ → M.W) :
    x ∈ (lift (U.pow ι : (M.cont_measurable_norm_eq_lem A B hBA h).Sub ι)).1 ↔ ∀ i, (fun p : Unit × κ => x (i, p.2)) ∈ (lift U).1 :=
  ⟨fun ⟨e, hx⟩ i => ⟨fun _ => e i, CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 hx i⟩,
    fun hx => ⟨fun i => (hx i).1 (), CoreArithmeticNs170.Sub.submodule_iff_lem_6.2 fun i => (hx i).2⟩⟩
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
    C.InjSurjStruct (C.convexMeasureDef_832 ι S) = core_arithmetic_eq_lem_17920 fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι :=
  CoreArithmeticNs170.Sub.ext fun x => (C.convex_measure_iff_lem_180 S x).trans core_arithmetic_iff_lem_638.symm

theorem matrix_linear_le_lem_2254 (j : Fin C.n) : (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι := matrix_linear_le_lem_1692 (C.submodule_le_of_witt_mvpoly_lem j)

theorem matrix_linear_eq_lem_2278 {S T : M.Sub ι} (h : ∀ j, (C.c j).pow ι ≤ T ∨ T ≤ (C.c j).pow ι) :
    C.convexMeasureDef_832 ι (S ⊓ T) = C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι T := by
  refine C.inj_eq_lem_16 ?_
  rw [core_arithmetic_eq_lem_19672, matrix_linear_eq_lem_9484, matrix_linear_eq_lem_9484, matrix_linear_eq_lem_9484, convex_measure_eq_lem_2382]
  refine congrArg core_arithmetic_eq_lem_17920 (funext fun j => ?_)
  have l := C.matrix_linear_le_lem_2254 (ι := ι) j
  rcases h j.succ with e | e
  · rw [sup_eq_left.2 (le_inf e l), sup_comm (S ⊓ _), sup_inf_assoc_of_le _ (le_inf e l), sup_comm]
    congr 1; ac_rfl
  · rw [sup_eq_right.2 ((inf_le_left.trans inf_le_right).trans e), sup_eq_right.2 (inf_le_left.trans e),
      inf_eq_right.2 le_sup_right]

theorem matrix_linear_eq_lem_10666 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    FilteredRingGrading.complex_analytic_eq_lem_698 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) = FilteredRingGrading.complex_analytic_eq_lem_698 x y :=
  FilteredRingGrading.convex_measure_eq_lem_4326 _ _ fun a b => by
    rw [FilteredRingGrading.tendsto_eq_lem_66]
    exact (C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 Unit _).symm.trans
      (congrArg matrixLinearDef_900 (C.matrix_linear_eq_lem_2278 fun j => by rw [matrix_linear_eq_lem_7532]; exact h j b))

theorem matrix_linear_eq_lem_7500 (x : M.F) {y : M.F} (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    tensorLiouvilleDef_126 (C.convex_measure_eq_lem_2172 x) (C.convex_measure_eq_lem_2172 y) = tensorLiouvilleDef_126 x y := by rw [FilteredRingGrading.integral_eq_lem_164, FilteredRingGrading.integral_eq_lem_164, C.matrix_linear_eq_lem_10666 x h]

open Classical in
def witt_subspace_eq_lem_1396 (p : Fin C.n → Prop) (j : Fin C.n) : M.Sub Unit := if p j then C.c j.castSucc else C.c j.succ

theorem matrix_linear_le_lem_1384 (p) (j : Fin C.n) : C.c j.succ ≤ C.witt_subspace_eq_lem_1396 p j := by
  rw [witt_subspace_eq_lem_1396]; split_ifs; exacts [C.submodule_le_of_witt_mvpoly_lem j, le_rfl]
theorem matrix_linear_le_lem_1744 (p) (j : Fin C.n) : C.witt_subspace_eq_lem_1396 p j ≤ C.c j.castSucc := by
  rw [witt_subspace_eq_lem_1396]; split_ifs; exacts [le_rfl, C.submodule_le_of_witt_mvpoly_lem j]
theorem matrix_linear_eq_lem_13474 {p} {j : Fin C.n} (h : p j) : C.witt_subspace_eq_lem_1396 p j = C.c j.castSucc := ite_eq_left h
theorem matrix_linear_eq_lem_11008 {p} {j : Fin C.n} (h : ¬p j) : C.witt_subspace_eq_lem_1396 p j = C.c j.succ := ite_eq_right h

def poly_tot_deg_mem_of_mvpoly_lem (ι : Type) [Fintype ι] (p : Fin C.n → Prop) : C.matrixLinearDef_1292.Sub ι :=
  CoreArithmeticNs3872.tensor_liouville_le_lem_2 C.convex_measure_eq_lem_2038 (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_eq_lem_17920 fun j => (C.witt_subspace_eq_lem_1396 p j).pow ι)

theorem core_arithmetic_eq_lem_11518 : C.InjSurjStruct (⊤ : C.matrixLinearDef_1292.Sub ι) = core_arithmetic_eq_lem_17920 fun j => (C.c j.castSucc).pow ι :=
  CoreArithmeticNs3872.matrix_linear_eq_lem_76.trans (matrix_eq_lem_2696 _)
theorem matrix_eq_lem_1676 : C.InjSurjStruct (⊥ : C.matrixLinearDef_1292.Sub ι) = core_arithmetic_eq_lem_17920 fun j => (C.c j.succ).pow ι :=
  CoreArithmeticNs3872.convex_measure_eq_lem_102.trans (matrix_eq_lem_2696 _)

theorem matrix_linear_eq_lem_12086 (p : Fin C.n → Prop) : C.InjSurjStruct (C.poly_tot_deg_mem_of_mvpoly_lem ι p) = core_arithmetic_eq_lem_17920 fun j => (C.witt_subspace_eq_lem_1396 p j).pow ι := by
  refine (CoreArithmeticNs3872.convex_measure_le_lem_1126 _).trans ?_
  rw [matrix_eq_lem_2696, matrix_eq_lem_2696, inf_eq_left.2 (core_arithmetic_le_lem_6272 fun j => matrix_linear_le_lem_1692 (C.matrix_linear_le_lem_1744 p j)),
    sup_eq_left.2 (core_arithmetic_le_lem_6272 fun j => matrix_linear_le_lem_1692 (C.matrix_linear_le_lem_1384 p j))]

theorem matrix_linear_iff_lem_1282 (p : Fin C.n → Prop) : (C.poly_tot_deg_mem_of_mvpoly_lem Unit p).pow ι = C.poly_tot_deg_mem_of_mvpoly_lem ι p := by
  refine C.inj_eq_lem_16 (CoreArithmeticNs170.Sub.ext fun x => (CoreArithmeticNs3872.matrix_linear_iff_lem_552 _ x).trans ?_)
  change (∀ i, _ ∈ (C.InjSurjStruct (C.poly_tot_deg_mem_of_mvpoly_lem Unit p)).1) ↔ _
  simp only [matrix_linear_eq_lem_12086, core_arithmetic_iff_lem_638, submodule_iff_lem_6, forall_const]
  exact forall_comm

theorem core_arithmetic_eq_lem_24246 (p q : Fin C.n → Prop) : C.poly_tot_deg_mem_of_mvpoly_lem ι p ⊔ C.poly_tot_deg_mem_of_mvpoly_lem ι q = C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => p j ∨ q j := by
  refine C.inj_eq_lem_16 ?_
  rw [matrix_eq_lem_2522, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, convex_measure_eq_lem_3394]
  refine congrArg core_arithmetic_eq_lem_17920 (funext fun j => ?_)
  rw [← submodule_eq_lem_430]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [witt_subspace_eq_lem_1396, hp, hq, C.submodule_le_of_witt_mvpoly_lem j]

theorem matrix_linear_lt_lem_218 (p q : Fin C.n → Prop) : C.poly_tot_deg_mem_of_mvpoly_lem ι p ⊓ C.poly_tot_deg_mem_of_mvpoly_lem ι q = C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => p j ∧ q j := by
  refine C.inj_eq_lem_16 ?_
  rw [core_arithmetic_eq_lem_19672, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, convex_measure_eq_lem_2382]
  refine congrArg core_arithmetic_eq_lem_17920 (funext fun j => ?_)
  rw [← submodule_eq_lem_288]
  by_cases hp : p j <;> by_cases hq : q j <;> simp [witt_subspace_eq_lem_1396, hp, hq, C.submodule_le_of_witt_mvpoly_lem j]

theorem matrix_linear_eq_lem_7244 {p : Fin C.n → Prop} (h : ∀ j, p j) : C.poly_tot_deg_mem_of_mvpoly_lem ι p = ⊤ :=
  C.inj_eq_lem_16 (by simp only [matrix_linear_eq_lem_12086, core_arithmetic_eq_lem_11518, C.matrix_linear_eq_lem_13474 (h _)])
theorem matrix_linear_mem_lem_2680 {p : Fin C.n → Prop} (h : ∀ j, ¬p j) : C.poly_tot_deg_mem_of_mvpoly_lem ι p = ⊥ :=
  C.inj_eq_lem_16 (by simp only [matrix_linear_eq_lem_12086, matrix_eq_lem_1676, C.matrix_linear_eq_lem_11008 (h _)])

theorem matrix_linear_mem_lem_74 (s : Finset (Fin C.n)) (p : Fin C.n → Prop) :
    ⨆ j ∈ s, ⨆ _ : p j, C.poly_tot_deg_mem_of_mvpoly_lem ι (· = j) = C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => j ∈ s ∧ p j := by
  induction s using Finset.induction_on with
  | empty => simp [C.matrix_linear_mem_lem_2680]
  | insert k s _ ih =>
    rw [Finset.iSup_insert, ih]
    by_cases h : p k
    · rw [iSup_pos h, core_arithmetic_eq_lem_24246]
      congr 1; ext j; simp only [Finset.mem_insert]; grind
    · rw [iSup_neg h, bot_sup_eq]
      congr 1; ext j; simp only [Finset.mem_insert]; grind

theorem matrix_linear_eq_lem_1454 (S : M.Sub ι) {p q : Fin C.n → Prop} (h : ∀ j, p j ∨ q j) :
    C.convexMeasureDef_832 ι S = C.convexMeasureDef_832 ι S ⊓ C.poly_tot_deg_mem_of_mvpoly_lem ι p ⊔ C.convexMeasureDef_832 ι S ⊓ C.poly_tot_deg_mem_of_mvpoly_lem ι q := by
  refine le_antisymm (C.inj_iff_lem_4.1 ?_) (sup_le inf_le_left inf_le_left)
  rw [matrix_eq_lem_2522, core_arithmetic_eq_lem_19672, core_arithmetic_eq_lem_19672, matrix_linear_eq_lem_9484, matrix_linear_eq_lem_12086, matrix_linear_eq_lem_12086, convex_measure_eq_lem_2382, convex_measure_eq_lem_2382, convex_measure_eq_lem_3394]
  refine core_arithmetic_le_lem_6272 fun j => ?_
  have l : S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤ (C.c j.castSucc).pow ι :=
    sup_le inf_le_right (C.matrix_linear_le_lem_2254 j)
  rcases h j with e | e
  · exact le_sup_of_le_left (le_inf le_rfl (by rwa [C.matrix_linear_eq_lem_13474 e]))
  · exact le_sup_of_le_right (le_inf le_rfl (by rwa [C.matrix_linear_eq_lem_13474 e]))

def matrixLinearDef_390 (v : Fin C.n → ℝ) : C.matrixLinearDef_1292.F := FilteredRingGrading.core_arithmetic_eq_lem_224 Finset.univ (fun j => C.poly_tot_deg_mem_of_mvpoly_lem Unit (· = j)) v (by
  simpa [C.matrix_linear_eq_lem_7244] using C.matrix_linear_mem_lem_74 (ι := Unit) Finset.univ fun _ => True)

theorem matrix_linear_le_lem_2356 (v : Fin C.n → ℝ) (a : ℝ) : (C.matrixLinearDef_390 v).step a = C.poly_tot_deg_mem_of_mvpoly_lem Unit fun j => a ≤ v j := by
  rw [matrixLinearDef_390, FilteredRingGrading.convex_measure_le_lem_3512, matrix_linear_mem_lem_74]; simp

theorem matrix_linear_le_lem_352 (v : Fin C.n → ℝ) (a : ℝ) : (convexMeasureDef_772 ι (C.matrixLinearDef_390 v)).step a = C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => a ≤ v j := by
  rw [convex_measure_eq_lem_3978, matrix_linear_le_lem_2356, matrix_linear_iff_lem_1282]

theorem matrix_linear_le_lem_1534 {v : Fin C.n → ℝ} {a : ℝ} (ha : a ∉ Set.range v) :
    IsCompl (C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => a ≤ v j) (C.poly_tot_deg_mem_of_mvpoly_lem ι fun j => -a ≤ -v j) := by
  constructor
  · rw [disjoint_iff, matrix_linear_lt_lem_218]
    exact C.matrix_linear_mem_lem_2680 fun j h => ha ⟨j, le_antisymm (neg_le_neg_iff.1 h.2) h.1⟩
  · rw [codisjoint_iff, core_arithmetic_eq_lem_24246]
    exact C.matrix_linear_eq_lem_7244 fun j => (le_total a (v j)).imp_right neg_le_neg

theorem matrix_linear_eq_lem_3322 (v : Fin C.n → ℝ) : FilteredRingGrading.ConvexMeasureShiftNs (C.matrixLinearDef_390 v) (C.matrixLinearDef_390 fun j => -v j) :=
  FilteredRingGrading.convex_measure_prop_lem_1336 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [matrix_linear_le_lem_2356, matrix_linear_le_lem_2356]; exact C.matrix_linear_le_lem_1534 ha

theorem matrix_linear_eq_lem_11202 (v : Fin C.n → ℝ) : FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_772 ι (C.matrixLinearDef_390 v)) (convexMeasureDef_772 ι (C.matrixLinearDef_390 fun j => -v j)) :=
  FilteredRingGrading.convex_measure_prop_lem_1336 ((Set.finite_range v).countable.dense_compl ℝ) fun a ha => by
    rw [matrix_linear_le_lem_352, matrix_linear_le_lem_352]; exact C.matrix_linear_le_lem_1534 ha

theorem matrix_linear_eq_lem_6536 (v : Fin C.n → ℝ) (S : M.Sub ι) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (convexMeasureDef_772 ι (C.matrixLinearDef_390 v)) (convexMeasureDef_772 ι (C.matrixLinearDef_390 fun j => -v j)) (C.convexMeasureDef_832 ι S) :=
  ((C.matrix_linear_eq_lem_11202 v).convex_measure_iff_lem_22 _).2 fun a _ => by
    rw [matrix_linear_le_lem_352, matrix_linear_le_lem_352]
    exact C.matrix_linear_eq_lem_1454 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem matrix_linear_eq_lem_2792 (v : Fin C.n → ℝ) (S : M.Sub Unit) :
    FilteredRingGrading.ConvexMeasureShiftNs2 (C.matrixLinearDef_390 v) (C.matrixLinearDef_390 fun j => -v j) (C.convexMeasureDef_832 Unit S) :=
  ((C.matrix_linear_eq_lem_3322 v).convex_measure_iff_lem_22 _).2 fun a _ => by
    rw [matrix_linear_le_lem_2356, matrix_linear_le_lem_2356]
    exact C.matrix_linear_eq_lem_1454 S fun j => (le_total a (v j)).imp_right neg_le_neg

theorem matrix_linear_eq_lem_13276 {V : M.F} {v : Fin C.n → ℝ} (h₁ : ∀ j, C.c j.castSucc ≤ V.step (v j))
    (h₂ : ∀ j a, v j < a → V.step a ≤ C.c j.succ) : C.convex_measure_eq_lem_2172 V = C.matrixLinearDef_390 v := by
  refine FilteredRingGrading.ext (funext fun a => C.inj_eq_lem_16 ?_)
  rw [matrix_linear_le_lem_2356, matrix_linear_eq_lem_12086]
  refine (C.matrix_linear_eq_lem_9484 _).trans (congrArg core_arithmetic_eq_lem_17920 (funext fun j => ?_))
  simp only [matrix_linear_eq_lem_7532]
  rcases le_or_gt a (v j) with e | e
  · rw [C.matrix_linear_eq_lem_13474 e, inf_eq_right.2 ((h₁ j).trans (V.anti e)), sup_eq_left.2 (C.submodule_le_of_witt_mvpoly_lem j)]
  · rw [C.matrix_linear_eq_lem_11008 e.not_ge, sup_eq_right.2 (inf_le_left.trans (h₂ j a e))]

theorem matrix_linear_eq_lem_13592 {G : Type} [Group G] {a : ConvexMeasureNs1594 G M} {b : ConvexMeasureNs1594 G C.matrixLinearDef_1292}
    (ha : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j)
    (hb : ∀ g ι [Fintype ι] S, CoreArithmeticNs3872.lift ((b.hom g).app ι S) = (a.hom g).app _ (CoreArithmeticNs3872.lift S)) (g : G)
    (v : Fin C.n → ℝ) : b.convexMeasureDef_370 g (C.matrixLinearDef_390 v) = C.matrixLinearDef_390 v := by
  refine FilteredRingGrading.ext (funext fun t => C.inj_eq_lem_16 ?_)
  refine (hb g Unit _).trans ?_
  change (a.hom g).app _ (C.InjSurjStruct _) = C.InjSurjStruct _
  rw [matrix_linear_le_lem_2356, matrix_linear_eq_lem_12086, CoreArithmeticNs170.Hom.convex_measure_eq_lem_1352]
  refine congrArg core_arithmetic_eq_lem_17920 (funext fun j => ?_)
  rw [CoreArithmeticNs170.Hom.matrix_linear_eq_lem_890, witt_subspace_eq_lem_1396, apply_ite ((a.hom g).app Unit), ha, ha]
end ConvexMeasureNs826.ConvexMeasureClassesNs

end PlacedTensorLiouville
