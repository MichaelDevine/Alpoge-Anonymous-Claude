module

public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeNeZero
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasure1792
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) {S T : M.Sub Unit}

def IsMatrixLinearLePred72 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem matrix_linear_le_lem_1112 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).matrixLinearDef_58 u ≤ T) : CoreArithmeticNs170.Sub.matrixLinearDef_58 u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => S.matrixLinearDef_58 u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)

private theorem polynomial_rings_prop_of_abs_lem_38 : ∃ π : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282,
    (∀ m (S : M.Sub Unit), S ⊓ abs_exists_lem_108 e m ≤ S.matrixLinearDef_58 (π m)) ∧
    (∀ m (S : M.Sub Unit), S.matrixLinearDef_58 (π m) ≤ abs_exists_lem_108 e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ abs_exists_lem_108 e m → S.matrixLinearDef_58 (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ abs_exists_lem_108 e m' → S.matrixLinearDef_58 (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (IsMatrixLinearLePred72 e).sup fun m => S.matrixLinearDef_58 (π m)) ∧
    ∀ S : M.Sub Unit, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S ↔ ∀ m, S.matrixLinearDef_58 (π m) ≤ S := by
  obtain ⟨π, idem, matrix_linear_eq_zero_lem_1342, sum, im, -, -, polynomial_rings_prop_lem_2038⟩ := e.convex_measure_eq_lem_58
  have fix : ∀ m, ∀ x ∈ (abs_exists_lem_108 e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [abs_exists_lem_108, ← im] at hx
    obtain ⟨y, -, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, polynomial_rings_prop_lem_2038⟩
  · rw [abs_exists_lem_108, ← im]
    exact CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ le_top
  · obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (matrix_linear_eq_zero_lem_1342 m m' ne)) (x i)
  · have : x = ∑ m ∈ IsMatrixLinearLePred72 e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [IsMatrixLinearLePred72] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.matrixLinearDef_58 (π m)) hm :) ⟨x, hx, rfl⟩

variable {e}
theorem matrix_linear_eq_lem_712 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) : S = (IsMatrixLinearLePred72 e).sup fun m => S ⊓ abs_exists_lem_108 e m := by
  obtain ⟨π, -, im, -, -, sum, polynomial_rings_prop_lem_2038⟩ := polynomial_rings_prop_of_abs_lem_38 e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((polynomial_rings_prop_lem_2038 S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left

section CoreArithmeticNs2976
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ abs_exists_lem_108 e m)
include hA
theorem matrix_linear_mem_lem_356 (m : ℤ) : s.sup A ⊓ abs_exists_lem_108 e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, matrix_linear_eq_zero_lem_1342, -, -⟩ := polynomial_rings_prop_of_abs_lem_38 e
  refine le_antisymm ((le m _).trans (matrix_linear_le_lem_1112 _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (matrix_linear_eq_zero_lem_1342 m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem matrix_linear_eq_lem_8012 (m : ℤ) : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, matrix_linear_eq_zero_lem_1342, -, polynomial_rings_prop_lem_2038⟩ := polynomial_rings_prop_of_abs_lem_38 e
  refine (polynomial_rings_prop_lem_2038 _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (matrix_linear_eq_zero_lem_1342 m' m _ ne (hA m)).trans bot_le]

theorem sum_mem_lem_1382 : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' (s.sup A) :=
  e.matrix_linear_eq_lem_3368.convex_measure_prop_lem_810 s fun m _ => matrix_linear_eq_lem_8012 hA m

theorem abs_sum_mem_lem_46 : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact CoreArithmeticExtendNs4.val_bot
  | insert m s hm ih =>
    have h := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (A m) (s.sup A)
    have norm_exists_of_closed_lem : A m ⊓ s.sup A = ⊥ := by
      have := matrix_linear_mem_lem_356 s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [norm_exists_of_closed_lem, CoreArithmeticExtendNs4.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end CoreArithmeticNs2976

theorem matrix_linear_eq_lem_2464 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) : (IsMatrixLinearLePred72 e).sup (abs_exists_lem_108 e) = ⊤ := by
  simpa using (matrix_linear_eq_lem_712 e.matrix_linear_eq_lem_3368.convex_measure_mem_lem_476).symm

theorem matrix_linear_eq_lem_9120 {m : ℤ} (hm : m ∉ IsMatrixLinearLePred72 e) : abs_exists_lem_108 e m = ⊥ := by
  have := matrix_linear_mem_lem_356 (IsMatrixLinearLePred72 e) (fun _ => le_rfl : ∀ m, abs_exists_lem_108 e m ≤ abs_exists_lem_108 e m) m
  rwa [matrix_linear_eq_lem_2464, top_inf_eq, ite_eq_right hm] at this

theorem sum_mem_lem_1604 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) : val S = ∑ m ∈ IsMatrixLinearLePred72 e, val (S ⊓ abs_exists_lem_108 e m) := by
  rw [← abs_sum_mem_lem_46 _ fun m => inf_le_right, ← matrix_linear_eq_lem_712 hS]

theorem matrix_linear_eq_lem_5002 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) (hT : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' T)
    (h : ∀ m ∈ IsMatrixLinearLePred72 e, S ⊓ abs_exists_lem_108 e m = T ⊓ abs_exists_lem_108 e m) : S = T := by
  rw [matrix_linear_eq_lem_712 hS, matrix_linear_eq_lem_712 hT]
  exact Finset.sup_congr rfl h

def IsCombinatoricsGraphLtPred14 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (m : ℤ) : M.Sub Unit := ((IsMatrixLinearLePred72 e).erase m).sup (abs_exists_lem_108 e)

theorem matrix_linear_eq_lem_10406 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (m : ℤ) : abs_exists_lem_108 e m ⊓ IsCombinatoricsGraphLtPred14 e m = ⊥ := by
  rw [inf_comm, IsCombinatoricsGraphLtPred14, matrix_linear_mem_lem_356 _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]

theorem abs_eq_lem_824 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) (m : ℤ) : S = (S ⊓ abs_exists_lem_108 e m) ⊔ (S ⊓ IsCombinatoricsGraphLtPred14 e m) := by
  refine le_antisymm ((matrix_linear_eq_lem_712 hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))

theorem matrix_linear_prop_lem_1376 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' e.z) (hz' : FilteredRingGrading.WittSubspacePointsNs4 n n' e.z') (m : ℤ) :
    FilteredRingGrading.ConvexMeasureShiftNs2 n n' (abs_exists_lem_108 e m) := (h.convex_measure_prop_lem_1740 (hz _) (hz' _)).2

theorem matrix_linear_prop_lem_418 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' e.z) (hz' : FilteredRingGrading.WittSubspacePointsNs4 n n' e.z') (m : ℤ) :
    FilteredRingGrading.ConvexMeasureShiftNs2 n n' (IsCombinatoricsGraphLtPred14 e m) := h.convex_measure_prop_lem_810 _ fun m' _ => matrix_linear_prop_lem_1376 h hz hz' m'

theorem sum_mem_lem_316 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) {x : M.F} (hx : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' x) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) x = ∑ m ∈ IsMatrixLinearLePred72 e, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S ⊓ abs_exists_lem_108 e m)) x := by
  simp only [FilteredRingGrading.integral_le_lem_134]
  rw [← integral_finsetSum _ fun m _ => FilteredRingGrading.integrable_le_lem_4 _ x]
  congr 1
  ext a
  rw [sum_mem_lem_1604 (e.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1740 hS (hx a)).2, sum_mem_lem_1604 hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp

theorem matrix_linear_eq_lem_13126 {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) x = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) y := by
  simp only [FilteredRingGrading.integral_le_lem_134, inf_comm S, h]

end PlacedTensorLiouville.MatrixLinearNs370
