module

public import Proofs.ConvexMeasure.MatrixLinearNs370PrimeNeZeroPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) {S T : M.Sub Unit}

def IsMatrixLinearLePred72 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem matrix_linear_le_lem_1112 (u : M.toCoreArithmeticNs170.matrixLinearDef_1282) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).matrixLinearDef_58 u ≤ T) : CoreArithmeticNs170.Sub.matrixLinearDef_58 u (s.sup A) ≤ T :=
  (CoreArithmeticNs170.Sub.submodule_eq_lem_330 u).l_le (Finset.sup_le fun m hm => (CoreArithmeticNs170.Sub.submodule_eq_lem_330 u).le_u (h m hm))

private theorem polynomial_rings_exists_lem {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : f * f = f) {x : Unit → M.W}
    (hx : x ∈ (CoreArithmeticNs170.Sub.matrixLinearDef_58 f (⊤ : M.Sub Unit)).1) : (fun i => f.1 (x i)) = x := by
  obtain ⟨y, -, rfl⟩ := hx
  exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val hf) (y i)

private theorem polynomial_rings_prop_of_abs_lem_38 : ∃ π : ℤ → M.toCoreArithmeticNs170.matrixLinearDef_1282,
    (∀ m (S : M.Sub Unit), S ⊓ abs_exists_lem_108 e m ≤ S.matrixLinearDef_58 (π m)) ∧
    (∀ m (S : M.Sub Unit), S.matrixLinearDef_58 (π m) ≤ abs_exists_lem_108 e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ abs_exists_lem_108 e m → S.matrixLinearDef_58 (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ abs_exists_lem_108 e m' → S.matrixLinearDef_58 (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (IsMatrixLinearLePred72 e).sup fun m => S.matrixLinearDef_58 (π m)) ∧
    ∀ S : M.Sub Unit, FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S ↔ ∀ m, S.matrixLinearDef_58 (π m) ≤ S := by
  obtain ⟨π, idem, matrix_linear_eq_zero_lem_1342, sum, IsAbsExistsPred156, -, -, polynomial_rings_prop_lem_2038⟩ := e.convex_measure_eq_lem_58
  have h_step_hyp_32644 : ∀ m, CoreArithmeticNs170.Sub.matrixLinearDef_58 (π m) ⊤ = abs_exists_lem_108 e m := IsAbsExistsPred156
  have mem : ∀ m x, x ∈ (abs_exists_lem_108 e m).1 → x ∈ (CoreArithmeticNs170.Sub.matrixLinearDef_58 (π m) (⊤ : M.Sub Unit)).1 :=
    fun m x hx => by rwa [h_step_hyp_32644]
  refine ⟨π, fun m S x hx => ⟨x, hx.1, polynomial_rings_exists_lem (idem m) (mem m x hx.2)⟩,
    fun m S => (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ le_top).trans (h_step_hyp_32644 m).le, fun m S hS => ?_,
    fun m m' S hmm hS => ?_, fun S => ?_, polynomial_rings_prop_lem_2038⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (fun i => (π m).1 (x i)) ∈ S.1
    rwa [polynomial_rings_exists_lem (idem m) (mem m x (hS hx))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := mem m' x (hS hx)
    refine CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (funext fun i => ?_)
    exact LinearMap.congr_fun (congrArg Subtype.val (matrix_linear_eq_zero_lem_1342 m m' hmm)) (y i)
  · have key (s : Finset ℤ) : S.matrixLinearDef_58 (∑ m ∈ s, π m) ≤ s.sup fun m => S.matrixLinearDef_58 (π m) := by
      induction s using Finset.induction_on with
      | empty => simp [CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 _ _ S).trans (sup_le_sup_left ih _)
    simpa only [show ∑ m ∈ IsMatrixLinearLePred72 e, π m = 1 from sum, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11784] using key (IsMatrixLinearLePred72 e)

variable {e}
theorem matrix_linear_eq_lem_712 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) :
    S = (IsMatrixLinearLePred72 e).sup fun m => S ⊓ abs_exists_lem_108 e m := by
  obtain ⟨π, -, IsAbsExistsPred156, -, -, cover, polynomial_rings_prop_lem_2038⟩ := polynomial_rings_prop_of_abs_lem_38 e
  exact le_antisymm ((cover S).trans (Finset.sup_mono_fun fun m _ => le_inf ((polynomial_rings_prop_lem_2038 S).1 hS m)
    (IsAbsExistsPred156 m S))) (Finset.sup_le fun m _ => inf_le_left)

section CoreArithmeticNs2976
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ abs_exists_lem_108 e m)
include hA
theorem matrix_linear_mem_lem_356 (m : ℤ) : s.sup A ⊓ abs_exists_lem_108 e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, sub, -, self, matrix_linear_eq_zero_lem_1342, -, -⟩ := polynomial_rings_prop_of_abs_lem_38 e
  refine le_antisymm ((sub m _).trans (matrix_linear_le_lem_1112 _ s fun k hk => ?_)) ?_
  · by_cases artin_galois_eq_lem_8704 : k = m
    · subst artin_galois_eq_lem_8704; simpa only [hk, ↓reduceIte] using self k _ (hA k)
    · exact (matrix_linear_eq_zero_lem_1342 m k _ (Ne.symm artin_galois_eq_lem_8704) (hA k)).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem matrix_linear_eq_lem_8012 (m : ℤ) : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' (A m) := by
  obtain ⟨π, -, -, self, matrix_linear_eq_zero_lem_1342, -, polynomial_rings_prop_lem_2038⟩ := polynomial_rings_prop_of_abs_lem_38 e
  refine (polynomial_rings_prop_lem_2038 _).2 fun k => ?_
  by_cases artin_galois_eq_lem_8704 : k = m
  · exact artin_galois_eq_lem_8704 ▸ self k _ (hA k)
  · exact (matrix_linear_eq_zero_lem_1342 k m _ artin_galois_eq_lem_8704 (hA m)).trans bot_le

theorem sum_mem_lem_1382 : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' (s.sup A) :=
  e.matrix_linear_eq_lem_3368.convex_measure_prop_lem_810 s fun m _ => matrix_linear_eq_lem_8012 hA m

theorem abs_sum_mem_lem_46 : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => simp [CoreArithmeticExtendNs4.val_bot]
  | insert a s ha ih =>
    have meet : A a ⊓ s.sup A = ⊥ := le_bot_iff.1 <| (le_inf inf_le_right
      (inf_le_left.trans (hA a))).trans_eq (by simpa [ha] using matrix_linear_mem_lem_356 s hA a)
    have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (A a) (s.sup A)
    rw [meet, CoreArithmeticExtendNs4.val_bot] at this
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    linarith

end CoreArithmeticNs2976

theorem matrix_linear_eq_lem_2464 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) : (IsMatrixLinearLePred72 e).sup (abs_exists_lem_108 e) = ⊤ := by
  simpa using (matrix_linear_eq_lem_712 e.matrix_linear_eq_lem_3368.convex_measure_mem_lem_476).symm

theorem matrix_linear_eq_lem_9120 {m : ℤ} (hm : m ∉ IsMatrixLinearLePred72 e) : abs_exists_lem_108 e m = ⊥ := by
  simpa [matrix_linear_eq_lem_2464, hm] using matrix_linear_mem_lem_356 (IsMatrixLinearLePred72 e) (fun k => le_refl (abs_exists_lem_108 e k)) m

theorem sum_mem_lem_1604 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) :
    val S = ∑ m ∈ IsMatrixLinearLePred72 e, val (S ⊓ abs_exists_lem_108 e m) :=
  (congrArg val (matrix_linear_eq_lem_712 hS)).trans (abs_sum_mem_lem_46 _ fun m => inf_le_right)

theorem matrix_linear_eq_lem_5002 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) (hT : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' T)
    (h : ∀ m ∈ IsMatrixLinearLePred72 e, S ⊓ abs_exists_lem_108 e m = T ⊓ abs_exists_lem_108 e m) : S = T :=
  (matrix_linear_eq_lem_712 hS).trans ((Finset.sup_congr rfl h).trans (matrix_linear_eq_lem_712 hT).symm)

def IsCombinatoricsGraphLtPred14 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (m : ℤ) : M.Sub Unit := ((IsMatrixLinearLePred72 e).erase m).sup (abs_exists_lem_108 e)

theorem matrix_linear_eq_lem_10406 (e : ConvexMeasureNs2026.ConvexMeasureNs20 M) (m : ℤ) : abs_exists_lem_108 e m ⊓ IsCombinatoricsGraphLtPred14 e m = ⊥ := by
  simpa [IsCombinatoricsGraphLtPred14, inf_comm] using matrix_linear_mem_lem_356 ((IsMatrixLinearLePred72 e).erase m) (fun k => le_refl (abs_exists_lem_108 e k)) m

theorem abs_eq_lem_824 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) (m : ℤ) :
    S = (S ⊓ abs_exists_lem_108 e m) ⊔ (S ⊓ IsCombinatoricsGraphLtPred14 e m) := by
  refine le_antisymm ((matrix_linear_eq_lem_712 hS).le.trans (Finset.sup_le fun k hk => ?_))
    (sup_le inf_le_left inf_le_left)
  by_cases artin_galois_eq_lem_8704 : k = m
  · exact artin_galois_eq_lem_8704 ▸ le_sup_left
  · exact (inf_le_inf_left S (Finset.le_sup (f := abs_exists_lem_108 e) (Finset.mem_erase.2 ⟨artin_galois_eq_lem_8704, hk⟩))).trans
      le_sup_right

theorem matrix_linear_prop_lem_1376 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' e.z)
    (hz' : FilteredRingGrading.WittSubspacePointsNs4 n n' e.z') (m : ℤ) : FilteredRingGrading.ConvexMeasureShiftNs2 n n' (abs_exists_lem_108 e m) :=
  (h.convex_measure_prop_lem_1740 (hz _) (hz' _)).2

theorem matrix_linear_prop_lem_418 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hz : FilteredRingGrading.WittSubspacePointsNs4 n n' e.z)
    (hz' : FilteredRingGrading.WittSubspacePointsNs4 n n' e.z') (m : ℤ) : FilteredRingGrading.ConvexMeasureShiftNs2 n n' (IsCombinatoricsGraphLtPred14 e m) :=
  h.convex_measure_prop_lem_810 _ fun k _ => matrix_linear_prop_lem_1376 h hz hz' k

theorem sum_mem_lem_316 (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S) {x : M.F} (hx : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' x) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) x = ∑ m ∈ IsMatrixLinearLePred72 e, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (S ⊓ abs_exists_lem_108 e m)) x := by
  simp only [FilteredRingGrading.integral_le_lem_134]
  rw [← integral_finsetSum _ fun m _ => FilteredRingGrading.integrable_le_lem_4 _ _]
  congr 1 with a
  rw [Finset.sum_sub_distrib, sum_mem_lem_1604 (e.matrix_linear_eq_lem_3368.convex_measure_prop_lem_1740 hS (hx a)).2]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by rw [inf_right_comm]
  · split_ifs
    exacts [sum_mem_lem_1604 hS, Finset.sum_const_zero.symm]

theorem matrix_linear_eq_lem_13126 {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) :
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) x = tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator S) y := by
  simp only [FilteredRingGrading.integral_le_lem_134, inf_comm S, h]

end PlacedTensorLiouville.MatrixLinearNs370
