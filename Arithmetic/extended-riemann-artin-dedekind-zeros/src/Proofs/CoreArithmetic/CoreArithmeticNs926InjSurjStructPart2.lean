module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart5
public import Proofs.CoreArithmetic.CoreArithmeticNs926PiConvexMeasureNePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs926
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

section h_step_hyp_4948
variable {b a : M.Sub Unit} {h : b ≤ a}

def InjSurjStruct (T : (M.sumDef_48 b a h).Sub ι) : M.Sub ι := (up ι).symm (CoreArithmeticNs3872.lift T)

theorem core_arithmetic_iff_lem_158 (T : (M.sumDef_48 b a h).Sub ι) : up ι (InjSurjStruct T) = CoreArithmeticNs3872.lift T :=
  (up ι).apply_symm_apply _

theorem inj_iff_lem_4 {S T : (M.sumDef_48 b a h).Sub ι} : InjSurjStruct S ≤ InjSurjStruct T ↔ S ≤ T :=
  (up ι).symm.le_iff_le.trans CoreArithmeticNs3872.inj_iff_lem

theorem inj_eq_lem_16 : Function.Injective (InjSurjStruct : (M.sumDef_48 b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (inj_iff_lem_4.1 e.le) (inj_iff_lem_4.1 e.ge)

theorem core_arithmetic_eq_lem_16930 (S : M.Sub ι) : InjSurjStruct (convexMeasureDef_906 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show (up ι).symm (matrixLinearDef_156 (matrixLinearDef_1050 h (up ι S))) = _
  rw [core_arithmetic_eq_lem_3990, OrderIso.symm_apply_apply]

theorem core_arithmetic_eq_lem_19672 (S T : (M.sumDef_48 b a h).Sub ι) : InjSurjStruct (S ⊓ T) = InjSurjStruct S ⊓ InjSurjStruct T := by
  show (up ι).symm (CoreArithmeticNs3872.lift (S ⊓ T)) = _
  exact (congrArg _ (CoreArithmeticNs3872.submodule_eq_lem_6 S T)).trans (OrderIso.map_inf _ _ _)

theorem matrix_eq_lem_2522 (S T : (M.sumDef_48 b a h).Sub ι) : InjSurjStruct (S ⊔ T) = InjSurjStruct S ⊔ InjSurjStruct T := by
  show (up ι).symm (CoreArithmeticNs3872.lift (S ⊔ T)) = _
  exact (congrArg _ (CoreArithmeticNs3872.convex_measure_eq_lem_76 S T)).trans (OrderIso.map_sup _ _ _)

theorem core_arithmetic_eq_of_matrix_lem_280 (t : Matrix κ ι R) (S : (M.sumDef_48 b a h).Sub ι) :
    InjSurjStruct (S.map t : (M.sumDef_48 b a h).Sub κ) = (InjSurjStruct S).map t ⊔ b.pow κ := by
  rw [InjSurjStruct, OrderIso.symm_apply_eq, OrderIso.map_sup, matrix_eq_lem_1210, core_arithmetic_iff_lem_158, core_arithmetic_le_lem_4890]
  exact CoreArithmeticNs3872.matrix_eq_lem_4 t S

theorem core_arithmetic_iff_lem_680 {T : (M.sumDef_48 b a h).Sub ι} {x} :
    x ∈ (InjSurjStruct T).1 ↔ (fun p => x p.1) ∈ (CoreArithmeticNs3872.lift T).1 :=
  core_arithmetic_iff_lem_690

theorem core_arithmetic_le_lem_3848 (T : (M.sumDef_48 b a h).Sub ι) : b.pow ι ≤ InjSurjStruct T := by
  rw [InjSurjStruct, OrderIso.le_symm_apply, core_arithmetic_le_lem_4890]; exact matrix_linear_le_lem_72 T

theorem core_arithmetic_le_lem_3298 (T : (M.sumDef_48 b a h).Sub ι) : InjSurjStruct T ≤ a.pow ι := by
  rw [InjSurjStruct, OrderIso.symm_apply_le, core_arithmetic_le_lem_4890]; exact matrix_linear_le_lem_418 T

theorem core_arithmetic_eq_lem_2786 {S : M.Sub ι} (h₁ : b.pow ι ≤ S) (h₂ : S ≤ a.pow ι) :
    InjSurjStruct (convexMeasureDef_906 h ι S) = S := by
  rw [core_arithmetic_eq_lem_16930, inf_eq_left.2 h₂, sup_eq_left.2 h₁]

theorem core_arithmetic_eq_lem_15070 (T : (M.sumDef_48 b a h).Sub ι) : convexMeasureDef_906 h ι (InjSurjStruct T) = T :=
  inj_eq_lem_16 (core_arithmetic_eq_lem_2786 (core_arithmetic_le_lem_3848 T) (core_arithmetic_le_lem_3298 T))

theorem core_arithmetic_iff_lem_152 (c : Set.Icc b a) : InjSurjStruct (convexMeasureDef_906 h Unit c.1) = c.1 :=
  core_arithmetic_eq_lem_2786 ((matrix_mem_lem_262 b).le.trans c.2.1) (c.2.2.trans (matrix_mem_lem_262 a).ge)

theorem core_arithmetic_iff_lem_80 {c d : Set.Icc b a} : convexMeasureDef_906 h Unit c.1 ≤ convexMeasureDef_906 h Unit d.1 ↔ c ≤ d := by
  rw [← inj_iff_lem_4, core_arithmetic_iff_lem_152, core_arithmetic_iff_lem_152]; rfl

def coreArithmeticDef_1874 (h : b ≤ a) : Set.Icc b a ≃o (M.sumDef_48 b a h).Sub Unit where
  toFun c := convexMeasureDef_906 h Unit c.1
  invFun T := ⟨InjSurjStruct T, (matrix_mem_lem_262 b).ge.trans (core_arithmetic_le_lem_3848 T),
    (core_arithmetic_le_lem_3298 T).trans (matrix_mem_lem_262 a).le⟩
  left_inv c := Subtype.ext (core_arithmetic_iff_lem_152 c)
  right_inv := core_arithmetic_eq_lem_15070
  map_rel_iff' := core_arithmetic_iff_lem_80

theorem core_arithmetic_le_lem_3546 [Fact (b ≤ a)] (c : Set.Icc b a) : val (coreArithmeticDef_1874 h c) = val c := by
  show val (convexMeasureDef_906 h Unit c.1) = _
  rw [convex_measure_eq_lem_1920, convex_measure_eq_lem_1638, matrix_mem_lem_262, matrix_mem_lem_262, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1,
    CoreArithmeticExtendNs4.convex_measure_eq_lem_496, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]

theorem core_arithmetic_le_lem_6056 [Fact (b ≤ a)] (S : M.Sub Unit) :
    coreArithmeticDef_1874 h (FilteredRingGrading.zmodMatrixDef b a S) = convexMeasureDef_906 h Unit S := by
  apply inj_eq_lem_16
  show InjSurjStruct (convexMeasureDef_906 h Unit (S ⊓ a ⊔ b)) = _
  rw [core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930, matrix_mem_lem_262, matrix_mem_lem_262, 
    inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]

theorem core_arithmetic_eq_lem_24488 [Fact (b ≤ a)] (x : M.F) : convexMeasureDef_446 h x =
    FilteredRingGrading.convex_measure_prop_lem_10 ⟨coreArithmeticDef_1874 h, (coreArithmeticDef_1874 h).monotone⟩ core_arithmetic_le_lem_3546 (coreArithmeticDef_1874 h).map_top (FilteredRingGrading.tensor_liouville_le_lem_2 b a x) :=
  FilteredRingGrading.convex_measure_le_lem_124 dense_univ fun c _ => by
    simp only [convexMeasureDef_446, FilteredRingGrading.tensor_liouville_le_lem_2, FilteredRingGrading.convex_measure_eq_lem_466, FilteredRingGrading.convex_measure_eq_lem_2960]
    exact (core_arithmetic_le_lem_6056 _).symm
end h_step_hyp_4948

end PlacedTensorLiouville.CoreArithmeticNs926
