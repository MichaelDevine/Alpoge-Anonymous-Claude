module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart5
public import Proofs.CoreArithmetic.CoreArithmeticNs926MatrixMatrixLePart2

@[expose] public section

open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs926
variable {M : CoreArithmeticNs3872.{0} ℚ} {A B : M.toCoreArithmeticNs170.Sub Unit} {h : B ≤ A} {hfin : M.rel A B ≠ ∞}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def InjSurjStruct (T : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) : M.toCoreArithmeticNs170.Sub ι := (up ι).symm (CoreArithmeticNs3872.lift T)

def core_arithmetic_eq_lem_110 (h : B ≤ A) (hfin : M.rel A B ≠ ∞) (ι : Type) [Fintype ι] :
    M.toCoreArithmeticNs170.Sub ι →o (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι where
  toFun S := CoreArithmeticNs3872.tensor_liouville_le_lem_2 h hfin (up ι S)
  monotone' _ _ l := CoreArithmeticNs3872.convex_measure_le_lem_4028 ((up ι).monotone l)

theorem core_arithmetic_iff_lem_158 (T : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) : up ι (InjSurjStruct T) = CoreArithmeticNs3872.lift T :=
  (up ι).apply_symm_apply _

theorem inj_eq_lem_16 :
    Function.Injective (InjSurjStruct : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι → M.toCoreArithmeticNs170.Sub ι) :=
  (up ι).symm.injective.comp CoreArithmeticNs3872.inj_eq_lem_8

theorem core_arithmetic_eq_lem_19672 (S T : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) : InjSurjStruct (S ⊓ T) = InjSurjStruct S ⊓ InjSurjStruct T := by
  rw [InjSurjStruct, CoreArithmeticNs3872.submodule_eq_lem_6, OrderIso.map_inf]; rfl

theorem matrix_eq_lem_2522 (S T : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) : InjSurjStruct (S ⊔ T) = InjSurjStruct S ⊔ InjSurjStruct T := by
  rw [InjSurjStruct, CoreArithmeticNs3872.convex_measure_eq_lem_76, OrderIso.map_sup]; rfl

theorem core_arithmetic_eq_lem_11518 : InjSurjStruct (⊤ : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [CoreArithmeticNs3872.matrix_linear_eq_lem_76, core_arithmetic_le_lem_4890])

theorem matrix_eq_lem_1676 : InjSurjStruct (⊥ : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [CoreArithmeticNs3872.convex_measure_eq_lem_102, core_arithmetic_le_lem_4890])

theorem core_arithmetic_eq_of_matrix_lem_280 (t : Matrix κ ι ℚ) (S : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) :
    InjSurjStruct (S.map t : (M.cont_measurable_norm_eq_lem A B h hfin).Sub κ) = (InjSurjStruct S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 (by rw [CoreArithmeticNs3872.matrix_eq_lem_4, OrderIso.map_sup, matrix_eq_lem_1210, core_arithmetic_iff_lem_158, core_arithmetic_le_lem_4890])

theorem matrix_linear_eq_of_submodule_inj_lem (t : Matrix κ ι ℚ) (S : (M.cont_measurable_norm_eq_lem A B h hfin).Sub κ) :
    InjSurjStruct (S.tensorLiouvilleDef_10 t : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) = (InjSurjStruct S).tensorLiouvilleDef_10 t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 (by rw [CoreArithmeticNs3872.matrix_eq_lem_2056, OrderIso.map_inf, core_arithmetic_eq_of_matrix_lem_592, core_arithmetic_iff_lem_158, core_arithmetic_le_lem_4890])

theorem core_arithmetic_le_lem_3848 (T : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) : B.pow ι ≤ InjSurjStruct T :=
  matrix_eq_lem_1676 (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (CoreArithmeticNs3872.inj_iff_lem.2 bot_le)

theorem core_arithmetic_le_lem_3298 (T : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) : InjSurjStruct T ≤ A.pow ι :=
  core_arithmetic_eq_lem_11518 (ι := ι) (hfin := hfin) ▸ (up ι).symm.monotone (CoreArithmeticNs3872.inj_iff_lem.2 le_top)

theorem core_arithmetic_le_lem_2518 (S T : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) :
    (M.cont_measurable_norm_eq_lem A B h hfin).rel S T = M.rel (InjSurjStruct S) (InjSurjStruct T) := by
  rw [CoreArithmeticNs3872.convex_measure_iff_lem_162, ← core_arithmetic_iff_lem_158 S, ← core_arithmetic_iff_lem_158 T, core_arithmetic_eq_lem_6136]

theorem abs_lt_lem_144 {S : M.toCoreArithmeticNs170.Sub ι} (h₁ : B.pow ι ≤ S) (h₂ : S ≤ A.pow ι) :
    InjSurjStruct (core_arithmetic_eq_lem_110 h hfin ι S) = S := by
  refine (up ι).symm_apply_eq.2 ?_
  change CoreArithmeticNs3872.lift (CoreArithmeticNs3872.tensor_liouville_le_lem_2 h hfin (up ι S)) = _
  rw [CoreArithmeticNs3872.convex_measure_le_lem_1126, ← core_arithmetic_le_lem_4890, ← core_arithmetic_le_lem_4890, inf_eq_left.2 ((up ι).monotone h₂),
    sup_eq_left.2 ((up ι).monotone h₁)]

theorem core_arithmetic_eq_lem_23662 (T : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι) : core_arithmetic_eq_lem_110 h hfin ι (InjSurjStruct T) = T :=
  inj_eq_lem_16 (abs_lt_lem_144 (core_arithmetic_le_lem_3848 T) (core_arithmetic_le_lem_3298 T))

theorem core_arithmetic_eq_lem_2776 {S : M.toCoreArithmeticNs170.Sub ι} {T : (M.cont_measurable_norm_eq_lem A B h hfin).Sub ι} (e : InjSurjStruct T = S) :
    core_arithmetic_eq_lem_110 h hfin ι S = T :=
  e ▸ core_arithmetic_eq_lem_23662 T

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1106
