module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart48

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs600
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826 CoreArithmeticNs3666
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (C : M.ConvexMeasureClassesNs)

def IsMatrixLinearIffPred80 (Y : Fin C.n → M.Sub ι) : C.matrixLinearDef_1292.Sub ι := CoreArithmeticNs3872.tensor_liouville_le_lem_2 C.convex_measure_eq_lem_2038 (core_arithmetic_ne_of_matrix_lem _ _) (core_arithmetic_eq_lem_17920 Y)

theorem convex_measure_eq_lem_4782 {Y : Fin C.n → M.Sub ι} (hb : ∀ j, (C.c j.succ).pow ι ≤ Y j)
    (ha : ∀ j, Y j ≤ (C.c j.castSucc).pow ι) : lift C (IsMatrixLinearIffPred80 C Y) = core_arithmetic_eq_lem_17920 Y :=
  (CoreArithmeticNs3872.convex_measure_le_lem_1126 _).trans (by
    rw [matrix_eq_lem_2696, matrix_eq_lem_2696, inf_eq_left.2 (core_arithmetic_le_lem_6272 ha), sup_eq_left.2 (core_arithmetic_le_lem_6272 hb)])

theorem convex_measure_eq_of_matrix_lem_68 (t : Matrix κ ι R) (X : C.matrixLinearDef_1292.Sub ι) : lift C (X.map t) =
    (lift C X).map (IsMatrixMatrixLePred2 _ t) ⊔ core_arithmetic_eq_lem_17920 fun j : Fin C.n => (C.c j.succ).pow κ :=
  (matrix_eq_lem_4 t X).trans (congrArg _ (matrix_eq_lem_2696 _))

theorem convex_measure_eq_of_matrix_lem_98 (t : Matrix κ ι R) (X : C.matrixLinearDef_1292.Sub κ) : lift C (X.tensorLiouvilleDef_10 t) =
    (lift C X).tensorLiouvilleDef_10 (IsMatrixMatrixLePred2 _ t) ⊓ core_arithmetic_eq_lem_17920 fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  (matrix_eq_lem_2056 t X).trans (congrArg _ (matrix_eq_lem_2696 _))

abbrev poly_coeff_mem_of_mvpoly_lem (j : Fin C.n) : ConvexMeasureNs826.{u} R := M.sumDef_48 _ _ (submodule_le_of_witt_mvpoly_lem C j)

def IsConvexMeasureEqPred204 (S : ∀ j, (poly_coeff_mem_of_mvpoly_lem C j).Sub ι) : C.matrixLinearDef_1292.Sub ι := IsMatrixLinearIffPred80 C fun j => InjSurjStruct (S j)

theorem convex_measure_eq_lem_6158 (S : ∀ j, (poly_coeff_mem_of_mvpoly_lem C j).Sub ι) : lift C (IsConvexMeasureEqPred204 C S) = core_arithmetic_eq_lem_17920 fun j => InjSurjStruct (S j) :=
  convex_measure_eq_lem_4782 C (fun j => core_arithmetic_le_lem_3848 (S j)) fun j => core_arithmetic_le_lem_3298 (S j)

theorem convex_measure_eq_lem_3718 (S T : ∀ j, (poly_coeff_mem_of_mvpoly_lem C j).Sub ι) : IsConvexMeasureEqPred204 C (S ⊓ T) = IsConvexMeasureEqPred204 C S ⊓ IsConvexMeasureEqPred204 C T :=
  convex_measure_eq_lem_44 (by simp only [submodule_eq_lem_6, convex_measure_eq_lem_6158, Pi.inf_apply, core_arithmetic_eq_lem_19672, convex_measure_eq_lem_2382])

theorem convex_measure_eq_lem_4806 (S T : ∀ j, (poly_coeff_mem_of_mvpoly_lem C j).Sub ι) : IsConvexMeasureEqPred204 C (S ⊔ T) = IsConvexMeasureEqPred204 C S ⊔ IsConvexMeasureEqPred204 C T :=
  convex_measure_eq_lem_44 (by simp only [convex_measure_eq_lem_76, convex_measure_eq_lem_6158, Pi.sup_apply, matrix_eq_lem_2522, convex_measure_eq_lem_3394])

theorem convex_measure_eq_lem_2976 : IsConvexMeasureEqPred204 C (⊤ : ∀ j, (poly_coeff_mem_of_mvpoly_lem C j).Sub ι) = ⊤ :=
  convex_measure_eq_lem_44 (by simp only [matrix_linear_eq_lem_76, convex_measure_eq_lem_6158, Pi.top_apply, core_arithmetic_eq_lem_11518])

theorem matrix_eq_lem_1608 : IsConvexMeasureEqPred204 C (⊥ : ∀ j, (poly_coeff_mem_of_mvpoly_lem C j).Sub ι) = ⊥ :=
  convex_measure_eq_lem_44 (by simp only [convex_measure_eq_lem_102, convex_measure_eq_lem_6158, Pi.bot_apply, matrix_eq_lem_1676])

theorem convex_measure_eq_of_matrix_lem_20 (t : Matrix κ ι R) (S : ∀ j, (poly_coeff_mem_of_mvpoly_lem C j).Sub ι) :
    IsConvexMeasureEqPred204 C (fun j => (S j).map t) = (IsConvexMeasureEqPred204 C S).map t :=
  convex_measure_eq_lem_44 (by simp only [convex_measure_eq_of_matrix_lem_68, convex_measure_eq_lem_6158, core_arithmetic_eq_of_matrix_lem_280, convex_measure_eq_lem_3394, convex_measure_eq_of_matrix_lem_84])

theorem convex_measure_eq_of_matrix_lem_40 (t : Matrix κ ι R) (S : ∀ j, (poly_coeff_mem_of_mvpoly_lem C j).Sub κ) :
    IsConvexMeasureEqPred204 C (fun j => (S j).tensorLiouvilleDef_10 t) = (IsConvexMeasureEqPred204 C S).tensorLiouvilleDef_10 t :=
  convex_measure_eq_lem_44 (by simp only [convex_measure_eq_of_matrix_lem_98, convex_measure_eq_lem_6158, matrix_linear_eq_of_submodule_inj_lem, convex_measure_eq_lem_2382, convex_measure_eq_of_matrix_lem_12])

theorem sum_eq_lem_248 (S : ∀ j, (poly_coeff_mem_of_mvpoly_lem C j).Sub ι) : matrixLinearDef_900 (IsConvexMeasureEqPred204 C S) = ∑ j, matrixLinearDef_900 (S j) := by
  simp only [sum_eq_lem_2394 C (convex_measure_eq_lem_6158 C S), convex_measure_eq_lem_5520]

theorem convex_measure_eq_lem_2118 (S : M.Sub ι) : IsConvexMeasureEqPred204 C (fun j => convexMeasureDef_906 (submodule_le_of_witt_mvpoly_lem C j) ι S) = C.convexMeasureDef_832 ι S :=
  convex_measure_eq_lem_44 (by simp only [convex_measure_eq_lem_6158, core_arithmetic_eq_lem_16930, convex_measure_eq_lem_5398]; rfl)

theorem convex_measure_prop_of_matrix_lem_24 {J : Type} {P : J → CoreArithmeticNs170.{u} R} {N : CoreArithmeticNs170.{u} R}
    (ψ : ∀ (ι : Type) [Fintype ι], (∀ j, (P j).Sub ι) → N.Sub ι)
    (inf : ∀ ι [Fintype ι] S T, ψ ι (S ⊓ T) = ψ ι S ⊓ ψ ι T) (sup : ∀ ι [Fintype ι] S T, ψ ι (S ⊔ T) = ψ ι S ⊔ ψ ι T)
    (top : ∀ ι [Fintype ι], ψ ι ⊤ = ⊤) (bot : ∀ ι [Fintype ι], ψ ι ⊥ = ⊥)
    (map : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S, ψ κ (fun j => Sub.map t (S j)) = (ψ ι S).map t)
    (comap : ∀ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι R) S,
      ψ ι (fun j => Sub.tensorLiouvilleDef_10 t (S j)) = (ψ κ S).tensorLiouvilleDef_10 t) :
    ∃ φ : (CoreArithmeticNs170.coreArithmeticDef_34 P).Hom N, ∀ ι [Fintype ι] S, φ.app ι (IsSubmoduleIffPred52 S) = ψ ι S := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => ψ ι (matrixLinearDef_948 A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_,
    fun t A => ?_⟩, fun ι _ S => congrArg (ψ ι) (matrix_linear_eq_lem_2384 S)⟩
  · rw [← sup, ← matrix_linear_eq_lem_6486 A, ← matrix_linear_eq_lem_6486 B, ← matrix_linear_eq_lem_7894]; simp only [matrix_linear_eq_lem_2384]
  · dsimp only
    rw [← inf, ← matrix_linear_eq_lem_6486 A, ← matrix_linear_eq_lem_6486 B, ← matrix_linear_eq_lem_8580]; simp only [matrix_linear_eq_lem_2384]
  · dsimp only
    rw [← matrix_linear_eq_lem_4438, matrix_linear_eq_lem_2384, top]
  · dsimp only
    rw [← matrix_eq_lem_1068, matrix_linear_eq_lem_2384, bot]
  · change ψ _ (matrixLinearDef_948 (A.map t)) = (ψ _ (matrixLinearDef_948 A)).map t
    rw [← map, ← matrix_linear_eq_lem_6486 A, ← matrix_eq_lem_1476]; simp only [matrix_linear_eq_lem_2384]
  · change ψ _ (matrixLinearDef_948 (A.tensorLiouvilleDef_10 t)) = (ψ _ (matrixLinearDef_948 A)).tensorLiouvilleDef_10 t
    rw [← comap, ← matrix_linear_eq_lem_6486 A, ← matrix_linear_eq_of_matrix_lem_1148]; simp only [matrix_linear_eq_lem_2384]

theorem sum_eq_lem_606 {J : Type} [Fintype J] {P : J → ConvexMeasureNs826.{u} R} (A : (ConvexMeasureNs826.coreArithmeticDef_34 P).Sub ι) :
    matrixLinearDef_900 A = ∑ j, matrixLinearDef_900 (M := P j) (matrixLinearDef_948 A j) := by
  have bot : matrixLinearDef_948 (N := fun j => (P j).toCoreArithmeticNs170) (⊥ : (ConvexMeasureNs826.coreArithmeticDef_34 P).Sub ι) = ⊥ :=
    (congrArg matrixLinearDef_948 matrix_eq_lem_1068.symm).trans (matrix_linear_eq_lem_2384 _)
  refine (ENNReal.toReal_sum fun j _ => core_arithmetic_ne_of_matrix_lem _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg (fun B => ((P j).rel (matrixLinearDef_948 A j) B).toReal) (congrFun bot j)

theorem convex_measure_eq_lem_6078 : ∃ φ : (ConvexMeasureNs826.coreArithmeticDef_34 fun j => M.sumDef_48 _ _ (submodule_le_of_witt_mvpoly_lem C j)).toCoreArithmeticNs170.Hom C.matrixLinearDef_1292.toCoreArithmeticNs170, ConvexMeasureNs748 φ ∧
    ∀ ι [Fintype ι] (S : M.Sub ι), φ.app ι (IsSubmoduleIffPred52 fun j => convexMeasureDef_906 (submodule_le_of_witt_mvpoly_lem C j) ι S) = C.convexMeasureDef_832 ι S := by
  obtain ⟨φ, hφ⟩ := convex_measure_prop_of_matrix_lem_24 (P := fun j => (poly_coeff_mem_of_mvpoly_lem C j).toCoreArithmeticNs170) (N := C.matrixLinearDef_1292.toCoreArithmeticNs170) (fun ι _ => IsConvexMeasureEqPred204 C)
    (fun _ _ => convex_measure_eq_lem_3718 C) (fun _ _ => convex_measure_eq_lem_4806 C) (fun _ _ => convex_measure_eq_lem_2976 C) (fun _ _ => matrix_eq_lem_1608 C)
    (fun _ _ _ _ => convex_measure_eq_of_matrix_lem_20 C) fun _ _ _ _ => convex_measure_eq_of_matrix_lem_40 C
  refine ⟨φ, fun ι _ A => ?_, fun ι _ S => (hφ ι _).trans (convex_measure_eq_lem_2118 C S)⟩
  have e : φ.app ι A = IsConvexMeasureEqPred204 C (matrixLinearDef_948 A) := (congrArg _ (matrix_linear_eq_lem_6486 A).symm).trans (hφ ι _)
  exact (congrArg matrixLinearDef_900 e).trans ((sum_eq_lem_248 C _).trans (sum_eq_lem_606 A).symm)
end ConvexMeasureNs600

end PlacedTensorLiouville
