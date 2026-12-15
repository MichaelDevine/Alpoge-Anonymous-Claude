module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart5
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs600
open CoreArithmeticNs170 CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def IsMatrixMatrixLePred2 (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem core_arithmetic_eq_of_matrix_lem_502 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ]
    (t : Matrix κ ι R) (x : ι × μ → W) (k : κ) (m : μ) :
    arithmeticAction W (IsMatrixMatrixLePred2 μ t) x (k, m) = arithmeticAction W t (fun i => x (i, m)) k := by
  classical
  simp [matrix_sum_iff_lem_12, IsMatrixMatrixLePred2, Matrix.one_apply, Fintype.sum_prod_type, ite_smul]

section WittSubspaceNs122
variable {M N : CoreArithmeticNs170.{u} R}
def core_arithmetic_eq_lem_17920 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.coreArithmeticDef_34 Y).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun p : ι × J => (p.1, (), p.2))

theorem core_arithmetic_iff_lem_638 {Y : J → M.Sub ι} {x} :
    x ∈ (core_arithmetic_eq_lem_17920 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  Sub.matrix_linear_iff_lem_450.trans Sub.matrix_linear_iff_lem_6

private theorem convex_measure_eq_lem_3226 (Y : J → M.Sub ι) :
    core_arithmetic_eq_lem_17920 Y = (Sub.coreArithmeticDef_34 Y).map (IsCoreArithmeticExistsPred526 R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.matrix_linear_eq_of_matrix_lem_1352 ((matrix_eq_lem_2946 _ _).trans matrix_eq_lem_1206) ((matrix_eq_lem_2946 _ _).trans matrix_eq_lem_1206) _).symm

theorem core_arithmetic_le_lem_6272 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : core_arithmetic_eq_lem_17920 Y ≤ core_arithmetic_eq_lem_17920 Z :=
  Sub.matrix_le_lem_8 _ (Sub.matrix_linear_le_lem_38 h)

theorem convex_measure_eq_lem_2382 (Y Z : J → M.Sub ι) : core_arithmetic_eq_lem_17920 (fun j => Y j ⊓ Z j) = core_arithmetic_eq_lem_17920 Y ⊓ core_arithmetic_eq_lem_17920 Z := by
  simp only [core_arithmetic_eq_lem_17920, Sub.submodule_eq_lem_58, Sub.matrix_eq_lem_32]

theorem convex_measure_eq_lem_3394 (Y Z : J → M.Sub ι) : core_arithmetic_eq_lem_17920 (fun j => Y j ⊔ Z j) = core_arithmetic_eq_lem_17920 Y ⊔ core_arithmetic_eq_lem_17920 Z := by
  simp only [convex_measure_eq_lem_3226, Sub.submodule_eq_lem_424, Sub.core_arithmetic_prop_of_matrix_lem_2]

theorem matrix_eq_lem_2696 (U : J → M.Sub Unit) : (Sub.coreArithmeticDef_34 U).polynomial_rings_eq_lem_4394 ι = core_arithmetic_eq_lem_17920 fun j => (U j).pow ι := by
  ext x
  simp only [Sub.core_arithmetic_iff_of_matrix_lem_14, Sub.matrix_linear_iff_lem_6, core_arithmetic_iff_lem_638, Sub.submodule_iff_lem_6]
  exact forall_comm

theorem convex_measure_eq_of_matrix_lem_12 (t : Matrix κ ι R) (Y : J → M.Sub κ) : core_arithmetic_eq_lem_17920 (fun j => (Y j).tensorLiouvilleDef_10 t) =
    (core_arithmetic_eq_lem_17920 Y).tensorLiouvilleDef_10 (IsMatrixMatrixLePred2 (Unit × J) t) := by
  ext x
  simp only [core_arithmetic_iff_lem_638, Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_of_matrix_lem_502]

theorem convex_measure_eq_of_matrix_lem_84 (t : Matrix κ ι R) (Y : J → M.Sub ι) : core_arithmetic_eq_lem_17920 (fun j => (Y j).map t) =
    (core_arithmetic_eq_lem_17920 Y).map (IsMatrixMatrixLePred2 (Unit × J) t) := by
  ext y
  simp only [core_arithmetic_iff_lem_638, Sub.polynomial_rings_iff_lem_6]
  refine ⟨fun hy => ?_, ?_⟩
  · choose x hx hxy using hy
    exact ⟨fun q => x q.2.2 q.1, hx,
      funext fun ⟨k, _, j⟩ => (core_arithmetic_eq_of_matrix_lem_502 t _ k _).trans (congrFun (hxy j) k)⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (core_arithmetic_eq_of_matrix_lem_502 t x k ((), j)).symm⟩

theorem convex_measure_eq_lem_1352 (φ : M.Hom N) (Y : J → M.Sub ι) :
    φ.app _ (core_arithmetic_eq_lem_17920 Y) = core_arithmetic_eq_lem_17920 fun j => φ.app ι (Y j) := by
  simp only [core_arithmetic_eq_lem_17920, φ.matrix_fld_26, Hom.matrix_linear_eq_lem_9818]

def ideal_prime_eq_zero_lem (X : M.Sub (ι × Unit)) : M.Sub ι := X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Prod.fst)

theorem convex_measure_iff_lem_64 {X : M.Sub (ι × Unit)} {x} :
    x ∈ (ideal_prime_eq_zero_lem X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := Sub.matrix_linear_iff_lem_450

private theorem convex_measure_eq_lem_1014 (X : M.Sub (ι × Unit)) :
    ideal_prime_eq_zero_lem X = X.map (IsCoreArithmeticExistsPred526 R fun i : ι => (i, ())) := by
  classical
  exact (Sub.matrix_linear_eq_of_matrix_lem_1352 ((matrix_eq_lem_2946 _ _).trans matrix_eq_lem_1206) ((matrix_eq_lem_2946 _ _).trans matrix_eq_lem_1206) _).symm

theorem convex_measure_le_lem_538 {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : ideal_prime_eq_zero_lem X ≤ ideal_prime_eq_zero_lem Y := Sub.matrix_le_lem_8 _ h

theorem matrix_eq_lem_48 (X Y : M.Sub (ι × Unit)) : ideal_prime_eq_zero_lem (X ⊓ Y) = ideal_prime_eq_zero_lem X ⊓ ideal_prime_eq_zero_lem Y := Sub.matrix_eq_lem_32 _ _ _

theorem convex_measure_eq_lem_140 (X Y : M.Sub (ι × Unit)) : ideal_prime_eq_zero_lem (X ⊔ Y) = ideal_prime_eq_zero_lem X ⊔ ideal_prime_eq_zero_lem Y := by
  simp only [convex_measure_eq_lem_1014, Sub.core_arithmetic_prop_of_matrix_lem_2]

theorem convex_measure_eq_lem_5942 (U : M.Sub Unit) : ideal_prime_eq_zero_lem (U.polynomial_rings_eq_lem_4394 ι) = U.pow ι := by
  ext x
  simp only [convex_measure_iff_lem_64, Sub.core_arithmetic_iff_of_matrix_lem_14, Sub.submodule_iff_lem_6]

theorem matrix_eq_lem_2422 (S : M.Sub ι) : ideal_prime_eq_zero_lem (S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun i => (i, ()))) = S := by
  ext
  exact convex_measure_iff_lem_64.trans Sub.matrix_linear_iff_lem_450

private theorem convex_measure_eq_of_matrix_lem_152 {W : Type u} [AddCommGroup W] [Module R W] (t : Matrix κ ι R)
    (x : ι → W) : arithmeticAction W (IsMatrixMatrixLePred2 Unit t) (fun p : ι × Unit => x p.1) = fun p => arithmeticAction W t x p.1 :=
  funext fun p => core_arithmetic_eq_of_matrix_lem_502 t _ p.1 p.2

theorem convex_measure_eq_of_matrix_lem_146 (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    ideal_prime_eq_zero_lem (X.tensorLiouvilleDef_10 (IsMatrixMatrixLePred2 Unit t)) = (ideal_prime_eq_zero_lem X).tensorLiouvilleDef_10 t := by
  ext x
  simp only [convex_measure_iff_lem_64, Sub.matrix_linear_iff_of_matrix_lem, convex_measure_eq_of_matrix_lem_152]

theorem convex_measure_eq_of_matrix_lem_2 (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    ideal_prime_eq_zero_lem (X.map (IsMatrixMatrixLePred2 Unit t)) = (ideal_prime_eq_zero_lem X).map t := by
  ext y
  simp only [convex_measure_iff_lem_64, Sub.polynomial_rings_iff_lem_6]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, ?_⟩
  · exact ⟨fun i => x (i, ()), hx,
      funext fun k => (core_arithmetic_eq_of_matrix_lem_502 t x k ()).symm.trans (congrFun hxy (k, ()))⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, convex_measure_eq_of_matrix_lem_152 t z⟩
end WittSubspaceNs122

section h_step_hyp_42970
open ConvexMeasureNs826
variable {M : ConvexMeasureNs826.{u} R}

theorem sum_eq_lem_920 (Y : J → M.Sub ι) : matrixLinearDef_900 (M := M) (core_arithmetic_eq_lem_17920 Y) = ∑ j, matrixLinearDef_900 (Y j) :=
  (core_arithmetic_eq_lem_11262 (M := M) ((Equiv.refl ι).prodCongr (Equiv.punitProd J)).symm _).trans (card_sum_eq_lem_26 Y)

theorem convex_measure_ne_lem_68 (X : M.Sub (ι × Unit)) : matrixLinearDef_900 (M := M) (ideal_prime_eq_zero_lem X) = matrixLinearDef_900 X :=
  core_arithmetic_eq_lem_11262 (M := M) (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem convex_measure_le_lem_2436 (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) : B.polynomial_rings_eq_lem_4394 ι ≤ CoreArithmeticNs3872.lift S :=
  CoreArithmeticNs3872.convex_measure_eq_lem_102.ge.trans (CoreArithmeticNs3872.inj_iff_lem.2 bot_le)

theorem matrix_le_lem_140 (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) : CoreArithmeticNs3872.lift S ≤ A.polynomial_rings_eq_lem_4394 ι :=
  (CoreArithmeticNs3872.inj_iff_lem.2 le_top).trans CoreArithmeticNs3872.matrix_linear_eq_lem_76.le

theorem matrix_eq_lem_4 (t : Matrix J ι R) (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) :
    CoreArithmeticNs3872.lift (S.map t : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub J) =
      (CoreArithmeticNs3872.lift S).map (IsMatrixMatrixLePred2 κ t) ⊔ B.polynomial_rings_eq_lem_4394 J :=
  CoreArithmeticNs3872.matrix_eq_lem_4 t S

theorem matrix_eq_lem_2056 (t : Matrix J ι R) (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub J) :
    CoreArithmeticNs3872.lift (S.tensorLiouvilleDef_10 t : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) =
      (CoreArithmeticNs3872.lift S).tensorLiouvilleDef_10 (IsMatrixMatrixLePred2 κ t) ⊓ A.polynomial_rings_eq_lem_4394 ι :=
  CoreArithmeticNs3872.matrix_eq_lem_2056 t S

theorem convex_measure_eq_lem_4012 (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) :
    matrixLinearDef_900 S = matrixLinearDef_900 (M := M) (CoreArithmeticNs3872.lift S) - matrixLinearDef_900 (M := M) (B.polynomial_rings_eq_lem_4394 ι) := by
  rw [CoreArithmeticNs3872.convex_measure_eq_lem_2124, core_arithmetic_le_lem_3296 (convex_measure_le_lem_2436 S)]
end h_step_hyp_42970
end ConvexMeasureNs600

end PlacedTensorLiouville
