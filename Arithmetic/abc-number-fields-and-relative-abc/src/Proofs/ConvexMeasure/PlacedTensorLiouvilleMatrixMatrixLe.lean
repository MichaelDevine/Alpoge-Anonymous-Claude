module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5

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
theorem core_arithmetic_eq_of_matrix_lem_502 {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : arithmeticAction W (IsMatrixMatrixLePred2 μ t) x (k, m) = arithmeticAction W t (fun i => x (i, m)) k := by
  classical
  simp [IsMatrixMatrixLePred2, matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.one_apply]

section WittSubspaceNs122
variable {M N : CoreArithmeticNs170.{u} R}
def core_arithmetic_eq_lem_17920 (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.coreArithmeticDef_34 Y).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun p : ι × J => (p.1, (), p.2))

theorem core_arithmetic_iff_lem_638 {Y : J → M.Sub ι} {x} : x ∈ (core_arithmetic_eq_lem_17920 Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  matrix_linear_iff_lem_450.trans matrix_linear_iff_lem_6

theorem core_arithmetic_le_lem_6272 {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : core_arithmetic_eq_lem_17920 Y ≤ core_arithmetic_eq_lem_17920 Z := matrix_le_lem_8 _ (matrix_linear_le_lem_38 h)

theorem convex_measure_eq_lem_2382 (Y Z : J → M.Sub ι) : core_arithmetic_eq_lem_17920 (fun j => Y j ⊓ Z j) = core_arithmetic_eq_lem_17920 Y ⊓ core_arithmetic_eq_lem_17920 Z := by
  rw [core_arithmetic_eq_lem_17920, submodule_eq_lem_58, Sub.matrix_eq_lem_32, core_arithmetic_eq_lem_17920, core_arithmetic_eq_lem_17920]

theorem convex_measure_eq_lem_3394 (Y Z : J → M.Sub ι) : core_arithmetic_eq_lem_17920 (fun j => Y j ⊔ Z j) = core_arithmetic_eq_lem_17920 Y ⊔ core_arithmetic_eq_lem_17920 Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (core_arithmetic_le_lem_6272 fun _ => le_sup_left) (core_arithmetic_le_lem_6272 fun _ => le_sup_right))
  choose a ha b hb e using fun j => submodule_matrix_iff_lem.1 (core_arithmetic_iff_lem_638.1 hx j)
  exact submodule_matrix_iff_lem.2 ⟨fun p => a p.2.2 p.1, core_arithmetic_iff_lem_638.2 ha, fun p => b p.2.2 p.1, core_arithmetic_iff_lem_638.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem matrix_eq_lem_2696 (U : J → M.Sub Unit) : (Sub.coreArithmeticDef_34 U).polynomial_rings_eq_lem_4394 ι = core_arithmetic_eq_lem_17920 fun j => (U j).pow ι :=
  submodule_iff_lem_212 fun x => by
    simp only [core_arithmetic_iff_of_matrix_lem_14, core_arithmetic_iff_lem_638, submodule_iff_lem_6]
    exact (forall_congr' fun _ => Sub.matrix_linear_iff_lem_6).trans forall_comm

theorem convex_measure_eq_of_matrix_lem_12 (t : Matrix κ ι R) (Y : J → M.Sub κ) : core_arithmetic_eq_lem_17920 (fun j => (Y j).tensorLiouvilleDef_10 t) =
    (core_arithmetic_eq_lem_17920 Y).tensorLiouvilleDef_10 (IsMatrixMatrixLePred2 (Unit × J) t) :=
  submodule_iff_lem_212 fun x => by simp only [core_arithmetic_iff_lem_638, Sub.matrix_linear_iff_of_matrix_lem, core_arithmetic_eq_of_matrix_lem_502]

theorem convex_measure_eq_of_matrix_lem_84 (t : Matrix κ ι R) (Y : J → M.Sub ι) : core_arithmetic_eq_lem_17920 (fun j => (Y j).map t) =
    (core_arithmetic_eq_lem_17920 Y).map (IsMatrixMatrixLePred2 (Unit × J) t) := by
  refine submodule_iff_lem_212 fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.polynomial_rings_iff_lem_6.1 (core_arithmetic_iff_lem_638.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, core_arithmetic_iff_lem_638.2 hx, funext fun p => ?_⟩
    exact (core_arithmetic_eq_of_matrix_lem_502 t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact core_arithmetic_iff_lem_638.2 fun j => ⟨_, core_arithmetic_iff_lem_638.1 hx j, funext fun k => (core_arithmetic_eq_of_matrix_lem_502 t x k ((), j)).symm⟩

theorem convex_measure_eq_lem_1352 (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (core_arithmetic_eq_lem_17920 Y) = core_arithmetic_eq_lem_17920 fun j => φ.app ι (Y j) := by
  rw [core_arithmetic_eq_lem_17920, φ.matrix_fld_26, φ.matrix_linear_eq_lem_9818, core_arithmetic_eq_lem_17920]

def ideal_prime_eq_zero_lem (X : M.Sub (ι × Unit)) : M.Sub ι := X.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Prod.fst)

theorem convex_measure_iff_lem_64 {X : M.Sub (ι × Unit)} {x} : x ∈ (ideal_prime_eq_zero_lem X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := matrix_linear_iff_lem_450

theorem convex_measure_le_lem_538 {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : ideal_prime_eq_zero_lem X ≤ ideal_prime_eq_zero_lem Y := matrix_le_lem_8 _ h

theorem matrix_eq_lem_48 (X Y : M.Sub (ι × Unit)) : ideal_prime_eq_zero_lem (X ⊓ Y) = ideal_prime_eq_zero_lem X ⊓ ideal_prime_eq_zero_lem Y := Sub.matrix_eq_lem_32 _ X Y

theorem convex_measure_eq_lem_140 (X Y : M.Sub (ι × Unit)) : ideal_prime_eq_zero_lem (X ⊔ Y) = ideal_prime_eq_zero_lem X ⊔ ideal_prime_eq_zero_lem Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (convex_measure_le_lem_538 le_sup_left) (convex_measure_le_lem_538 le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := submodule_matrix_iff_lem.1 (convex_measure_iff_lem_64.1 hx)
  exact submodule_matrix_iff_lem.2 ⟨fun i => a (i, ()), convex_measure_iff_lem_64.2 ha, fun i => b (i, ()), convex_measure_iff_lem_64.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem convex_measure_eq_lem_5942 (U : M.Sub Unit) : ideal_prime_eq_zero_lem (U.polynomial_rings_eq_lem_4394 ι) = U.pow ι :=
  submodule_iff_lem_212 fun x => by simp only [convex_measure_iff_lem_64, core_arithmetic_iff_of_matrix_lem_14, submodule_iff_lem_6]

theorem matrix_eq_lem_2422 (S : M.Sub ι) : ideal_prime_eq_zero_lem (S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fun i => (i, ()))) = S :=
  submodule_iff_lem_212 fun _ => convex_measure_iff_lem_64.trans matrix_linear_iff_lem_450

theorem convex_measure_eq_of_matrix_lem_146 (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    ideal_prime_eq_zero_lem (X.tensorLiouvilleDef_10 (IsMatrixMatrixLePred2 Unit t)) = (ideal_prime_eq_zero_lem X).tensorLiouvilleDef_10 t :=
  submodule_iff_lem_212 fun x => by
    rw [convex_measure_iff_lem_64, Sub.matrix_linear_iff_of_matrix_lem, Sub.matrix_linear_iff_of_matrix_lem, convex_measure_iff_lem_64]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => core_arithmetic_eq_of_matrix_lem_502 t _ p.1 p.2))

theorem convex_measure_eq_of_matrix_lem_2 (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    ideal_prime_eq_zero_lem (X.map (IsMatrixMatrixLePred2 Unit t)) = (ideal_prime_eq_zero_lem X).map t := by
  refine submodule_iff_lem_212 fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.polynomial_rings_iff_lem_6.1 (convex_measure_iff_lem_64.1 hy)
    exact ⟨fun i => x (i, ()), convex_measure_iff_lem_64.2 hx, funext fun k => (core_arithmetic_eq_of_matrix_lem_502 t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact convex_measure_iff_lem_64.2 ⟨_, convex_measure_iff_lem_64.1 hx, funext fun p => core_arithmetic_eq_of_matrix_lem_502 t _ p.1 p.2⟩
end WittSubspaceNs122

section h_step_hyp_42970
open ConvexMeasureNs826
variable {M : ConvexMeasureNs826.{u} R}

theorem sum_eq_lem_920 (Y : J → M.Sub ι) : matrixLinearDef_900 (M := M) (core_arithmetic_eq_lem_17920 Y) = ∑ j, matrixLinearDef_900 (Y j) :=
  (core_arithmetic_eq_lem_11262 ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (card_sum_eq_lem_26 Y)

theorem convex_measure_ne_lem_68 (X : M.Sub (ι × Unit)) : matrixLinearDef_900 (M := M) (ideal_prime_eq_zero_lem X) = matrixLinearDef_900 X := core_arithmetic_eq_lem_11262 (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem convex_measure_le_lem_2436 (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) : B.polynomial_rings_eq_lem_4394 ι ≤ CoreArithmeticNs3872.lift S :=
  CoreArithmeticNs3872.convex_measure_eq_lem_102.symm.trans_le (CoreArithmeticNs3872.inj_iff_lem.2 bot_le)

theorem matrix_le_lem_140 (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) : CoreArithmeticNs3872.lift S ≤ A.polynomial_rings_eq_lem_4394 ι :=
  (CoreArithmeticNs3872.inj_iff_lem.2 le_top).trans_eq CoreArithmeticNs3872.matrix_linear_eq_lem_76

theorem matrix_eq_lem_4 (t : Matrix J ι R) (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) :
    CoreArithmeticNs3872.lift (S.map t : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub J) = (CoreArithmeticNs3872.lift S).map (IsMatrixMatrixLePred2 κ t) ⊔ B.polynomial_rings_eq_lem_4394 J := CoreArithmeticNs3872.matrix_eq_lem_4 t S

theorem matrix_eq_lem_2056 (t : Matrix J ι R) (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub J) :
    CoreArithmeticNs3872.lift (S.tensorLiouvilleDef_10 t : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) = (CoreArithmeticNs3872.lift S).tensorLiouvilleDef_10 (IsMatrixMatrixLePred2 κ t) ⊓ A.polynomial_rings_eq_lem_4394 ι :=
  CoreArithmeticNs3872.matrix_eq_lem_2056 t S

theorem convex_measure_eq_lem_4012 (S : (M.toCoreArithmeticNs3872.cont_measurable_norm_eq_lem A B hBA h).Sub ι) :
    matrixLinearDef_900 S = matrixLinearDef_900 (M := M) (CoreArithmeticNs3872.lift S) - matrixLinearDef_900 (M := M) (B.polynomial_rings_eq_lem_4394 ι) :=
  (CoreArithmeticNs3872.convex_measure_eq_lem_2124 S).trans (core_arithmetic_le_lem_3296 (convex_measure_le_lem_2436 S))
end h_step_hyp_42970
end ConvexMeasureNs600

end PlacedTensorLiouville
