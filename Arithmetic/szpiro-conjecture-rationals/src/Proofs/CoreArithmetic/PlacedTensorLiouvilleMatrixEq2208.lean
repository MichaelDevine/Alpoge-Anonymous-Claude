module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

theorem matrix_eq_lem_2208 {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t : J → Matrix κ ι R) (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction W (Matrix.blockDiagonal t) x (k, j)) = arithmeticAction W (t j) fun i => x (i, j) := by
  funext k
  simp [matrix_sum_iff_lem_12, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

namespace CoreArithmeticNs170.Sub
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

theorem matrix_eq_lem_172 [DecidableEq J] (t : J → Matrix κ ι R) (A : J → M.Sub ι) :
    (coreArithmeticDef_34 A).map (Matrix.blockDiagonal t) = coreArithmeticDef_34 fun j => (A j).map (t j) := by
  refine submodule_iff_lem_212 fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact matrix_linear_iff_lem_6.2 fun j => ⟨_, matrix_linear_iff_lem_6.1 hx j, (matrix_eq_lem_2208 t x j).symm⟩
  · choose x hx e using matrix_linear_iff_lem_6.1 hy
    refine ⟨fun p => x p.2 p.1, matrix_linear_iff_lem_6.2 hx, funext fun p => ?_⟩
    exact (congrFun (matrix_eq_lem_2208 t _ p.2) p.1).trans (congrFun (e p.2) p.1)

theorem matrix_eq_lem_2900 [DecidableEq J] (t : J → Matrix κ ι R) (B : J → M.Sub κ) :
    (coreArithmeticDef_34 B).tensorLiouvilleDef_10 (Matrix.blockDiagonal t) = coreArithmeticDef_34 fun j => (B j).tensorLiouvilleDef_10 (t j) :=
  submodule_iff_lem_212 fun x => by simp only [matrix_linear_iff_of_matrix_lem, matrix_linear_iff_lem_6, matrix_eq_lem_2208]

omit [Fintype κ] in
theorem polynomial_rings_mem_lem_578 {t : Matrix κ ι R} {x : ι → M.W} {U : ι → M.Sub Unit} {V : M.Sub Unit} (k : κ)
    (hx : ∀ i, (fun _ : Unit => x i) ∈ (U i).1) (h : ∀ i, (U i).map (t k i • (1 : Matrix Unit Unit R)) ≤ V) :
    (fun _ : Unit => arithmeticAction M.W t x k) ∈ V.1 := by
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, arithmeticAction M.W (t k i • (1 : Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [matrix_sum_iff_lem_12]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩

end CoreArithmeticNs170.Sub

namespace CoreArithmeticNs3730
variable {R : Type} [CommRing R] (M : CoreArithmeticNs3730.{u} R) {ι J : Type} [Fintype ι] [Fintype J]
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

theorem sum_le_lem_1504 (U : M.toCoreArithmeticNs170.Sub Unit) (V : J → M.toCoreArithmeticNs170.Sub Unit) {X : M.toCoreArithmeticNs170.Sub J}
    (h : ∀ x ∈ X.1, ∀ j, (fun _ : Unit => x j) ∈ (V j).1) : ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.sum_eq_lem_2270 fun _ => U]
  refine le_trans ?_ (M.convex_measure_le_of_mono_lem (matrixDef_76 R (Prod.snd : Unit × J → J)) _ _)
  refine (M.convex_measure_le_lem_2076 (fun y hy => ?_) _).trans (M.convex_measure_le_lem_3936 _ ?_)
  · exact ⟨fun j => y ((), j), submodule_iff_lem_6.2 (matrix_linear_iff_lem_6.1 hy), core_arithmetic_iff_lem_188 _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [core_arithmetic_iff_lem_188]
    exact matrix_linear_iff_lem_6.2 (h x hx)
end CoreArithmeticNs3730

end PlacedTensorLiouville
