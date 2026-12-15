module
public import Proofs.MatrixLinear.MatrixLinearNs326MvpolyPolySubmodule

public section

noncomputable section

namespace Arithmetic2.AmpleCotangent.MatrixLinearNs326

open MvPolynomial

theorem sum_eq_of_matrix_lem_82 {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    subst H (∑ j, C (G i j) * X j) = ∑ k, C ((G * H) i k) * X k := by
  simp only [subst, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_14 {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  change _ = (aeval fun i => ∑ j, C (H i j) * X j) (aeval (fun i => ∑ j, C (G i j) * X j) q)
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f q) (funext fun i => (sum_eq_of_matrix_lem_82 G H i).symm)

theorem polynomial_rings_eq_lem_4104 : MatrixStruct52 := by
  intro K _ n N G H
  refine LinearMap.ext fun q => Subtype.ext ?_
  exact polynomial_rings_eq_of_mvpoly_poly_lem_14 G H q

end Arithmetic2.AmpleCotangent.MatrixLinearNs326
