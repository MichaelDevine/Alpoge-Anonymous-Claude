module
public import Proofs.MvPolynomial.MvpolyMatrixDet161

public section

noncomputable section

namespace aux_sym_5167.AuxNs3151.AuxNs963

open MvPolynomial

theorem sum_eq_of_matrix_lem_19 {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    subst H (∑ j, C (G i j) * X j) = ∑ k, C ((G * H) i k) * X k := by
  simp only [subst, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

theorem eq_of_mvpoly_lem_2 {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  change _ = (aeval fun i => ∑ j, C (H i j) * X j) (aeval (fun i => ∑ j, C (G i j) * X j) q)
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f q) (funext fun i => (sum_eq_of_matrix_lem_19 G H i).symm)

theorem aux_lem_18594 : matrixDef_172 := by
  intro K _ n N G H
  refine LinearMap.ext fun q => Subtype.ext ?_
  exact eq_of_mvpoly_lem_2 G H q

end aux_sym_5167.AuxNs3151.AuxNs963
