module
public import Proofs.MatrixLinear.MatrixLinearNs24TensorLiouvilleNs20

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

private noncomputable def mvpolyPolyMvpolyDef_230 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) : MvPolynomial σ k :=
  ∑ m ∈ R.support, monomial m (f (R.coeff m))

private lemma coeff_eq_of_mvpoly_poly_lem_184 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (m : σ →₀ ℕ) :
    (mvpolyPolyMvpolyDef_230 f R).coeff m = f (R.coeff m) := by
  classical
  rw [mvpolyPolyMvpolyDef_230, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_236 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (t : σ → k) :
    eval t (mvpolyPolyMvpolyDef_230 f R) = f (eval (fun i => algebraMap k G (t i)) R) := by
  rw [mvpolyPolyMvpolyDef_230, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem mvpoly_poly_coeff_eq_zero_lem_56 : IsMvpolyPolyEqPred50 := by
  intro k G σ _ _ _ _ P Q h
  rw [← sub_eq_zero]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun f => ?_
  have hf : mvpolyPolyMvpolyDef_230 f (P - Q) = 0 := MvPolynomial.funext fun t => by
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_236, map_sub, h t, sub_self, map_zero, map_zero]
  simpa [coeff_eq_of_mvpoly_poly_lem_184] using congrArg (fun R => R.coeff m) hf

end Arithmetic2.AbelianHeights.MatrixLinearNs24
