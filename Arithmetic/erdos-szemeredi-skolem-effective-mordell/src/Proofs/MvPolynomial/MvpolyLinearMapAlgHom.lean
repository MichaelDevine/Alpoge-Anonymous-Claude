module
public import Proofs.MvPolynomial.MvpolyMatrixDet86

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

private noncomputable def mvpolyLinearMapCoeffDef_3 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) : MvPolynomial σ k :=
  ∑ m ∈ R.support, monomial m (f (R.coeff m))

private lemma coeff_eq_of_mvpoly_linear_map_lem_3 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (m : σ →₀ ℕ) :
    (mvpolyLinearMapCoeffDef_3 f R).coeff m = f (R.coeff m) := by
  classical
  rw [mvpolyLinearMapCoeffDef_3, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, map_zero]

private lemma alg_hom_eval_eq_of_mvpoly_lem_3 {k G σ : Type*} [CommRing k] [CommRing G] [Algebra k G]
    (f : G →ₗ[k] k) (R : MvPolynomial σ G) (t : σ → k) :
    eval t (mvpolyLinearMapCoeffDef_3 f R) = f (eval (fun i => algebraMap k G (t i)) R) := by
  rw [mvpolyLinearMapCoeffDef_3, map_sum, eval_eq, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, ← Algebra.commutes,
    ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem aux_lem_21958 : mvpolyAlgHomEvalDef := by
  intro k G σ _ _ _ _ P Q h
  rw [← sub_eq_zero]
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun f => ?_
  have hf : mvpolyLinearMapCoeffDef_3 f (P - Q) = 0 := MvPolynomial.funext fun t => by
    rw [alg_hom_eval_eq_of_mvpoly_lem_3, map_sub, h t, sub_self, map_zero, map_zero]
  simpa [coeff_eq_of_mvpoly_linear_map_lem_3] using congrArg (fun R => R.coeff m) hf

end aux_sym_5167.aux_sym_6953.AuxNs60
