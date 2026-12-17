module
public import Proofs.MvPolynomial.Mvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

private theorem eval_eq_lem_43 {σ F : Type} [Field F] {n : ℕ} {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous n) (a : F) (x : σ → F) : eval (a • x) p = a ^ n * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring

theorem aux_lem_30633 : auxDef_10590 := by
  intro F _ δ f a x
  funext e
  simp only [AuxNs2124.lift, Pi.smul_apply, smul_eq_mul]
  exact eval_eq_lem_43 (f.homogeneous e) a x

end aux_sym_5167.AuxNs1607
