module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

private theorem mvpoly_poly_eq_lem_864 {σ F : Type} [Field F] {n : ℕ} {p : MvPolynomial σ F}
    (hp : p.IsHomogeneous n) (a : F) (x : σ → F) : eval (a • x) p = a ^ n * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring

theorem polynomial_rings_eq_lem_6804 : PolynomialRingsStruct344 := by
  intro F _ δ f a x
  funext e
  simp only [AbelianHeightsNs180.lift, Pi.smul_apply, smul_eq_mul]
  exact mvpoly_poly_eq_lem_864 (f.homogeneous e) a x

end Arithmetic2.PolynomialRingsNs518
