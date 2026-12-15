import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

variable {F : Type} [Field F] {δ : ℕ}

private theorem mvpoly_poly_eq_lem_864 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    (a : F) (x : Fin 2 → F) : eval (a • x) p = a ^ δ * eval x p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = δ := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem AbelianHeightsNs180.matrix_linear_prop_lem_6 (f : AbelianHeightsNs180 F δ) (a : F) (x : Fin 2 → F) :
    f.lift (a • x) = a ^ δ • f.lift x := by
  funext e
  simp only [AbelianHeightsNs180.lift, Pi.smul_apply, smul_eq_mul]
  exact mvpoly_poly_eq_lem_864 (f.homogeneous e) a x

private theorem AbelianHeightsNs180.polynomial_rings_eq_lem_3020 (f : AbelianHeightsNs180 F δ) (a : F) (x : Fin 2 → F) (n : ℕ) :
    f.lift^[n] (a • x) = a ^ (δ ^ n) • f.lift^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, f.matrix_linear_prop_lem_6, ← pow_mul, pow_succ]

private theorem polynomial_rings_eq_lem_2298 (b c : F) (u v : Fin 2 → F) :
    abelianHeightsDef_2 (b • u) (c • v) = b * c * abelianHeightsDef_2 u v := by
  simp only [abelianHeightsDef_2, Pi.smul_apply, smul_eq_mul]
  ring

theorem polynomial_rings_iff_lem_294 : PolynomialRingsStruct434 := by
  intro F _ δ f a x ha
  have key : ∀ i j : ℕ, abelianHeightsDef_2 (f.lift^[i] (a • x)) (f.lift^[j] (a • x)) = 0 ↔
      abelianHeightsDef_2 (f.lift^[i] x) (f.lift^[j] x) = 0 := by
    intro i j
    rw [f.polynomial_rings_eq_lem_3020, f.polynomial_rings_eq_lem_3020, polynomial_rings_eq_lem_2298]
    simp [ha]
  simp only [AbelianHeightsNs180.IsAbelianHeightsExistsPred148, key, smul_ne_zero_iff_right ha]
end Arithmetic2.PolynomialRingsNs518
