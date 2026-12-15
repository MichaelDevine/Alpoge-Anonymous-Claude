module
public import Proofs.PolynomialRings.Sized2MvpolyPolyStruct320

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2

open MvPolynomial

namespace PolynomialRingsNs1482

theorem mvpoly_poly_eq_zero_lem_254 {σ : Type} : IsMvpolyPolySuppLePred22 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [IsMvpolyPolySuppLePred22]

theorem mvpoly_poly_eq_lem_566 {σ : Type} (c : ℤ) : IsMvpolyPolySuppLePred22 (C c : MvPolynomial σ ℤ) = c.natAbs := by
  by_cases hc : c = 0
  · subst hc
    simp [IsMvpolyPolySuppLePred22]
  · unfold IsMvpolyPolySuppLePred22
    classical
    rw [support_C, ite_eq_right hc, Finset.sum_singleton, coeff_C, ite_eq_left rfl]

theorem sum_le_of_mvpoly_poly_lem_34 (hA : MvpolyPolyStruct320) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_eq_zero_lem_254]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hA _ _).trans (Nat.add_le_add_left ih _)

theorem artin_galois_le_of_mvpoly_poly_lem_20 (hM : PolynomialRingsNs1594) {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    IsMvpolyPolySuppLePred22 (P ^ n) ≤ IsMvpolyPolySuppLePred22 P ^ n := by
  induction n with
  | zero => simpa using (mvpoly_poly_eq_lem_566 (σ := σ) 1).le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (hM _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prod_le_of_mvpoly_poly_lem_28 (hM : PolynomialRingsNs1594) {ι σ : Type} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : IsMvpolyPolySuppLePred22 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, IsMvpolyPolySuppLePred22 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mvpoly_poly_eq_lem_566 (σ := σ) 1).le
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hM _ _).trans (Nat.mul_le_mul_left _ ih)

theorem polynomial_rings_le_of_mvpoly_poly_lem_142 (hM : PolynomialRingsNs1594) {σ τ : Type}
    (f : σ → MvPolynomial τ ℤ) (L : ℕ) (hL : 1 ≤ L) (hf : ∀ v, IsMvpolyPolySuppLePred22 (f v) ≤ L)
    (m : σ →₀ ℕ) (c : ℤ) (D : ℕ) (hD : (∑ v ∈ m.support, m v) ≤ D) :
    IsMvpolyPolySuppLePred22 (bind₁ f (monomial m c)) ≤ c.natAbs * L ^ D := by
  rw [bind₁_monomial]
  refine (hM _ _).trans ?_
  rw [mvpoly_poly_eq_lem_566]
  refine Nat.mul_le_mul_left _ ?_
  refine (prod_le_of_mvpoly_poly_lem_28 hM _ _).trans ?_
  calc ∏ v ∈ m.support, IsMvpolyPolySuppLePred22 (f v ^ m v)
      ≤ ∏ v ∈ m.support, L ^ m v :=
        Finset.prod_le_prod fun v _ => (artin_galois_le_of_mvpoly_poly_lem_20 hM _ _).trans (Nat.pow_le_pow_left (hf v) _)
    _ = L ^ (∑ v ∈ m.support, m v) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ L ^ D := Nat.pow_le_pow_right hL hD

end PolynomialRingsNs1482

open PolynomialRingsNs1482 in
theorem tot_deg_eq_lem_22 : MvpolyPolyStruct320 → PolynomialRingsNs1594 → MvpolyPolyTotDegStruct := by
  intro hA hM σ τ G f L hL hf
  conv_lhs => rw [G.as_sum, map_sum]
  refine (sum_le_of_mvpoly_poly_lem_34 hA _ _).trans ?_
  unfold IsMvpolyPolySuppLePred22
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun m hm =>
    polynomial_rings_le_of_mvpoly_poly_lem_142 hM f L hL hf m _ _ (le_totalDegree hm)

end Arithmetic2.AbelianHeightsNs198.ExplicitInequalities.Sized2
