import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.PolynomialRings.PolynomialRingsNs274TensorPower

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs274
open MvPolynomial

theorem polynomial_rings_le_lem_660 {k R : ℕ} (h : 4 * k ≤ R) : tensorPower^[k] R ≤ A 1 R := (abs_le_of_mono_lem_12 h).trans (ack_le_ack (by omega) le_rfl)
theorem mvpoly_poly_le_lem_174 {k R : ℕ} (b : ContainsSpecialLinear R) (h : k ≤ 16384 := by omega) : tensorPower^[k] R ≤ A 1 R := polynomial_rings_le_lem_660 (by unfold ContainsSpecialLinear at b; omega)
section
variable {K σ τ α : Type} [CommRing K] {R R' : ℕ} {x y : K} {P Q : MvPolynomial σ K} {s : Finset α}
theorem polynomial_rings_le_lem_1476 (h : PolynomialRingsNs410 R x) (l : R ≤ R') : PolynomialRingsNs410 R' x := CoreArithmeticNs3798.mono h l
theorem abs_le_lem_52 (h : PolynomialRingsNs410 R x) : 1 ≤ R := CoreArithmeticNs3798.nat_deg_exists_lem_2 h
theorem polynomial_rings_le_of_abs_lem_8 {c : ℤ} (h : |c| ≤ R) (p : 1 ≤ R) : PolynomialRingsNs410 R (c : K) := coeff_nat_deg_abs_le_lem_4 h p
theorem polynomial_rings_le_lem_102 (p : 1 ≤ R) : PolynomialRingsNs410 R (0 : K) := convex_measure_eq_zero_lem_678 p
theorem polynomial_rings_le_lem_932 (h : PolynomialRingsNs410 R x) (h' : PolynomialRingsNs410 R y) (l : 2 ≤ R) : PolynomialRingsNs410 (tensorPower^[4] R) (x + y) := CoreArithmeticNs3798.add h h' l
theorem card_sum_le_lem_134 (h : PolynomialRingsNs410 R x) (h' : PolynomialRingsNs410 R y) (l : 2 ≤ R) : PolynomialRingsNs410 (tensorPower^[4] R) (x * y) := CoreArithmeticNs3798.mul h h' l
theorem card_sum_prod_le_lem_10 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, PolynomialRingsNs410 R (f a)) : PolynomialRingsNs410 (tensorPower^[4] R) (∑ a ∈ s, f a) := sum_eq_lem_1244 c h
theorem prod_le_of_card_lem_2 {f : α → K} (c : s.card ≤ R) (h : ∀ a ∈ s, PolynomialRingsNs410 R (f a)) : PolynomialRingsNs410 (tensorPower^[4] R) (∏ a ∈ s, f a) := prod_mem_of_card_lem_12 c h
theorem polynomial_rings_eq_lem_1320 (h : PolynomialRingsNs8 R P) (l : R ≤ R') : PolynomialRingsNs8 R' P := IsMultiplicativeSpectrumPoint.mono h l
theorem mvpoly_poly_le_lem_318 (h : PolynomialRingsNs410 R x) : PolynomialRingsNs8 R (C x : MvPolynomial σ K) := mvpoly_poly_le_lem_6 h
theorem mvpoly_poly_eq_lem_2430 (l : 1 ≤ R) (i : σ) : PolynomialRingsNs8 R (X i : MvPolynomial σ K) := mvpoly_poly_tot_deg_eq_lem_6 l i
theorem mvpoly_poly_card_le_lem_42 {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, PolynomialRingsNs8 R (f a)) : PolynomialRingsNs8 (tensorPower^[4] R) (∑ a ∈ s, f a) := sum_mem_of_tendsto_lem c h
variable [Fintype σ] (n : Fintype.card σ ≤ R)
include n
theorem card_prod_mem_lem_46 {f : α → MvPolynomial σ K} (c : s.card ≤ R) (h : ∀ a ∈ s, PolynomialRingsNs8 R (f a)) : PolynomialRingsNs8 (tensorPower^[8] R) (∏ a ∈ s, f a) :=
  prod_mem_of_mvpoly_poly_lem_2 n c h
theorem polynomial_rings_eq_lem_1784 (h : PolynomialRingsNs8 R P) (h' : PolynomialRingsNs8 R Q) (l : 2 ≤ R) : PolynomialRingsNs8 (tensorPower^[8] R) (P * Q) := IsMultiplicativeSpectrumPoint.mul n h h' l
theorem polynomial_rings_prop_of_mvpoly_poly_lem_34 [Fintype τ] (n' : Fintype.card τ ≤ R) (l : 2 ≤ R) {f : τ → MvPolynomial σ K} {T : MvPolynomial τ K}
    (h : ∀ i, PolynomialRingsNs8 R (f i)) (t : PolynomialRingsNs8 R T) : PolynomialRingsNs8 (tensorPower^[28] R) (bind₁ f T) := polynomial_rings_prop_of_mvpoly_poly_lem_678 n n' l h t
end
variable {K : Type} [Field K] {R : ℕ} {z : K}
theorem poly_coeff_nat_deg_ne_zero_lem (h : PolynomialRingsNs410 R z) : PolynomialRingsNs410 R z⁻¹ := CoreArithmeticNs3798.core_arithmetic_eq_lem_90 h
theorem polynomial_rings_prop_of_mvpoly_poly_lem_120 {p : Polynomial K} (l : 2 ≤ R) (p0 : p ≠ 0) (d : p.natDegree ≤ R) (h : ∀ i, PolynomialRingsNs410 R (p.coeff i)) (e : p.eval z = 0) :
    PolynomialRingsNs410 (tensorPower^[8] R) z := polynomial_rings_prop_of_coeff_nat_deg_lem l p0 d h e

end PureShimuraBounds.PolynomialRingsNs274
