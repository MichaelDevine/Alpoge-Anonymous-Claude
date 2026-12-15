module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open MvPolynomial

namespace PolynomialRingsNs1418

theorem polynomial_rings_eq_lem_7366 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

theorem polynomial_rings_eq_lem_230 {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x

theorem polynomial_rings_eq_lem_54 {R : Type*} [CommRing R] (d : R → R) (matrix_linear_le_lem_250 : ∀ x y, d (x + y) = d x + d y) (n : ℕ)
    (x y : R) : d^[n] (x + y) = d^[n] x + d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polynomial_rings_eq_lem_7366, ih, matrix_linear_le_lem_250, polynomial_rings_eq_lem_7366, polynomial_rings_eq_lem_7366]

theorem sum_mem_lem_10 {R : Type*} [CommRing R] (d : R → R) (matrix_linear_le_lem_250 : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (n : ℕ) (x y : R) :
    d^[n] (x * y) = ∑ mvpolyPolyAbsDef_78 ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose mvpolyPolyAbsDef_78.1 • (d^[mvpolyPolyAbsDef_78.1] x * d^[mvpolyPolyAbsDef_78.2] y) := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → R), d (∑ i ∈ s, F i) = ∑ i ∈ s, d (F i) :=
    fun s F => map_sum (AddMonoidHom.mk' d matrix_linear_le_lem_250) F s
  have supp_deg_mem_lem : ∀ (k : ℕ) (z : R), d (k • z) = k • d z := fun k z => map_nsmul (AddMonoidHom.mk' d matrix_linear_le_lem_250) k z
  have hs : ∀ (k : ℕ) (z : R), d (d^[k] z) = d^[k + 1] z := fun k z => (polynomial_rings_eq_lem_7366 d k z).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Finset.sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => d^[i] x * d^[j] y) n
    rw [key, polynomial_rings_eq_lem_7366, ih, hsum]
    simp only [supp_deg_mem_lem, hmul, smul_add, Finset.sum_add_distrib, hs]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun mvpolyPolyAbsDef_78 hij => by
      rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm]

theorem polynomial_rings_eq_of_prime_lem_22 {R : Type*} [CommRing R] (d : R → R) (matrix_linear_le_lem_250 : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (p : ℕ) (hp : p.Prime)
    (hc : ∀ k, 0 < k → k < p → ∀ z : R, p.choose k • z = 0) (x y : R) :
    d^[p] (x * y) = d^[p] x * y + x * d^[p] y := by
  rw [sum_mem_lem_10 d matrix_linear_le_lem_250 hmul, Finset.sum_eq_add_of_mem (p, 0) (0, p) (by simp) (by simp)
    (by simp [hp.ne_zero])]
  · simp
  · rintro ⟨i, j⟩ hij coeff_ne_zero_of_val_lem
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at coeff_ne_zero_of_val_lem
    exact hc i (by omega) (by omega) _

section
variable (p : ℕ) [Fact p.Prime] (b : ℕ)

def polyDerivCoeffDef (f : ArtinGaloisNs444 p) : ArtinGaloisNs444 p := f.sum fun j q => Polynomial.monomial j (pderiv 0 q)

theorem poly_deriv_supp_lt_lem (f : ArtinGaloisNs444 p) (n : ℕ) : (polyDerivCoeffDef p f).coeff n = pderiv 0 (f.coeff n) := by
  rw [polyDerivCoeffDef, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem poly_coeff_eq_lem_40 (f g : ArtinGaloisNs444 p) : polyDerivCoeffDef p (f + g) = polyDerivCoeffDef p f + polyDerivCoeffDef p g := by
  ext n
  simp only [poly_deriv_supp_lt_lem, Polynomial.coeff_add, map_add]

theorem polynomial_rings_eq_lem_1864 (f g : ArtinGaloisNs444 p) :
    polyDerivCoeffDef p (f * g) = polyDerivCoeffDef p f * g + f * polyDerivCoeffDef p g := by
  refine Polynomial.ext fun n => ?_
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, poly_deriv_supp_lt_lem, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  refine (add_comm _ _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem poly_deriv_coeff_eq_zero_lem_6 (q : MatrixLinearNs1918 p) : polyDerivCoeffDef p (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  ext n
  rw [poly_deriv_supp_lt_lem, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem poly_deriv_coeff_eq_zero_lem_4 : polyDerivCoeffDef p (Polynomial.X : ArtinGaloisNs444 p) = 0 := by
  ext n
  rw [poly_deriv_supp_lt_lem, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

theorem poly_deriv_eq_lem_54 (f : ArtinGaloisNs444 p) : mvpolyPolyDerivDef_70 p b f =
    polyDerivCoeffDef p f - Polynomial.C (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f := rfl

theorem poly_deriv_eq_lem_78 (f g : ArtinGaloisNs444 p) : mvpolyPolyDerivDef_70 p b (f + g) = mvpolyPolyDerivDef_70 p b f + mvpolyPolyDerivDef_70 p b g := by
  rw [poly_deriv_eq_lem_54, poly_deriv_eq_lem_54, poly_deriv_eq_lem_54, poly_coeff_eq_lem_40, Polynomial.derivative_add]
  ring

theorem poly_deriv_eq_lem_98 (f g : ArtinGaloisNs444 p) : mvpolyPolyDerivDef_70 p b (f * g) = mvpolyPolyDerivDef_70 p b f * g + f * mvpolyPolyDerivDef_70 p b g := by
  rw [poly_deriv_eq_lem_54, poly_deriv_eq_lem_54, poly_deriv_eq_lem_54, polynomial_rings_eq_lem_1864, Polynomial.derivative_mul]
  ring

theorem poly_deriv_eq_lem_96 (q : MatrixLinearNs1918 p) : mvpolyPolyDerivDef_70 p b (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  rw [poly_deriv_eq_lem_54, poly_deriv_coeff_eq_zero_lem_6, Polynomial.derivative_C, mul_zero, sub_zero]

theorem poly_deriv_eq_lem_102 : mvpolyPolyDerivDef_70 p b Polynomial.X = -Polynomial.C (C (b : CoreArithmeticNs2718 p) * X 1 ^ p * X 0 ^ (p - 1)) := by
  rw [poly_deriv_eq_lem_54, poly_deriv_coeff_eq_zero_lem_4, Polynomial.derivative_X, mul_one, zero_sub]

theorem poly_deriv_eq_lem_24 (n : ℕ) (q : MatrixLinearNs1918 p) :
    (mvpolyPolyDerivDef_70 p b)^[n] (Polynomial.C q) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [polynomial_rings_eq_lem_7366, ih, poly_deriv_eq_lem_96, polynomial_rings_eq_lem_7366]

theorem deriv_eq_lem_170 (c q : MatrixLinearNs1918 p) (hc : pderiv 0 c = 0) (n : ℕ) :
    (⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[n] (c * q) =
      c * (⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polynomial_rings_eq_lem_7366, ih, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      polynomial_rings_eq_lem_7366]

theorem deriv_eq_lem_712 (m : ℕ) : pderiv 0 (X 0 ^ (m + 1) : MatrixLinearNs1918 p) = ((m : MatrixLinearNs1918 p) + 1) * X 0 ^ m := by
  simp [Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]

theorem deriv_eq_lem_348 (m : ℕ) :
    (⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[m] (X 0 ^ m) = (m.factorial : MatrixLinearNs1918 p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [polynomial_rings_eq_lem_230, deriv_eq_lem_712, deriv_eq_lem_170 p _ _ (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring

theorem deriv_eq_zero_lem_146 (i : Fin 2) : pderiv 0 (pderiv 0 (X i : MatrixLinearNs1918 p)) = 0 := by
  by_cases h : i = 0
  · subst h
    simp [pderiv_X_self]
  · simp [pderiv_X, Pi.single_apply, h]

theorem deriv_eq_zero_lem_4 (q : MatrixLinearNs1918 p) (hq : pderiv 0 (pderiv 0 q) = 0) :
    (⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[p] q = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ n, (⇑(pderiv 0 : Derivation (CoreArithmeticNs2718 p) (MatrixLinearNs1918 p) (MatrixLinearNs1918 p)))^[n + 1 + 1] q = 0 := fun n => by
    rw [polynomial_rings_eq_lem_230, polynomial_rings_eq_lem_230, hq]
    exact Function.iterate_fixed (map_zero _) n
  have h2 := h (p - 2)
  rwa [show p - 2 + 1 + 1 = p by omega] at h2

theorem polynomial_rings_eq_lem_2452 : (((p - 1).factorial : ℕ) : MatrixLinearNs1918 p) = -1 := by
  have hK : (((p - 1).factorial : ℕ) : CoreArithmeticNs2718 p) = -1 := by
    rw [← map_natCast (algebraMap (ZMod p) (CoreArithmeticNs2718 p)), ZMod.wilsons_lemma, map_neg, map_one]
  have hC : (((p - 1).factorial : ℕ) : MatrixLinearNs1918 p) = C (((p - 1).factorial : ℕ) : CoreArithmeticNs2718 p) := by simp
  rw [hC, hK, map_neg, map_one]

theorem polynomial_rings_eq_zero_lem_98 (k : ℕ) (hk : 0 < k) (hkp : k < p) (z : ArtinGaloisNs444 p) : p.choose k • z = 0 := by
  have h0 : ((p.choose k : ℕ) : CoreArithmeticNs2718 p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (CoreArithmeticNs2718 p)),
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ((Fact.out : p.Prime).dvd_choose_self hk.ne' hkp), map_zero]
  have h1 : ((p.choose k : ℕ) : ArtinGaloisNs444 p) = Polynomial.C (C ((p.choose k : ℕ) : CoreArithmeticNs2718 p)) := by simp
  rw [nsmul_eq_mul, h1, h0, map_zero, map_zero, zero_mul]

theorem polynomial_rings_eq_lem_6232 (x y : ArtinGaloisNs444 p) :
    (mvpolyPolyDerivDef_70 p b)^[p] (x + y) = (mvpolyPolyDerivDef_70 p b)^[p] x + (mvpolyPolyDerivDef_70 p b)^[p] y :=
  polynomial_rings_eq_lem_54 (mvpolyPolyDerivDef_70 p b) (poly_deriv_eq_lem_78 p b) p x y

theorem polynomial_rings_eq_lem_2520 (x y : ArtinGaloisNs444 p) :
    (mvpolyPolyDerivDef_70 p b)^[p] (x * y) = (mvpolyPolyDerivDef_70 p b)^[p] x * y + x * (mvpolyPolyDerivDef_70 p b)^[p] y :=
  polynomial_rings_eq_of_prime_lem_22 (mvpolyPolyDerivDef_70 p b) (poly_deriv_eq_lem_78 p b) (poly_deriv_eq_lem_98 p b) p Fact.out (polynomial_rings_eq_zero_lem_98 p) x y

theorem mvpoly_poly_eq_zero_lem_242 (q : MatrixLinearNs1918 p) : (mvpolyPolyDerivDef_70 p b)^[p] (Polynomial.C q) = 0 := by
  induction q using MvPolynomial.induction_on
  next a => rw [poly_deriv_eq_lem_24, deriv_eq_zero_lem_4 p _ (by simp), map_zero]
  next witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 h1 h2 => rw [map_add Polynomial.C witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182, polynomial_rings_eq_lem_6232, h1, h2, add_zero]
  next q i h =>
    rw [map_mul Polynomial.C q (X i), polynomial_rings_eq_lem_2520, h, poly_deriv_eq_lem_24,
      deriv_eq_zero_lem_4 p _ (deriv_eq_zero_lem_146 p i), map_zero, zero_mul, mul_zero, add_zero]

theorem poly_eq_lem_264 : (mvpolyPolyDerivDef_70 p b)^[p] Polynomial.X = Polynomial.C (C (b : CoreArithmeticNs2718 p) * X 1 ^ p) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := polynomial_rings_eq_lem_230 (mvpolyPolyDerivDef_70 p b) (p - 1) Polynomial.X
  rw [Nat.sub_add_cancel hp.le] at h
  have hc : pderiv 0 (-(C (b : CoreArithmeticNs2718 p) * X 1 ^ p) : MatrixLinearNs1918 p) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  rw [h, poly_deriv_eq_lem_102, ← Polynomial.C_neg, poly_deriv_eq_lem_24, ← neg_mul, deriv_eq_lem_170 p _ _ hc,
    deriv_eq_lem_348, polynomial_rings_eq_lem_2452, mul_neg_one, neg_neg]

theorem poly_deriv_eq_lem_8 (n : ℕ) : (mvpolyPolyDerivDef_70 p b)^[p] (Polynomial.X ^ n) =
    Polynomial.C (C (b : CoreArithmeticNs2718 p) * X 1 ^ p) * Polynomial.derivative (Polynomial.X ^ n : ArtinGaloisNs444 p) := by
  induction n with
  | zero => rw [pow_zero, Polynomial.derivative_one, mul_zero, ← Polynomial.C_1, mvpoly_poly_eq_zero_lem_242]
  | succ n ih =>
    rw [pow_succ, polynomial_rings_eq_lem_2520, ih, poly_eq_lem_264, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

end

end PolynomialRingsNs1418

theorem poly_deriv_eq_lem_40 : PolynomialRingsNs1418 := by
  intro p _ b f
  induction f using Polynomial.induction_on'
  next g h hg hh => rw [PolynomialRingsNs1418.polynomial_rings_eq_lem_6232, hg, hh, Polynomial.derivative_add, mul_add]
  next n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, PolynomialRingsNs1418.polynomial_rings_eq_lem_2520, PolynomialRingsNs1418.mvpoly_poly_eq_zero_lem_242,
      PolynomialRingsNs1418.poly_deriv_eq_lem_8, Polynomial.derivative_C_mul]
    ring

end Arithmetic2.Roth.WittSubspaceNs1056
