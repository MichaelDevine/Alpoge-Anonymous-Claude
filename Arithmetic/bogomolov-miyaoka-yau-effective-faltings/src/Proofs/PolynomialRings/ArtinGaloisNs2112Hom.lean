import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace PolynomialRingsNs1296

open MvPolynomial

def hom {n : ℕ} {L : Type} [Field L] (P : MvPolynomial (Fin n) L) (b : Fin n) (e : ℕ) :
    MvPolynomial (Fin n) L :=
  ∑ m ∈ P.support, monomial m (P.coeff m) * X b ^ (e - m.degree)

theorem artin_galois_prop_of_mvpoly_poly_lem_444 {n : ℕ} {L : Type} [Field L] (P : MvPolynomial (Fin n) L)
    (b : Fin n) (e : ℕ) (he : ∀ m ∈ P.support, m.degree ≤ e) :
    (hom P b e).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have h := (isHomogeneous_monomial (P.coeff m) (rfl : m.degree = m.degree)).mul
    ((isHomogeneous_X L b).pow (e - m.degree))
  have matrix_linear_eq_zero_lem_1192 := he m hm
  convert h using 1
  omega

theorem polynomial_rings_prop_of_mvpoly_poly_lem_830 {n : ℕ} {L S : Type} [Field L] [Field S] [Algebra L S]
    (P : MvPolynomial (Fin n) L) (b : Fin n) (e : ℕ) (he : ∀ m ∈ P.support, m.degree ≤ e)
    (z : Fin n → S) (hz : z b ≠ 0) :
    aeval z (hom P b e) = z b ^ e * aeval (fun a => z a / z b) P := by
  conv_rhs => rw [P.as_sum]
  simp only [hom, map_sum, Finset.mul_sum, map_mul, map_pow, aeval_X, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : z b ^ e = z b ^ m.degree * z b ^ (e - m.degree) := by
    rw [← pow_add, Nat.add_sub_cancel' (he m hm)]
  have hp : (m.prod fun i k => (z i / z b) ^ k) * z b ^ m.degree = m.prod fun i k => z i ^ k := by
    simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_apply]
    field_simp
  rw [hd, ← hp]
  ring

end PolynomialRingsNs1296

theorem PolynomialRingsNs1296 : IsPolynomialRingsExistsPred88 := by
  intro L K _ _ _ X y b P hy hb hP
  classical
  have he : ∀ m ∈ P.support, m.degree ≤ P.totalDegree := fun m hm =>
    MvPolynomial.le_totalDegree hm
  have hG := hy.2 (PolynomialRingsNs1296.hom P b P.totalDegree) P.totalDegree
    (PolynomialRingsNs1296.artin_galois_prop_of_mvpoly_poly_lem_444 P b _ he)
    (by rw [PolynomialRingsNs1296.polynomial_rings_prop_of_mvpoly_poly_lem_830 P b _ he X.x (X.x_ne b), hP, mul_zero])
  rw [PolynomialRingsNs1296.polynomial_rings_prop_of_mvpoly_poly_lem_830 P b _ he y hb] at hG
  exact (mul_eq_zero.mp hG).resolve_left (pow_ne_zero _ hb)

end Arithmetic2.ArtinGaloisNs2112
