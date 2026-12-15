module
public import Proofs.PolynomialRings.CoreArithmeticNs2430MvpolyPolyNat

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
open Polynomial

namespace PolynomialRingsNs682

lemma mvpoly_poly_supp_mem_lem_12 (G : ℚ[X][X]) : zmodDef_404 G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i := by
  unfold zmodDef_404
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]

lemma mvpoly_poly_tot_deg_le_lem_114 (c : ℚ) (i j : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ j * MvPolynomial.X (1 : Fin 2) ^ i).totalDegree ≤ i + j := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  omega

end PolynomialRingsNs682

open PolynomialRingsNs682 in
theorem mvpoly_poly_supp_eq_lem_8 : PolynomialRingsNs682 := by
  intro G r hG
  rw [mvpoly_poly_supp_mem_lem_12]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (mvpoly_poly_tot_deg_le_lem_114 _ i j).trans ?_
  by_contra h
  exact (mem_support_iff.mp hj) (hG i j (not_le.mp h))

end Arithmetic2.TorusFourierNs28.CoreArithmeticNs2430
