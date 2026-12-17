module
public import Proofs.MvPolynomial.MvpolyPolyIdeal41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.AuxStruct209
open Polynomial

namespace AuxNs2147

lemma mvpoly_coeff_eq_of_poly_lem_2 (G : ℚ[X][X]) : auxDef_14113 G = ∑ i ∈ G.support, ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i := by
  unfold auxDef_14113
  rw [eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]

lemma mvpoly_le_lem_163 (c : ℚ) (i j : ℕ) :
    (MvPolynomial.C c * MvPolynomial.X 0 ^ j * MvPolynomial.X (1 : Fin 2) ^ i).totalDegree ≤ i + j := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, MvPolynomial.totalDegree_X_pow]
  omega

end AuxNs2147

open AuxNs2147 in
theorem aux_sym_4980 : AuxNs2147 := by
  intro G r hG
  rw [mvpoly_coeff_eq_of_poly_lem_2]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (mvpoly_le_lem_163 _ i j).trans ?_
  by_contra h
  exact (mem_support_iff.mp hj) (hG i j (not_le.mp h))

end aux_sym_5167.AuxNs6785.AuxStruct209
