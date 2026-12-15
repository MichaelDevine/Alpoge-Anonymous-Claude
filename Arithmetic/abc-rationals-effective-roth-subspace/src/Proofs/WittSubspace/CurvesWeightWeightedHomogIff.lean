import Proofs.MatrixLinear.ExplicitBoundsMatrixCoeffEq
import Proofs.PolynomialRings.DDefsArtinGaloisNs1316

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial Arithmetic2.D

section Weight
variable {K : Type} [Field K]

private theorem weighted_homog_iff_of_mvpoly_poly_lem_2 {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ↔ p.IsHomogeneous n := by
  have hw (d : σ →₀ ℕ) :
      Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

def MatrixLinearWeightNs (a : ℕ) (n : ℤ) (u : (ArtinGaloisNs1316 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace MatrixLinearWeightNs
variable {a : ℕ}

theorem mvpoly_poly_eq_lem_20 (n : ℤ) : MatrixLinearWeightNs a n (0 : (ArtinGaloisNs1316 K)[X]) := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem mul {n m : ℤ} {u v : (ArtinGaloisNs1316 K)[X]} (hu : MatrixLinearWeightNs a n u) (core_arithmetic_eq_lem_15176 : MatrixLinearWeightNs a m v) :
    MatrixLinearWeightNs a (n + m) (u * v) := fun k => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  convert (hu x.1).mul (core_arithmetic_eq_lem_15176 x.2) using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  push_cast
  ring

theorem core_arithmetic_prop_lem_12 {n : ℤ} {u v : (ArtinGaloisNs1316 K)[X]} (hu : MatrixLinearWeightNs a n u) (core_arithmetic_eq_lem_15176 : MatrixLinearWeightNs a n v) :
    MatrixLinearWeightNs a n (u - v) := fun i => by
  rw [coeff_sub]
  exact (hu i).sub (core_arithmetic_eq_lem_15176 i)

theorem add {n : ℤ} {u v : (ArtinGaloisNs1316 K)[X]} (hu : MatrixLinearWeightNs a n u) (core_arithmetic_eq_lem_15176 : MatrixLinearWeightNs a n v) :
    MatrixLinearWeightNs a n (u + v) := fun i => by
  rw [coeff_add]
  exact (hu i).add (core_arithmetic_eq_lem_15176 i)

theorem mvpoly_poly_coeff_exists_lem (j : ℕ) : MatrixLinearWeightNs a (a * (j : ℤ)) (X ^ j : (ArtinGaloisNs1316 K)[X]) := fun i => by
  rw [coeff_X_pow]
  split_ifs with h
  · rw [h, sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one K _
  · exact MvPolynomial.isWeightedHomogeneous_zero K _ _

private theorem deg_lt_of_nat_deg_lem_6 {N : ℕ} {n : ℤ} {G u : (ArtinGaloisNs1316 K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : MatrixLinearWeightNs a (a * (N : ℤ)) G) (hu : MatrixLinearWeightNs a n u) :
    ∃ f r : (ArtinGaloisNs1316 K)[X], MatrixLinearWeightNs a (n - a * (N : ℤ)) f ∧ MatrixLinearWeightNs a n r ∧
      r.degree < G.degree ∧ r + G * f = u := by
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, mvpoly_poly_eq_lem_20 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_le_hyp_9864 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h_ne_zero_hyp_1506 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h_ne_zero_hyp_1506 hb
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set c : (ArtinGaloisNs1316 K)[X] := C (u.coeff k) * X ^ (k - N) with hc
  have h_step_hyp_42952 : MatrixLinearWeightNs a (n - a * (N : ℤ)) c := fun i => by
    rw [hc, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, show n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * k by
        rw [Nat.cast_sub h_le_hyp_9864]; ring]
      exact hu k
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have h_prod_mem_hyp_4 : MatrixLinearWeightNs a n (u - c * G) := hu.core_arithmetic_prop_lem_12 (by simpa using h_step_hyp_42952.mul hw)
  by_cases hu' : u - c * G = 0
  · exact ⟨c, 0, h_step_hyp_42952, mvpoly_poly_eq_lem_20 _, by simpa [bot_lt_iff_ne_bot] using h_ne_zero_hyp_1506,
      by linear_combination -hu'⟩
  have IsPolyCoeffNatDegLePred6 : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hc, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_ne_zero_hyp_1506,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_le_hyp_9864]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hc, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).natDegree < k :=
    hk ▸ natDegree_lt_natDegree hu' (degree_sub_lt_left IsPolyCoeffNatDegLePred6.symm hu0 hlead)
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hlt h_prod_mem_hyp_4 rfl
  exact ⟨f + c, r, hf.add h_step_hyp_42952, hr, hrd, by linear_combination he⟩

theorem matrix_linear_prop_of_nat_deg_lem {N : ℕ} {n : ℤ} {G u : (ArtinGaloisNs1316 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : MatrixLinearWeightNs a (a * (N : ℤ)) G) (hu : MatrixLinearWeightNs a n u) : MatrixLinearWeightNs a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := deg_lt_of_nat_deg_lem_6 hG hN hw hu
  rwa [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]

end MatrixLinearWeightNs

theorem WittSubspaceWeightNs8.matrix_linear_le_lem_1390 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    MatrixLinearWeightNs a (a * (N : ℤ)) G := fun i => by
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi]
      ring
    rw [he, weighted_homog_iff_of_mvpoly_poly_lem_2]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem witt_subspace_prop_of_coeff_lem_10 {a N w : ℕ} {G H : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (h_lt_hyp_1960 : ∀ i, w < a * i → H.coeff i = 0) :
    (tensor_liouville_le_lem_2 G H).IsHomogeneous (N * w) := by
  have h_step_hyp_10776 : MatrixLinearWeightNs a (w : ℤ) H := fun i => by
    by_cases hi : a * i ≤ w
    · rw [← Nat.cast_mul, ← Nat.cast_sub hi, weighted_homog_iff_of_mvpoly_poly_lem_2]
      exact hH i
    · rw [h_lt_hyp_1960 i (by omega)]
      exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  rw [← weighted_homog_iff_of_mvpoly_poly_lem_2, tensor_liouville_le_lem_2,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG.monic).basis, Matrix.det_apply']
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C : K →+* ArtinGaloisNs1316 K)]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) -
      a * ((σ i : Fin _) : ℕ)) = ((N * w : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * (i : ℕ)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
    push_cast
    ring
  rw [← hsum]
  refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => ?_
  rw [matrix_coeff_eq_lem_14]
  exact MatrixLinearWeightNs.matrix_linear_prop_of_nat_deg_lem hG.monic hG.deg (WittSubspaceWeightNs8.matrix_linear_le_lem_1390 hG)
    (h_step_hyp_10776.mul (MatrixLinearWeightNs.mvpoly_poly_coeff_exists_lem i)) (σ i)

end Weight

end ExplicitBounds.Curves
