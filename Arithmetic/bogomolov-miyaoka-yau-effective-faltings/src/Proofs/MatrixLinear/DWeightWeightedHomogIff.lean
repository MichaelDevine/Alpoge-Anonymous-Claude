import Mathlib
import Proofs.PolynomialRings.DDefsArtinGaloisNs1316
import Proofs.MatrixLinear.DMatrixCoeffEq

noncomputable section
namespace Arithmetic2.D
open Polynomial

section Weight
variable {K : Type} [Field K]

theorem weighted_homog_iff_of_mvpoly_poly_lem_2 {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n : ℤ) ↔ p.IsHomogeneous n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

def MatrixLinearWeightNs (a : ℕ) (n : ℤ) (u : (ArtinGaloisNs1316 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace MatrixLinearWeightNs
variable {a : ℕ}

private theorem mvpoly_poly_weighted_homog_iff_lem (m : ℤ) (p : ArtinGaloisNs1316 K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem mvpoly_poly_eq_lem_20 (n : ℤ) : MatrixLinearWeightNs a n (0 : (ArtinGaloisNs1316 K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (ArtinGaloisNs1316 K)[X]} (hu : MatrixLinearWeightNs a n u) (core_arithmetic_eq_lem_15176 : MatrixLinearWeightNs a m v) :
    MatrixLinearWeightNs a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← mvpoly_poly_weighted_homog_iff_lem]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [mvpoly_poly_weighted_homog_iff_lem, he]
  exact (hu x.1).mul (core_arithmetic_eq_lem_15176 x.2)

theorem core_arithmetic_prop_lem_12 {n : ℤ} {u v : (ArtinGaloisNs1316 K)[X]} (hu : MatrixLinearWeightNs a n u) (core_arithmetic_eq_lem_15176 : MatrixLinearWeightNs a n v) :
    MatrixLinearWeightNs a n (u - v) := by
  intro i
  rw [coeff_sub, ← mvpoly_poly_weighted_homog_iff_lem]
  exact Submodule.sub_mem _ ((mvpoly_poly_weighted_homog_iff_lem _ _).2 (hu i)) ((mvpoly_poly_weighted_homog_iff_lem _ _).2 (core_arithmetic_eq_lem_15176 i))

theorem add {n : ℤ} {u v : (ArtinGaloisNs1316 K)[X]} (hu : MatrixLinearWeightNs a n u) (core_arithmetic_eq_lem_15176 : MatrixLinearWeightNs a n v) :
    MatrixLinearWeightNs a n (u + v) := by
  intro i
  rw [coeff_add, ← mvpoly_poly_weighted_homog_iff_lem]
  exact Submodule.add_mem _ ((mvpoly_poly_weighted_homog_iff_lem _ _).2 (hu i)) ((mvpoly_poly_weighted_homog_iff_lem _ _).2 (core_arithmetic_eq_lem_15176 i))

theorem mvpoly_poly_coeff_exists_lem (j : ℕ) : MatrixLinearWeightNs a (a * (j : ℤ)) (X ^ j : (ArtinGaloisNs1316 K)[X]) := by
  intro i
  rw [coeff_X_pow]
  split_ifs with h
  · subst h
    rw [sub_self]
    simpa using MvPolynomial.isWeightedHomogeneous_C (fun _ : Fin 2 => (1 : ℤ)) (1 : K)
  · intro d hd
    simp at hd

theorem deg_lt_of_nat_deg_lem_6 {N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : MatrixLinearWeightNs a (a * (N : ℤ)) G) :
    ∀ (k : ℕ) (n : ℤ) (u : (ArtinGaloisNs1316 K)[X]), u.natDegree = k → MatrixLinearWeightNs a n u →
      ∃ f r : (ArtinGaloisNs1316 K)[X], MatrixLinearWeightNs a (n - a * (N : ℤ)) f ∧ MatrixLinearWeightNs a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, mvpoly_poly_eq_lem_20 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_le_hyp_9864 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h_ne_zero_hyp_1506 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h_ne_zero_hyp_1506 hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set c : (ArtinGaloisNs1316 K)[X] := C (u.coeff k) * X ^ (k - N) with h_step_hyp_53444
  have h_step_hyp_42952 : MatrixLinearWeightNs a (n - a * (N : ℤ)) c := by
    intro i
    rw [h_step_hyp_53444, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      have he : n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * (k : ℤ) := by
        rw [Nat.cast_sub h_le_hyp_9864]; ring
      rw [he]
      exact hu k
    · intro d hd
      simp at hd
  have polyCoeffSumDef_2 : MatrixLinearWeightNs a n (c * G) := by
    have := mul h_step_hyp_42952 hw
    rwa [sub_add_cancel] at this
  have h_step_hyp_11280 : MatrixLinearWeightNs a n (u - c * G) := core_arithmetic_prop_lem_12 hu polyCoeffSumDef_2
  by_cases hu' : u - c * G = 0
  · refine ⟨c, 0, h_step_hyp_42952, mvpoly_poly_eq_lem_20 _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact h_ne_zero_hyp_1506
    · linear_combination (-1 : (ArtinGaloisNs1316 K)[X]) * hu'
  have IsPolyCoeffNatDegLePred6 : (c * G).degree = u.degree := by
    rw [hG.degree_mul, h_step_hyp_53444, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_ne_zero_hyp_1506,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_le_hyp_9864]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_step_hyp_53444, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).degree < u.degree := degree_sub_lt_left IsPolyCoeffNatDegLePred6.symm hu0 hlead
  have log_height_abs_le_lem : (u - c * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ log_height_abs_le_lem n (u - c * G) rfl h_step_hyp_11280
  refine ⟨f + c, r, add hf h_step_hyp_42952, hr, hrd, ?_⟩
  linear_combination he

theorem matrix_linear_prop_of_nat_deg_lem {N : ℕ} {n : ℤ} {G u : (ArtinGaloisNs1316 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : MatrixLinearWeightNs a (a * (N : ℤ)) G) (hu : MatrixLinearWeightNs a n u) : MatrixLinearWeightNs a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := deg_lt_of_nat_deg_lem_6 hG hN hw _ n u rfl hu
  rw [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]
  exact hr

end MatrixLinearWeightNs

theorem PolynomialRingsNs232.matrix_linear_le_lem_1390 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) : MatrixLinearWeightNs a (a * (N : ℤ)) G := by
  intro i
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hi]; ring
    rw [he, weighted_homog_iff_of_mvpoly_poly_lem_2]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    intro d hd
    simp at hd

theorem matrix_linear_prop_of_coeff_lem_6 {K : Type} [Field K] {a N w : ℕ} {G H : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (h_lt_hyp_1960 : ∀ i, w < a * i → H.coeff i = 0) :
    (tensor_liouville_le_lem_2 G H).IsHomogeneous (N * w) := by
  have h_step_hyp_10776 : MatrixLinearWeightNs a (w : ℤ) H := by
    intro i
    by_cases hi : a * i ≤ w
    · have he : (w : ℤ) - a * (i : ℤ) = ((w - a * i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hi, Nat.cast_mul]
      rw [he, weighted_homog_iff_of_mvpoly_poly_lem_2]
      exact hH i
    · rw [h_lt_hyp_1960 i (by omega)]
      intro d hd
      simp at hd
  have h_eq_hyp_838 := hG.matrix_linear_le_lem_1390
  set b := (AdjoinRoot.powerBasis' hG.monic).basis with hb
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  have hentry : ∀ i j : Fin (AdjoinRoot.powerBasis' hG.monic).dim,
      (Algebra.leftMulMatrix b (AdjoinRoot.mk G H) i j).IsWeightedHomogeneous (fun _ => (1 : ℤ))
        ((w : ℤ) + a * (j : ℕ) - a * (i : ℕ)) := by
    intro i j
    rw [hb, matrix_coeff_eq_lem_14]
    exact (MatrixLinearWeightNs.matrix_linear_prop_of_nat_deg_lem hG.monic hG.deg h_eq_hyp_838 (h_step_hyp_10776.mul (MatrixLinearWeightNs.mvpoly_poly_coeff_exists_lem (j : ℕ)))) i
  rw [← weighted_homog_iff_of_mvpoly_poly_lem_2, tensor_liouville_le_lem_2, Algebra.norm_eq_matrix_det b, Matrix.det_apply',
    ← MatrixLinearWeightNs.mvpoly_poly_weighted_homog_iff_lem]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [MatrixLinearWeightNs.mvpoly_poly_weighted_homog_iff_lem, ← zero_add ((N * w : ℕ) : ℤ)]
  refine MvPolynomial.IsWeightedHomogeneous.mul ?_ ?_
  · rw [← map_intCast (MvPolynomial.C : K →+* ArtinGaloisNs1316 K)]
    exact MvPolynomial.isWeightedHomogeneous_C _ _
  · have hsum : ∑ i, ((w : ℤ) + a * ((i : Fin (AdjoinRoot.powerBasis' hG.monic).dim) : ℕ) - a * ((σ i : Fin _) : ℕ))
        = ((N * w : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Equiv.sum_comp σ (fun i : Fin (AdjoinRoot.powerBasis' hG.monic).dim => (a : ℤ) * ((i : ℕ) : ℤ)),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim]
      push_cast; ring
    rw [← hsum]
    exact MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ => hentry (σ i) i

end Weight

end Arithmetic2.D
