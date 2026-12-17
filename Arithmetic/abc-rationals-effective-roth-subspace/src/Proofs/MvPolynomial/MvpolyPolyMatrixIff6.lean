import Proofs.Polynomial.PolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMvpolyPoly21

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial aux_sym_5167.D

section Weight
variable {K : Type} [Field K]

private theorem iff_of_mvpoly_lem_3 {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) n ↔ p.IsHomogeneous n := by
  have hw (d : σ →₀ ℕ) :
      Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · exact_mod_cast (hw d).symm.trans (h hd)
  · rw [hw, h hd]

def AuxNs6381 (a : ℕ) (n : ℤ) (u : (AuxStruct153 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace AuxNs6381
variable {a : ℕ}

theorem aux_sym_256 (n : ℤ) : AuxNs6381 a n (0 : (AuxStruct153 K)[X]) := fun i => by
  rw [coeff_zero]
  exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem mul {n m : ℤ} {u v : (AuxStruct153 K)[X]} (hu : AuxNs6381 a n u) (aux_sym_6589 : AuxNs6381 a m v) :
    AuxNs6381 a (n + m) (u * v) := fun k => by
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun x hx => ?_
  convert (hu x.1).mul (aux_sym_6589 x.2) using 1
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  push_cast
  ring

theorem aux_sym_60 {n : ℤ} {u v : (AuxStruct153 K)[X]} (hu : AuxNs6381 a n u) (aux_sym_6589 : AuxNs6381 a n v) :
    AuxNs6381 a n (u - v) := fun i => by
  rw [coeff_sub]
  exact (hu i).sub (aux_sym_6589 i)

theorem add {n : ℤ} {u v : (AuxStruct153 K)[X]} (hu : AuxNs6381 a n u) (aux_sym_6589 : AuxNs6381 a n v) :
    AuxNs6381 a n (u + v) := fun i => by
  rw [coeff_add]
  exact (hu i).add (aux_sym_6589 i)

theorem aux_lem_139 (j : ℕ) : AuxNs6381 a (a * (j : ℤ)) (X ^ j : (AuxStruct153 K)[X]) := fun i => by
  rw [coeff_X_pow]
  split_ifs with h
  · rw [h, sub_self]
    exact MvPolynomial.isWeightedHomogeneous_one K _
  · exact MvPolynomial.isWeightedHomogeneous_zero K _ _

private theorem lt_of_poly_lem_8 {N : ℕ} {n : ℤ} {G u : (AuxStruct153 K)[X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hw : AuxNs6381 a (a * (N : ℤ)) G) (hu : AuxNs6381 a n u) :
    ∃ f r : (AuxStruct153 K)[X], AuxNs6381 a (n - a * (N : ℤ)) f ∧ AuxNs6381 a n r ∧
      r.degree < G.degree ∧ r + G * f = u := by
  obtain ⟨k, hk⟩ : ∃ k, u.natDegree = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing u with
  | _ k ih =>
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, aux_sym_256 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_step_35146 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h_step_41509 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h_step_41509 hb
  have hlc : u.coeff k ≠ 0 := hk ▸ leadingCoeff_ne_zero.mpr hu0
  set c : (AuxStruct153 K)[X] := C (u.coeff k) * X ^ (k - N) with hc
  have h_step_37944 : AuxNs6381 a (n - a * (N : ℤ)) c := fun i => by
    rw [hc, coeff_C_mul_X_pow]
    split_ifs with h
    · rw [h, show n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * k by
        rw [Nat.cast_sub h_step_35146]; ring]
      exact hu k
    · exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have h_step_12352 : AuxNs6381 a n (u - c * G) := hu.aux_sym_60 (by simpa using h_step_37944.mul hw)
  by_cases hu' : u - c * G = 0
  · exact ⟨c, 0, h_step_37944, aux_sym_256 _, by simpa [bot_lt_iff_ne_bot] using h_step_41509,
      by linear_combination -hu'⟩
  have aux_sym_8921 : (c * G).degree = u.degree := by
    rw [hG.degree_mul, hc, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_step_41509,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_step_35146]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, hc, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).natDegree < k :=
    hk ▸ natDegree_lt_natDegree hu' (degree_sub_lt_left aux_sym_8921.symm hu0 hlead)
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ hlt h_step_12352 rfl
  exact ⟨f + c, r, hf.add h_step_37944, hr, hrd, by linear_combination he⟩

theorem of_poly_lem_4 {N : ℕ} {n : ℤ} {G u : (AuxStruct153 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : AuxNs6381 a (a * (N : ℤ)) G) (hu : AuxNs6381 a n u) : AuxNs6381 a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := lt_of_poly_lem_8 hG hN hw hu
  rwa [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]

end AuxNs6381

theorem MvpolyPolyNs76.aux_lem_18738 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) :
    AuxNs6381 a (a * (N : ℤ)) G := fun i => by
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi]
      ring
    rw [he, iff_of_mvpoly_lem_3]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    exact MvPolynomial.isWeightedHomogeneous_zero K _ _

theorem of_coeff_lem_15 {a N w : ℕ} {G H : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (h_step_47210 : ∀ i, w < a * i → H.coeff i = 0) :
    (aux_sym_81 G H).IsHomogeneous (N * w) := by
  have h_step_9457 : AuxNs6381 a (w : ℤ) H := fun i => by
    by_cases hi : a * i ≤ w
    · rw [← Nat.cast_mul, ← Nat.cast_sub hi, iff_of_mvpoly_lem_3]
      exact hH i
    · rw [h_step_47210 i (by omega)]
      exact MvPolynomial.isWeightedHomogeneous_zero K _ _
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  rw [← iff_of_mvpoly_lem_3, aux_sym_81,
    Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hG.monic).basis, Matrix.det_apply']
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [← map_intCast (MvPolynomial.C : K →+* AuxStruct153 K)]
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
  rw [coeff_of_poly_lem_7]
  exact AuxNs6381.of_poly_lem_4 hG.monic hG.deg (MvpolyPolyNs76.aux_lem_18738 hG)
    (h_step_9457.mul (AuxNs6381.aux_lem_139 i)) (σ i)

end Weight

end aux_sym_4781.AuxNs6255
