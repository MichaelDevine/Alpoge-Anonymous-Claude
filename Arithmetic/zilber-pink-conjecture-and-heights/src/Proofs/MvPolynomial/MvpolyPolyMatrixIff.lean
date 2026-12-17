import Mathlib
import Proofs.NumberField.NumberFieldMvpolyPoly21
import Proofs.Polynomial.PolyMatrixRingHom2

noncomputable section
namespace aux_sym_5167.D
open Polynomial

section Weight
variable {K : Type} [Field K]

theorem iff_of_mvpoly_lem_3 {σ : Type} (p : MvPolynomial σ K) (n : ℕ) :
    p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n : ℤ) ↔ p.IsHomogeneous n := by
  have hw : ∀ d : σ →₀ ℕ, Finsupp.weight (fun _ => (1 : ℤ)) d = (Finsupp.weight (1 : σ → ℕ) d : ℤ) := by
    intro d
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  constructor
  · intro h d hd
    exact_mod_cast (hw d).symm.trans (h hd)
  · intro h d hd
    rw [hw, h hd]

def AuxNs6381 (a : ℕ) (n : ℤ) (u : (AuxStruct153 K)[X]) : Prop :=
  ∀ i : ℕ, (u.coeff i).IsWeightedHomogeneous (fun _ => (1 : ℤ)) (n - a * i)

namespace AuxNs6381
variable {a : ℕ}

private theorem aux_iff_lem_47 (m : ℤ) (p : AuxStruct153 K) :
    p ∈ MvPolynomial.weightedHomogeneousSubmodule K (fun _ => (1 : ℤ)) m ↔
      p.IsWeightedHomogeneous (fun _ => (1 : ℤ)) m :=
  MvPolynomial.mem_weightedHomogeneousSubmodule K _ m p

theorem aux_sym_256 (n : ℤ) : AuxNs6381 a n (0 : (AuxStruct153 K)[X]) := by
  intro i d hd
  simp at hd

theorem mul {n m : ℤ} {u v : (AuxStruct153 K)[X]} (hu : AuxNs6381 a n u) (aux_sym_6589 : AuxNs6381 a m v) :
    AuxNs6381 a (n + m) (u * v) := by
  intro k
  rw [coeff_mul, ← aux_iff_lem_47]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hxk : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have he : n + m - a * (k : ℤ) = (n - a * (x.1 : ℤ)) + (m - a * (x.2 : ℤ)) := by
    rw [← hxk]; push_cast; ring
  rw [aux_iff_lem_47, he]
  exact (hu x.1).mul (aux_sym_6589 x.2)

theorem aux_sym_60 {n : ℤ} {u v : (AuxStruct153 K)[X]} (hu : AuxNs6381 a n u) (aux_sym_6589 : AuxNs6381 a n v) :
    AuxNs6381 a n (u - v) := by
  intro i
  rw [coeff_sub, ← aux_iff_lem_47]
  exact Submodule.sub_mem _ ((aux_iff_lem_47 _ _).2 (hu i)) ((aux_iff_lem_47 _ _).2 (aux_sym_6589 i))

theorem add {n : ℤ} {u v : (AuxStruct153 K)[X]} (hu : AuxNs6381 a n u) (aux_sym_6589 : AuxNs6381 a n v) :
    AuxNs6381 a n (u + v) := by
  intro i
  rw [coeff_add, ← aux_iff_lem_47]
  exact Submodule.add_mem _ ((aux_iff_lem_47 _ _).2 (hu i)) ((aux_iff_lem_47 _ _).2 (aux_sym_6589 i))

theorem aux_lem_139 (j : ℕ) : AuxNs6381 a (a * (j : ℤ)) (X ^ j : (AuxStruct153 K)[X]) := by
  intro i
  rw [coeff_X_pow]
  split_ifs with h
  · subst h
    rw [sub_self]
    simpa using MvPolynomial.isWeightedHomogeneous_C (fun _ : Fin 2 => (1 : ℤ)) (1 : K)
  · intro d hd
    simp at hd

theorem lt_of_poly_lem_8 {N : ℕ} {G : (AuxStruct153 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : AuxNs6381 a (a * (N : ℤ)) G) :
    ∀ (k : ℕ) (n : ℤ) (u : (AuxStruct153 K)[X]), u.natDegree = k → AuxNs6381 a n u →
      ∃ f r : (AuxStruct153 K)[X], AuxNs6381 a (n - a * (N : ℤ)) f ∧ AuxNs6381 a n r ∧ r.degree < G.degree ∧
        r + G * f = u := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro n u hk hu
  by_cases hb : u.degree < G.degree
  · exact ⟨0, u, aux_sym_256 _, hu, hb, by simp⟩
  rw [not_lt] at hb
  have h_step_35146 : N ≤ k := hN ▸ hk ▸ natDegree_le_natDegree hb
  have h_step_41509 : G ≠ 0 := hG.ne_zero
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [degree_zero, le_bot_iff, degree_eq_bot] at hb
    exact h_step_41509 hb
  have hlc : u.coeff k ≠ 0 := by
    rw [← hk]; exact leadingCoeff_ne_zero.mpr hu0
  set c : (AuxStruct153 K)[X] := C (u.coeff k) * X ^ (k - N) with h_step_47321
  have h_step_37944 : AuxNs6381 a (n - a * (N : ℤ)) c := by
    intro i
    rw [h_step_47321, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h
      have he : n - a * (N : ℤ) - a * ((k - N : ℕ) : ℤ) = n - a * (k : ℤ) := by
        rw [Nat.cast_sub h_step_35146]; ring
      rw [he]
      exact hu k
    · intro d hd
      simp at hd
  have aux_sym_4071 : AuxNs6381 a n (c * G) := by
    have := mul h_step_37944 hw
    rwa [sub_add_cancel] at this
  have h_step_9915 : AuxNs6381 a n (u - c * G) := aux_sym_60 hu aux_sym_4071
  by_cases hu' : u - c * G = 0
  · refine ⟨c, 0, h_step_37944, aux_sym_256 _, ?_, ?_⟩
    · rw [degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]; exact h_step_41509
    · linear_combination (-1 : (AuxStruct153 K)[X]) * hu'
  have aux_sym_8921 : (c * G).degree = u.degree := by
    rw [hG.degree_mul, h_step_47321, degree_C_mul_X_pow _ hlc, degree_eq_natDegree h_step_41509,
      degree_eq_natDegree hu0, hN, hk, ← Nat.cast_add, Nat.sub_add_cancel h_step_35146]
  have hlead : u.leadingCoeff = (c * G).leadingCoeff := by
    rw [leadingCoeff_mul_monic hG, h_step_47321, leadingCoeff_C_mul_X_pow, leadingCoeff, hk]
  have hlt : (u - c * G).degree < u.degree := degree_sub_lt_left aux_sym_8921.symm hu0 hlead
  have aux_sym_1276 : (u - c * G).natDegree < k := hk ▸ natDegree_lt_natDegree hu' hlt
  obtain ⟨f, r, hf, hr, hrd, he⟩ := ih _ aux_sym_1276 n (u - c * G) rfl h_step_9915
  refine ⟨f + c, r, add hf h_step_37944, hr, hrd, ?_⟩
  linear_combination he

theorem of_poly_lem_4 {N : ℕ} {n : ℤ} {G u : (AuxStruct153 K)[X]} (hG : G.Monic) (hN : G.natDegree = N)
    (hw : AuxNs6381 a (a * (N : ℤ)) G) (hu : AuxNs6381 a n u) : AuxNs6381 a n (u %ₘ G) := by
  obtain ⟨f, r, -, hr, hrd, he⟩ := lt_of_poly_lem_8 hG hN hw _ n u rfl hu
  rw [(div_modByMonic_unique f r hG ⟨he, hrd⟩).2]
  exact hr

end AuxNs6381

theorem AuxNs781.aux_lem_18738 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) : AuxNs6381 a (a * (N : ℤ)) G := by
  intro i
  by_cases hi : i ≤ N
  · have he : a * (N : ℤ) - a * (i : ℤ) = ((a * (N - i) : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hi]; ring
    rw [he, iff_of_mvpoly_lem_3]
    exact hG.hom i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    intro d hd
    simp at hd

theorem of_coeff_lem_3 {K : Type} [Field K] {a N w : ℕ} {G H : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G)
    (hH : ∀ i, (H.coeff i).IsHomogeneous (w - a * i)) (h_step_47210 : ∀ i, w < a * i → H.coeff i = 0) :
    (aux_sym_81 G H).IsHomogeneous (N * w) := by
  have h_step_9457 : AuxNs6381 a (w : ℤ) H := by
    intro i
    by_cases hi : a * i ≤ w
    · have he : (w : ℤ) - a * (i : ℤ) = ((w - a * i : ℕ) : ℤ) := by
        rw [Nat.cast_sub hi, Nat.cast_mul]
      rw [he, iff_of_mvpoly_lem_3]
      exact hH i
    · rw [h_step_47210 i (by omega)]
      intro d hd
      simp at hd
  have h_step_4985 := hG.aux_lem_18738
  set b := (AdjoinRoot.powerBasis' hG.monic).basis with hb
  have hdim : (AdjoinRoot.powerBasis' hG.monic).dim = N := by
    rw [AdjoinRoot.powerBasis'_dim, hG.deg]
  have hentry : ∀ i j : Fin (AdjoinRoot.powerBasis' hG.monic).dim,
      (Algebra.leftMulMatrix b (AdjoinRoot.mk G H) i j).IsWeightedHomogeneous (fun _ => (1 : ℤ))
        ((w : ℤ) + a * (j : ℕ) - a * (i : ℕ)) := by
    intro i j
    rw [hb, coeff_of_poly_lem_7]
    exact (AuxNs6381.of_poly_lem_4 hG.monic hG.deg h_step_4985 (h_step_9457.mul (AuxNs6381.aux_lem_139 (j : ℕ)))) i
  rw [← iff_of_mvpoly_lem_3, aux_sym_81, Algebra.norm_eq_matrix_det b, Matrix.det_apply',
    ← AuxNs6381.aux_iff_lem_47]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [AuxNs6381.aux_iff_lem_47, ← zero_add ((N * w : ℕ) : ℤ)]
  refine MvPolynomial.IsWeightedHomogeneous.mul ?_ ?_
  · rw [← map_intCast (MvPolynomial.C : K →+* AuxStruct153 K)]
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

end aux_sym_5167.D
