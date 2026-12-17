module
public import Proofs.MvPolynomial.MvpolyMatrixDet88

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5786

open MvPolynomial Module Fintype

variable {κ σ L : Type} [Fintype κ] [Field L]

def mvpolyRingHomSumDef (φ : MvPolynomial κ ℚ →+* L) (v : κ → L) (p : MvPolynomial κ ℚ) : L :=
  ∑ j, φ (pderiv j p) * v j

variable (φ : MvPolynomial κ ℚ →+* L) (v : κ → L)

theorem eq_of_mvpoly_lem_4 (p r : MvPolynomial κ ℚ) :
    mvpolyRingHomSumDef φ v (p + r) = mvpolyRingHomSumDef φ v p + mvpolyRingHomSumDef φ v r := by
  simp only [mvpolyRingHomSumDef, map_add, add_mul, Finset.sum_add_distrib]

theorem eq_of_mvpoly_lem_128 (p r : MvPolynomial κ ℚ) :
    mvpolyRingHomSumDef φ v (p - r) = mvpolyRingHomSumDef φ v p - mvpolyRingHomSumDef φ v r := by
  simp only [mvpolyRingHomSumDef, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem eq_of_mvpoly_lem_108 (p r : MvPolynomial κ ℚ) :
    mvpolyRingHomSumDef φ v (p * r) = φ p * mvpolyRingHomSumDef φ v r + φ r * mvpolyRingHomSumDef φ v p := by
  simp only [mvpolyRingHomSumDef, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem aux_eq_zero_lem_413 (c : ℚ) : mvpolyRingHomSumDef φ v (C c) = 0 := by
  simp [mvpolyRingHomSumDef]

theorem aux_eq_zero_lem_1950 : mvpolyRingHomSumDef φ v 1 = 0 := by
  simp [mvpolyRingHomSumDef]

theorem aux_eq_lem_2006 [DecidableEq κ] (k : κ) : mvpolyRingHomSumDef φ v (X k) = v k := by
  rw [mvpolyRingHomSumDef, Finset.sum_eq_single k]
  · simp [pderiv_X_self]
  · intro j _ hj
    simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
  · simp

theorem eq_of_mvpoly_lem_224 (p : MvPolynomial κ ℚ) (n : ℕ) :
    mvpolyRingHomSumDef φ v (p ^ n) = n * φ p ^ (n - 1) * mvpolyRingHomSumDef φ v p := by
  induction n with
  | zero => simp [aux_eq_zero_lem_1950]
  | succ n ih =>
    rw [pow_succ, eq_of_mvpoly_lem_108, ih]
    rcases n with _ | n
    · simp
    · simp only [map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem eq_zero_of_mvpoly_ideal_lem_4 {q : Ideal (MvPolynomial κ ℚ)} (hφ : ∀ x, φ x = 0 ↔ x ∈ q)
    (s : Set (MvPolynomial κ ℚ)) (hs : ∀ g ∈ s, mvpolyRingHomSumDef φ v g = 0) (hsq : Ideal.span s ≤ q)
    {a : MvPolynomial κ ℚ} (ha : a ∈ Ideal.span s) : mvpolyRingHomSumDef φ v a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp [mvpolyRingHomSumDef]
  | add x y _ _ hx hy => rw [eq_of_mvpoly_lem_4, hx, hy, add_zero]
  | smul c x hxm hx =>
    rw [smul_eq_mul, eq_of_mvpoly_lem_108, hx, (hφ x).2 (hsq hxm)]
    ring

theorem mvpoly_sum_eq_lem_12 [Fintype σ] [DecidableEq σ] [DecidableEq κ] (t : σ → κ) (g : MvPolynomial σ ℚ) :
    mvpolyRingHomSumDef φ v (rename t g) = ∑ j, φ (rename t (pderiv j g)) * v (t j) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [aux_eq_zero_lem_413]
  | add p r hp hr =>
    simp only [map_add, eq_of_mvpoly_lem_4, hp, hr, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, rename_X, eq_of_mvpoly_lem_108, aux_eq_lem_2006, hp]
    have h1 : ∑ j, φ (rename t p) * φ (rename t (pderiv j (X i))) * v (t j) = φ (rename t p) * v (t i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj])
        (by simp)]
      simp
    rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      rename_X]
    ring

theorem eval_eq_of_poly_ring_hom_lem_9 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ρ : A →+* B) (ψ : B →+* C)
    (G : Polynomial A) (x : B) : ψ ((G.map ρ).eval x) = (G.map (ψ.comp ρ)).eval (ψ x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem eval_eq_of_mvpoly_poly_lem_2 (ρ : MvPolynomial σ ℚ →+* MvPolynomial κ ℚ)
    (hρ : ∀ g, mvpolyRingHomSumDef φ v (ρ g) = 0) (x : MvPolynomial κ ℚ) (G : Polynomial (MvPolynomial σ ℚ)) :
    mvpolyRingHomSumDef φ v ((G.map ρ).eval x) = φ ((G.map ρ).derivative.eval x) * mvpolyRingHomSumDef φ v x := by
  induction G using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.derivative_add, eq_of_mvpoly_lem_4, hp, hr,
      map_add, add_mul]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      eq_of_mvpoly_lem_108, eq_of_mvpoly_lem_224, hρ, map_mul, map_pow, map_natCast]
    ring

theorem aux_lem_14107 {A : Type} [CommRing A] [CharZero L] (ψ : A →+* L) (x : L) (G : Polynomial A)
    (hG : G.map ψ ≠ 0) (hx : (G.map ψ).eval x = 0) :
    ∃ H : Polynomial A, (H.map ψ).eval x = 0 ∧ (H.derivative.map ψ).eval x ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, (G.map ψ).natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing G with
  | _ d ih =>
    by_cases h0 : (G.derivative.map ψ).eval x = 0
    · have aux_sym_8921 : (G.map ψ).natDegree ≠ 0 := by
        intro h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hx
        apply hG
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hx, map_zero]
      have aux_sym_8036 : G.derivative.map ψ ≠ 0 := by
        rw [← Polynomial.derivative_map]
        exact fun h => aux_sym_8921 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (G.derivative.map ψ).natDegree < d := by
        rw [← Polynomial.derivative_map, ← hd]
        exact Polynomial.natDegree_derivative_lt aux_sym_8921
      exact ih _ hlt G.derivative aux_sym_8036 h0 rfl
    · exact ⟨G, hx, h0⟩

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5786
