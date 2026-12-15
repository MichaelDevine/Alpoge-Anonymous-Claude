module
public import Proofs.MatrixLinear.MatrixLinearNs2424MvpolyPolyIdeal

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2424

open MvPolynomial Module Fintype

variable {κ σ L : Type} [Fintype κ] [Field L]

def mvpolyPolyDerivDef_10 (φ : MvPolynomial κ ℚ →+* L) (v : κ → L) (p : MvPolynomial κ ℚ) : L :=
  ∑ j, φ (pderiv j p) * v j

variable (φ : MvPolynomial κ ℚ →+* L) (v : κ → L)

theorem matrix_linear_eq_of_mvpoly_poly_lem_32 (p r : MvPolynomial κ ℚ) :
    mvpolyPolyDerivDef_10 φ v (p + r) = mvpolyPolyDerivDef_10 φ v p + mvpolyPolyDerivDef_10 φ v r := by
  simp only [mvpolyPolyDerivDef_10, map_add, add_mul, Finset.sum_add_distrib]

theorem matrix_linear_eq_of_mvpoly_poly_lem_250 (p r : MvPolynomial κ ℚ) :
    mvpolyPolyDerivDef_10 φ v (p - r) = mvpolyPolyDerivDef_10 φ v p - mvpolyPolyDerivDef_10 φ v r := by
  simp only [mvpolyPolyDerivDef_10, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem matrix_linear_eq_of_mvpoly_poly_lem_212 (p r : MvPolynomial κ ℚ) :
    mvpolyPolyDerivDef_10 φ v (p * r) = φ p * mvpolyPolyDerivDef_10 φ v r + φ r * mvpolyPolyDerivDef_10 φ v p := by
  simp only [mvpolyPolyDerivDef_10, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem matrix_linear_eq_zero_lem_288 (c : ℚ) : mvpolyPolyDerivDef_10 φ v (C c) = 0 := by
  simp [mvpolyPolyDerivDef_10]

theorem matrix_linear_eq_zero_lem_1510 : mvpolyPolyDerivDef_10 φ v 1 = 0 := by
  simp [mvpolyPolyDerivDef_10]

theorem mvpoly_poly_deriv_eq_lem_22 [DecidableEq κ] (k : κ) : mvpolyPolyDerivDef_10 φ v (X k) = v k := by
  rw [mvpolyPolyDerivDef_10, Finset.sum_eq_single k]
  · simp [pderiv_X_self]
  · intro j _ hj
    simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
  · simp

theorem matrix_linear_eq_of_mvpoly_poly_lem_454 (p : MvPolynomial κ ℚ) (n : ℕ) :
    mvpolyPolyDerivDef_10 φ v (p ^ n) = n * φ p ^ (n - 1) * mvpolyPolyDerivDef_10 φ v p := by
  induction n with
  | zero => simp [matrix_linear_eq_zero_lem_1510]
  | succ n ih =>
    rw [pow_succ, matrix_linear_eq_of_mvpoly_poly_lem_212, ih]
    rcases n with _ | n
    · simp
    · simp only [map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_8 {q : Ideal (MvPolynomial κ ℚ)} (hφ : ∀ x, φ x = 0 ↔ x ∈ q)
    (s : Set (MvPolynomial κ ℚ)) (hs : ∀ g ∈ s, mvpolyPolyDerivDef_10 φ v g = 0) (hsq : Ideal.span s ≤ q)
    {a : MvPolynomial κ ℚ} (ha : a ∈ Ideal.span s) : mvpolyPolyDerivDef_10 φ v a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp [mvpolyPolyDerivDef_10]
  | add x y _ _ hx hy => rw [matrix_linear_eq_of_mvpoly_poly_lem_32, hx, hy, add_zero]
  | smul c x hxm hx =>
    rw [smul_eq_mul, matrix_linear_eq_of_mvpoly_poly_lem_212, hx, (hφ x).2 (hsq hxm)]
    ring

theorem deriv_sum_eq_of_mvpoly_poly_lem_84 [Fintype σ] [DecidableEq σ] [DecidableEq κ] (t : σ → κ) (g : MvPolynomial σ ℚ) :
    mvpolyPolyDerivDef_10 φ v (rename t g) = ∑ j, φ (rename t (pderiv j g)) * v (t j) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [matrix_linear_eq_zero_lem_288]
  | add p r hp hr =>
    simp only [map_add, matrix_linear_eq_of_mvpoly_poly_lem_32, hp, hr, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, rename_X, matrix_linear_eq_of_mvpoly_poly_lem_212, mvpoly_poly_deriv_eq_lem_22, hp]
    have h1 : ∑ j, φ (rename t p) * φ (rename t (pderiv j (X i))) * v (t j) = φ (rename t p) * v (t i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj])
        (by simp)]
      simp
    rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      rename_X]
    ring

theorem matrix_linear_eq_of_poly_lem_4 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ρ : A →+* B) (ψ : B →+* C)
    (G : Polynomial A) (x : B) : ψ ((G.map ρ).eval x) = (G.map (ψ.comp ρ)).eval (ψ x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem deriv_eq_of_mvpoly_poly_lem (ρ : MvPolynomial σ ℚ →+* MvPolynomial κ ℚ)
    (hρ : ∀ g, mvpolyPolyDerivDef_10 φ v (ρ g) = 0) (x : MvPolynomial κ ℚ) (G : Polynomial (MvPolynomial σ ℚ)) :
    mvpolyPolyDerivDef_10 φ v ((G.map ρ).eval x) = φ ((G.map ρ).derivative.eval x) * mvpolyPolyDerivDef_10 φ v x := by
  induction G using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.derivative_add, matrix_linear_eq_of_mvpoly_poly_lem_32, hp, hr,
      map_add, add_mul]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      matrix_linear_eq_of_mvpoly_poly_lem_212, matrix_linear_eq_of_mvpoly_poly_lem_454, hρ, map_mul, map_pow, map_natCast]
    ring

theorem poly_deriv_ne_zero_lem_8 {A : Type} [CommRing A] [CharZero L] (ψ : A →+* L) (x : L) (G : Polynomial A)
    (hG : G.map ψ ≠ 0) (hx : (G.map ψ).eval x = 0) :
    ∃ H : Polynomial A, (H.map ψ).eval x = 0 ∧ (H.derivative.map ψ).eval x ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, (G.map ψ).natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing G with
  | _ d ih =>
    by_cases h0 : (G.derivative.map ψ).eval x = 0
    · have IsPolyCoeffNatDegLePred6 : (G.map ψ).natDegree ≠ 0 := by
        intro h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hx
        apply hG
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hx, map_zero]
      have coeff_ne_zero_of_val_lem : G.derivative.map ψ ≠ 0 := by
        rw [← Polynomial.derivative_map]
        exact fun h => IsPolyCoeffNatDegLePred6 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (G.derivative.map ψ).natDegree < d := by
        rw [← Polynomial.derivative_map, ← hd]
        exact Polynomial.natDegree_derivative_lt IsPolyCoeffNatDegLePred6
      exact ih _ hlt G.derivative coeff_ne_zero_of_val_lem h0 rfl
    · exact ⟨G, hx, h0⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2424
