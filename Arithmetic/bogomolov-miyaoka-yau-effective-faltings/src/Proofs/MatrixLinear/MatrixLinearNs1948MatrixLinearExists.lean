import Mathlib

noncomputable section

open Polynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.PolynomialRingsNs634.MatrixLinearNs1948

theorem matrix_linear_exists_of_ideal_deriv_lem {A : Type} [CommRing A] (I : Ideal A) [IsAdicComplete I A] (f : A[X]) (a₀ : A)
    (h₁ : f.eval a₀ ∈ I) (h₂ : IsUnit (f.derivative.eval a₀)) : ∃ a, f.IsRoot a ∧ a - a₀ ∈ I := by
  have h_mem_hyp_2254 : ∀ b, b - a₀ ∈ I → IsUnit (f.derivative.eval b) := by
    intro b hb
    obtain ⟨u, hu⟩ := h₂
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub b a₀ f.derivative
    have h_integral_hyp_2 : f.derivative.eval b - f.derivative.eval a₀ ∈ Ideal.jacobson (⊥ : Ideal A) :=
      IsAdicComplete.le_jacobson_bot I (hq ▸ I.mul_mem_right q hb)
    have hsplit : (u : A) * ((f.derivative.eval b - f.derivative.eval a₀) * ↑u⁻¹ + 1) =
        f.derivative.eval b := by
      rw [← hu]
      linear_combination (f.derivative.eval b - ↑u) * u.mul_inv
    exact hsplit ▸ u.isUnit.mul (Ideal.mem_jacobson_bot.mp h_integral_hyp_2 _)
  set matrix_linear_ne_of_mvpoly_poly_lem : A → A := fun b => b - f.eval b * Ring.inverse (f.derivative.eval b) with h_step_hyp_22112
  have move : ∀ b, matrix_linear_ne_of_mvpoly_poly_lem b - b = -(f.eval b * Ring.inverse (f.derivative.eval b)) := fun b => by
    rw [h_step_hyp_22112]; ring
  have val_fld_4402 : ∀ (n : ℕ) (b : A), b - a₀ ∈ I → f.eval b ∈ I ^ (n + 1) →
      matrix_linear_ne_of_mvpoly_poly_lem b - b ∈ I ^ (n + 1) ∧ f.eval (matrix_linear_ne_of_mvpoly_poly_lem b) ∈ I ^ (n + 2) := by
    intro n b hb hfb
    have core_arithmetic_exists_lem_630 : matrix_linear_ne_of_mvpoly_poly_lem b - b ∈ I ^ (n + 1) := move b ▸ (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_right _ _ hfb)
    refine ⟨core_arithmetic_exists_lem_630, ?_⟩
    obtain ⟨r, hr⟩ := Polynomial.binomExpansion f b (matrix_linear_ne_of_mvpoly_poly_lem b - b)
    have matrixLinearDef_1242 : f.eval b + f.derivative.eval b * (matrix_linear_ne_of_mvpoly_poly_lem b - b) = 0 := by
      rw [move, mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ (h_mem_hyp_2254 b hb), mul_one,
        add_neg_cancel]
    rw [add_sub_cancel, matrixLinearDef_1242, zero_add] at hr
    rw [hr]
    have hsq : (matrix_linear_ne_of_mvpoly_poly_lem b - b) ^ 2 ∈ I ^ ((n + 1) * 2) := pow_mul I (n + 1) 2 ▸ Ideal.pow_mem_pow core_arithmetic_exists_lem_630 2
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) hsq)
  set seq : ℕ → A := fun n => matrix_linear_ne_of_mvpoly_poly_lem^[n] a₀ with hseq
  have h_step_hyp_54160 : ∀ n, seq (n + 1) = matrix_linear_ne_of_mvpoly_poly_lem (seq n) := fun n => Function.iterate_succ_apply' matrix_linear_ne_of_mvpoly_poly_lem n a₀
  have polynomial_rings_prop_of_finrank_lem : ∀ n, seq n - a₀ ∈ I ∧ f.eval (seq n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [hseq], by simpa [hseq] using h₁⟩
    | succ n ih =>
      obtain ⟨matrix_linear_mem_of_ideal_lem_42, zmodDef_48⟩ := val_fld_4402 n (seq n) ih.1 ih.2
      rw [h_step_hyp_54160]
      refine ⟨?_, zmodDef_48⟩
      have hsum : matrix_linear_ne_of_mvpoly_poly_lem (seq n) - a₀ = (matrix_linear_ne_of_mvpoly_poly_lem (seq n) - seq n) + (seq n - a₀) := by ring
      exact hsum ▸ I.add_mem (Ideal.pow_le_self n.succ_ne_zero matrix_linear_mem_of_ideal_lem_42) ih.1
  have h_step_hyp_27822 : ∀ m : ℕ, (I ^ m • ⊤ : Submodule A A) = I ^ m := fun m => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have matrix_linear_le_lem_666 : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
    intro m n hmn
    rw [SModEq.sub_mem, h_step_hyp_27822]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k artin_galois_eq_lem_782 ih =>
      have hdiff : seq m - seq (k + 1) = (seq m - seq k) - (matrix_linear_ne_of_mvpoly_poly_lem (seq k) - seq k) := by
        rw [h_step_hyp_54160]; ring
      rw [hdiff]
      exact Ideal.sub_mem _ ih (Ideal.pow_le_pow_right (by omega)
        (val_fld_4402 k (seq k) (polynomial_rings_prop_of_finrank_lem k).1 (polynomial_rings_prop_of_finrank_lem k).2).1)
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' seq matrix_linear_le_lem_666
  have close : ∀ n, seq n - a ∈ I ^ n := fun n => by
    have := ha n
    rwa [SModEq.sub_mem, h_step_hyp_27822] at this
  refine ⟨a, ?_, ?_⟩
  · refine IsHausdorff.haus' (I := I) (f.eval a) fun n => ?_
    rw [SModEq.sub_mem, sub_zero, h_step_hyp_27822]
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (seq n) a f
    have h_norm_le_hyp_172 : f.eval a = f.eval (seq n) - (seq n - a) * q := by rw [← hq]; ring
    rw [h_norm_le_hyp_172]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) (polynomial_rings_prop_of_finrank_lem n).2)
      (Ideal.mul_mem_right _ _ (close n))
  · have hsum : a - a₀ = (seq 1 - a₀) - (seq 1 - a) := by ring
    rw [hsum]
    exact I.sub_mem (polynomial_rings_prop_of_finrank_lem 1).1 (by simpa using close 1)

theorem mvpoly_poly_deriv_eq_lem_136 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) :
    derivative (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G) =
      MvPolynomial.aeval (fun j => if j = k then X else C (v j)) (MvPolynomial.pderiv k G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X]
    by_cases h : n = k
    · subst h
      simp
      ring
    · simp [h, mul_comm]

theorem mvpoly_poly_eq_lem_480 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) (a : A) :
    (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G).eval a =
      MvPolynomial.aeval (Function.update v k a) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, eval_mul, hp, map_mul]
    by_cases h : n = k
    · subst h
      simp
    · simp [h]

theorem matrix_linear_eq_of_mvpoly_poly_lem_240 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v w : σ → A) (k : σ) (hvw : ∀ j ≠ k, v j = w j)
    (core_arithmetic_eq_lem_15176 : MvPolynomial.aeval v G = 0) (hw : MvPolynomial.aeval w G = 0)
    (hu : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G)))
    (hd : w k - v k ∈ Ideal.jacobson (⊥ : Ideal A)) : v = w := by
  set f := MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G with hf
  have hw' : w = Function.update v k (w k) := by
    funext j
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h, hvw j h]
  obtain ⟨c, hc⟩ := binomExpansion f (v k) (w k - v k)
  rw [add_sub_cancel, hf, mvpoly_poly_eq_lem_480, mvpoly_poly_eq_lem_480, ← hw', hw, Function.update_eq_self,
    core_arithmetic_eq_lem_15176, ← hf, mvpoly_poly_deriv_eq_lem_136, mvpoly_poly_eq_lem_480, Function.update_eq_self, zero_add] at hc
  obtain ⟨u, hu'⟩ := hu
  have hunit : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) := by
    have h1 := (Ideal.mem_jacobson_bot.mp hd) (↑u⁻¹ * c)
    have : MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k) =
        ↑u * ((w k - v k) * (↑u⁻¹ * c) + 1) := by
      rw [← hu']
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (↑u : A) (w k - v k), mul_assoc, ← mul_assoc (↑u : A),
        Units.mul_inv, one_mul]
      ring
    rw [this]
    exact u.isUnit.mul h1
  have witt_subspace_eq_zero_lem_174 : (w k - v k) = 0 := by
    have : (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) * (w k - v k) = 0 := by
      linear_combination -hc
    exact (hunit.mul_right_eq_zero).mp this
  rw [hw']
  funext j
  by_cases h : j = k
  · subst h; simp only [Function.update_self]; exact (sub_eq_zero.mp witt_subspace_eq_zero_lem_174).symm
  · rw [Function.update_of_ne h, hvw j h]

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.PolynomialRingsNs634.MatrixLinearNs1948
