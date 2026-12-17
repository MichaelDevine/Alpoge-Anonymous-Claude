import Mathlib

noncomputable section

open Polynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs1996.DerivationMvpolyNs29

theorem mem_of_poly_ideal_lem_2 {A : Type} [CommRing A] (I : Ideal A) [IsAdicComplete I A] (f : A[X]) (a₀ : A)
    (h₁ : f.eval a₀ ∈ I) (h₂ : IsUnit (f.derivative.eval a₀)) : ∃ a, f.IsRoot a ∧ a - a₀ ∈ I := by
  have h_step_29453 : ∀ b, b - a₀ ∈ I → IsUnit (f.derivative.eval b) := by
    intro b hb
    obtain ⟨u, hu⟩ := h₂
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub b a₀ f.derivative
    have h_step_3470 : f.derivative.eval b - f.derivative.eval a₀ ∈ Ideal.jacobson (⊥ : Ideal A) :=
      IsAdicComplete.le_jacobson_bot I (hq ▸ I.mul_mem_right q hb)
    have hsplit : (u : A) * ((f.derivative.eval b - f.derivative.eval a₀) * ↑u⁻¹ + 1) =
        f.derivative.eval b := by
      rw [← hu]
      linear_combination (f.derivative.eval b - ↑u) * u.mul_inv
    exact hsplit ▸ u.isUnit.mul (Ideal.mem_jacobson_bot.mp h_step_3470 _)
  set aux_sym_962 : A → A := fun b => b - f.eval b * Ring.inverse (f.derivative.eval b) with h_step_19557
  have move : ∀ b, aux_sym_962 b - b = -(f.eval b * Ring.inverse (f.derivative.eval b)) := fun b => by
    rw [h_step_19557]; ring
  have aux_sym_7278 : ∀ (n : ℕ) (b : A), b - a₀ ∈ I → f.eval b ∈ I ^ (n + 1) →
      aux_sym_962 b - b ∈ I ^ (n + 1) ∧ f.eval (aux_sym_962 b) ∈ I ^ (n + 2) := by
    intro n b hb hfb
    have aux_sym_5024 : aux_sym_962 b - b ∈ I ^ (n + 1) := move b ▸ (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_right _ _ hfb)
    refine ⟨aux_sym_5024, ?_⟩
    obtain ⟨r, hr⟩ := Polynomial.binomExpansion f b (aux_sym_962 b - b)
    have aux_sym_8385 : f.eval b + f.derivative.eval b * (aux_sym_962 b - b) = 0 := by
      rw [move, mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ (h_step_29453 b hb), mul_one,
        add_neg_cancel]
    rw [add_sub_cancel, aux_sym_8385, zero_add] at hr
    rw [hr]
    have hsq : (aux_sym_962 b - b) ^ 2 ∈ I ^ ((n + 1) * 2) := pow_mul I (n + 1) 2 ▸ Ideal.pow_mem_pow aux_sym_5024 2
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) hsq)
  set seq : ℕ → A := fun n => aux_sym_962^[n] a₀ with hseq
  have h_step_47945 : ∀ n, seq (n + 1) = aux_sym_962 (seq n) := fun n => Function.iterate_succ_apply' aux_sym_962 n a₀
  have aux_sym_5639 : ∀ n, seq n - a₀ ∈ I ∧ f.eval (seq n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [hseq], by simpa [hseq] using h₁⟩
    | succ n ih =>
      obtain ⟨aux_sym_4717, aux_sym_1515⟩ := aux_sym_7278 n (seq n) ih.1 ih.2
      rw [h_step_47945]
      refine ⟨?_, aux_sym_1515⟩
      have hsum : aux_sym_962 (seq n) - a₀ = (aux_sym_962 (seq n) - seq n) + (seq n - a₀) := by ring
      exact hsum ▸ I.add_mem (Ideal.pow_le_self n.succ_ne_zero aux_sym_4717) ih.1
  have h_step_24594 : ∀ m : ℕ, (I ^ m • ⊤ : Submodule A A) = I ^ m := fun m => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have aux_sym_3169 : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
    intro m n hmn
    rw [SModEq.sub_mem, h_step_24594]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k aux_sym_1068 ih =>
      have hdiff : seq m - seq (k + 1) = (seq m - seq k) - (aux_sym_962 (seq k) - seq k) := by
        rw [h_step_47945]; ring
      rw [hdiff]
      exact Ideal.sub_mem _ ih (Ideal.pow_le_pow_right (by omega)
        (aux_sym_7278 k (seq k) (aux_sym_5639 k).1 (aux_sym_5639 k).2).1)
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' seq aux_sym_3169
  have close : ∀ n, seq n - a ∈ I ^ n := fun n => by
    have := ha n
    rwa [SModEq.sub_mem, h_step_24594] at this
  refine ⟨a, ?_, ?_⟩
  · refine IsHausdorff.haus' (I := I) (f.eval a) fun n => ?_
    rw [SModEq.sub_mem, sub_zero, h_step_24594]
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (seq n) a f
    have h_step_54295 : f.eval a = f.eval (seq n) - (seq n - a) * q := by rw [← hq]; ring
    rw [h_step_54295]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) (aux_sym_5639 n).2)
      (Ideal.mul_mem_right _ _ (close n))
  · have hsum : a - a₀ = (seq 1 - a₀) - (seq 1 - a) := by ring
    rw [hsum]
    exact I.sub_mem (aux_sym_5639 1).1 (by simpa using close 1)

theorem mvpoly_aeval_eq_lem_58 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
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

theorem mvpoly_aeval_eq_lem_24 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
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

theorem eq_of_mvpoly_aeval_lem_5 {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v w : σ → A) (k : σ) (hvw : ∀ j ≠ k, v j = w j)
    (aux_sym_6589 : MvPolynomial.aeval v G = 0) (hw : MvPolynomial.aeval w G = 0)
    (hu : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G)))
    (hd : w k - v k ∈ Ideal.jacobson (⊥ : Ideal A)) : v = w := by
  set f := MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G with hf
  have hw' : w = Function.update v k (w k) := by
    funext j
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h, hvw j h]
  obtain ⟨c, hc⟩ := binomExpansion f (v k) (w k - v k)
  rw [add_sub_cancel, hf, mvpoly_aeval_eq_lem_24, mvpoly_aeval_eq_lem_24, ← hw', hw, Function.update_eq_self,
    aux_sym_6589, ← hf, mvpoly_aeval_eq_lem_58, mvpoly_aeval_eq_lem_24, Function.update_eq_self, zero_add] at hc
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
  have aux_sym_6647 : (w k - v k) = 0 := by
    have : (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) * (w k - v k) = 0 := by
      linear_combination -hc
    exact (hunit.mul_right_eq_zero).mp this
  rw [hw']
  funext j
  by_cases h : j = k
  · subst h; simp only [Function.update_self]; exact (sub_eq_zero.mp aux_sym_6647).symm
  · rw [Function.update_of_ne h, hvw j h]

end aux_sym_5167.aux_sym_7962.AuxNs1513.AuxNs3344.AuxNs1996.DerivationMvpolyNs29
