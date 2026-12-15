import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34
import Proofs.PolynomialRings.CoreArithmeticNs1006PolynomialRingsEq
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace CoreArithmeticNs192.CoreArithmeticNs1006
open MatrixLinearNs2372 (MvpolyPolyIdealStruct116 Base MatrixLinearNs1568 cone_2 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 submoduleAbsDef artinGaloisDef_872)

private theorem mvpoly_poly_eq_lem_864 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : σ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : d.degree = k := by
    by_contra h
    exact (mem_support_iff.1 hd) (hP.coeff_eq_zero h)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, IsPolyCoeffNatDegLePred6]
  ring

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_128 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℂ}
    {x : σ → ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0) (k : ℕ) :
    eval x (homogeneousComponent k P) = 0 := by
  classical
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun s hs => ?_
    have hs0 := h s (Set.mem_compl_singleton_iff.1 hs)
    rw [← sum_homogeneousComponent P, map_sum] at hs0
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hs0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mvpoly_poly_eq_lem_864 (homogeneousComponent_isHomogeneous j P), mul_comm]
  by_cases hk : k ∈ Finset.range (P.totalDegree + 1)
  · have hc := congrArg (fun p : Polynomial ℂ => p.coeff k) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using hc
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using hk), map_zero]

theorem separable_eq_lem_16 (hF : MvpolyPolyIdealStruct116) : CoreArithmeticNs192.CoreArithmeticNs1006 := by
  intro g M 𝒯 h_step_hyp_5480 𝔩 τ₀ hN b u hu
  have h_exists_hyp_322 : ∃ c', Base g M c' 𝒯 := by
    obtain ⟨-, -, -, c', -, -, -, -, -, -, hB⟩ := h_step_hyp_5480
    exact ⟨c', hB⟩
  obtain ⟨c', hB⟩ := h_exists_hyp_322
  refine ⟨{f | f ∈ artinGaloisDef_872 M ∧ ∀ τ ∈ submoduleAbsDef 𝔩 τ₀, u τ = 0 → f τ = 0}, fun f hf => hf.1, ?_⟩
  ext τ
  constructor
  · rintro ⟨hτ, hu0⟩
    exact ⟨hτ, fun f hf => hf.2 τ hτ hu0⟩
  rintro ⟨hτ, hf⟩
  refine ⟨hτ, ?_⟩
  have key := artinGaloisDef_14 hF h_step_hyp_5480 hN (core_arithmetic_eq_lem_24590 h_step_hyp_5480 _) (fun _ : Unit => b) (fun _ => u) fun _ =>
    ⟨hu.artin_galois_prop_lem_1672, fun σ hσ σ' hσ' s h => hu.inv σ hσ σ' hσ' s h.2, hu.bdd⟩
  set A := cone_2 (Sum.elim (fun _ => 1) fun _ : Unit => b)
    (Sum.elim (fun i τ => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) fun _ : Unit => u) (submoduleAbsDef 𝔩 τ₀)
  let cut : MvPolynomial (MatrixLinearNs1568 g M ⊕ Unit) ℂ → MvPolynomial (MatrixLinearNs1568 g M) ℂ :=
    fun R => aeval (Sum.elim X fun _ => 0) R
  have h_eq_hyp_4572 : ∀ R (y : MatrixLinearNs1568 g M → ℂ), eval y (cut R) = aeval (Sum.elim y fun _ => 0) R := by
    intro R y
    induction R using MvPolynomial.induction_on with
    | C a => simp [cut]
    | add p q hp hq => simp_all [cut]
    | mul_X p i hp => cases i <;> simp_all [cut]
  have witt_subspace_eq_zero_lem_174 : Sum.elim (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (fun _ => (0 : ℂ)) ∈ zeroLocus ℂ (vanishingIdeal ℂ A) := by
    rw [mem_zeroLocus_iff]
    intro R hR
    rw [← h_eq_hyp_4572, ← sum_homogeneousComponent (cut R), map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine hf (fun τ' => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ') (homogeneousComponent k (cut R)))
      ⟨⟨k, _, homogeneousComponent_isHomogeneous k _, fun _ => trivial, rfl⟩, ?_⟩
    intro τ' hτ' hu'
    refine polynomial_rings_eq_zero_of_mvpoly_poly_lem_128 (fun s hs => ?_) k
    rw [h_eq_hyp_4572]
    refine (mem_vanishingIdeal_iff.1 hR) _ ⟨s, hs, τ', hτ', fun i => ?_⟩
    cases i <;> simp [hu']
  obtain ⟨T, hT, val_fld_2864⟩ := hB.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hτ.1
  obtain ⟨s, hs, τ', hτ', hx⟩ := key _ witt_subspace_eq_zero_lem_174 ⟨T, hT, by simpa using val_fld_2864⟩
  have hθ : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' := by
    funext i
    simpa using hx (.inl i)
  have hu' : u τ' = 0 := by
    have h0 := hx (.inr ())
    simp only [Sum.elim_inr] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_left (pow_ne_zero _ hs)
  rw [hu.inv τ' hτ' τ hτ s hθ, hu', mul_zero]

end CoreArithmeticNs192.CoreArithmeticNs1006
