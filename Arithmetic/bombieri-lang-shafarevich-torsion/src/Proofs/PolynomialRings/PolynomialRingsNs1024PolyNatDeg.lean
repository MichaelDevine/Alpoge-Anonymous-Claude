import Mathlib

open Metric Set

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs1950.PolynomialRingsNs1024

theorem poly_nat_deg_le_of_diff_norm_lem_2 (k : ℕ) : ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∀ C : ℝ,
    (∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) → ∃ p : Polynomial ℂ, p.natDegree ≤ k ∧ ∀ z, p.eval z = f z := by
  induction k with
  | zero =>
    intro f hf C hC
    have hb : Bornology.IsBounded (range f) := by
      rw [isBounded_iff_forall_norm_le]
      exact ⟨C, by rintro _ ⟨z, rfl⟩; simpa using hC z⟩
    refine ⟨Polynomial.C (f 0), by simp, fun z => ?_⟩
    simp [hf.apply_eq_apply_of_bounded hb z 0]
  | succ k ih =>
    intro f hf C hC
    have val_fld_5594 : 0 ≤ C := by
      have := hC 0
      simp only [norm_zero, add_zero, one_pow, mul_one] at this
      exact (norm_nonneg _).trans this
    have hg : Differentiable ℂ (dslope f 0) := by
      have := (Complex.differentiableOn_dslope (f := f) (s := univ) (c := 0) Filter.univ_mem).2
        hf.differentiableOn
      exact fun z => (this z (mem_univ z)).differentiableAt Filter.univ_mem
    obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ closedBall (0 : ℂ) 1, ‖dslope f 0 z‖ ≤ M :=
      (isCompact_closedBall 0 1).exists_bound_of_continuousOn hg.continuous.continuousOn
    have hbound : ∀ z, ‖dslope f 0 z‖ ≤ max M (2 * (C + ‖f 0‖)) * (1 + ‖z‖) ^ k := by
      intro z
      have hmax : 0 ≤ max M (2 * (C + ‖f 0‖)) :=
        le_max_of_le_right (by positivity)
      have deriv_coeff_nat_deg_le_lem_6 : 1 ≤ (1 + ‖z‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg z])
      by_cases hz : ‖z‖ ≤ 1
      · calc ‖dslope f 0 z‖ ≤ M := hM z (by simpa using hz)
          _ ≤ max M (2 * (C + ‖f 0‖)) := le_max_left _ _
          _ ≤ _ := le_mul_of_one_le_right hmax deriv_coeff_nat_deg_le_lem_6
      · rw [not_le] at hz
        have h_step_hyp_21172 : 0 < ‖z‖ := by linarith
        have polynomial_rings_eq_lem_5442 : z * dslope f 0 z = f z - f 0 := by
          simpa using sub_smul_dslope f 0 z
        have h1 : ‖z‖ * ‖dslope f 0 z‖ ≤ C * (1 + ‖z‖) ^ (k + 1) + ‖f 0‖ := by
          rw [← norm_mul, polynomial_rings_eq_lem_5442]
          exact (norm_sub_le _ _).trans (by linarith [hC z])
        have h2 : C * (1 + ‖z‖) ^ (k + 1) + ‖f 0‖ ≤ (C + ‖f 0‖) * (1 + ‖z‖) ^ k * (2 * ‖z‖) := by
          have e : (1 + ‖z‖) ^ (k + 1) = (1 + ‖z‖) ^ k * (1 + ‖z‖) := pow_succ _ _
          have : ‖f 0‖ ≤ ‖f 0‖ * (1 + ‖z‖) ^ k * (2 * ‖z‖) := by
            have : 1 ≤ (1 + ‖z‖) ^ k * (2 * ‖z‖) := by nlinarith
            nlinarith [norm_nonneg (f 0)]
          rw [e]
          nlinarith [norm_nonneg (f 0), mul_nonneg val_fld_5594 (le_trans zero_le_one deriv_coeff_nat_deg_le_lem_6)]
        have h3 : ‖dslope f 0 z‖ ≤ 2 * (C + ‖f 0‖) * (1 + ‖z‖) ^ k := by
          have := h1.trans h2
          nlinarith
        exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    obtain ⟨p, hpd, hpe⟩ := ih (dslope f 0) hg _ hbound
    refine ⟨Polynomial.C (f 0) + Polynomial.X * p, ?_, fun z => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have := Polynomial.natDegree_X_le (R := ℂ)
      omega
    · have polynomial_rings_eq_lem_5442 : z * dslope f 0 z = f z - f 0 := by
        simpa using sub_smul_dslope f 0 z
      simp [hpe, polynomial_rings_eq_lem_5442]

theorem norm_le_lem_922 {n : ℕ} (z : ℂ) (ξ : Fin n → ℂ) :
    ‖(Fin.cons z ξ : Fin (n + 1) → ℂ)‖ ≤ ‖z‖ + ‖ξ‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j => simpa using le_add_of_nonneg_left (norm_nonneg z) |>.trans' (norm_le_pi_norm ξ j)

theorem convex_measure_eq_of_diff_lem_38 {n : ℕ} (ξ : Fin n → ℂ) :
    Differentiable ℂ fun z : ℂ => (Fin.cons z ξ : Fin (n + 1) → ℂ) := by
  refine differentiable_pi.2 fun i => ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j => simp

theorem convex_measure_eq_of_diff_lem_22 {n : ℕ} (z : ℂ) :
    Differentiable ℂ fun ξ : Fin n → ℂ => (Fin.cons z ξ : Fin (n + 1) → ℂ) := by
  refine differentiable_pi.2 fun i => ?_
  cases i using Fin.cases with
  | zero => simp
  | succ j => simpa using differentiable_apply j

theorem mvpoly_poly_eq_of_diff_norm_lem {n : ℕ} (f : (Fin n → ℂ) → ℂ) (hf : Differentiable ℂ f) (C : ℝ) (k : ℕ)
    (hC : ∀ ξ, ‖f ξ‖ ≤ C * (1 + ‖ξ‖) ^ k) : ∃ M : MvPolynomial (Fin n) ℂ, ∀ ξ, MvPolynomial.eval ξ M = f ξ := by
  induction n generalizing C with
  | zero =>
    refine ⟨MvPolynomial.C (f 0), fun ξ => ?_⟩
    simp [Subsingleton.elim ξ 0]
  | succ n ih =>
    have val_fld_5594 : 0 ≤ C := by
      have := hC 0
      simp only [norm_zero, add_zero, one_pow, mul_one] at this
      exact (norm_nonneg _).trans this
    have hcons : ∀ (z : ℂ) (ξ : Fin n → ℂ),
        ‖f (Fin.cons z ξ)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖z‖) ^ k := by
      intro z ξ
      refine (hC _).trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k) val_fld_5594
      nlinarith [norm_le_lem_922 z ξ, norm_nonneg z, norm_nonneg ξ]
    let s : Finset ℕ := Finset.range (k + 1)
    let v : ℕ → ℂ := fun m => (m : ℂ)
    have core_arithmetic_eq_lem_15176 : Set.InjOn v s := fun a _ b _ hab => by simpa [v] using hab
    have h_eq_hyp_5192 : ∀ (ξ : Fin n → ℂ) (z : ℂ),
        f (Fin.cons z ξ) = ∑ m ∈ s, f (Fin.cons (v m) ξ) * (Lagrange.basis s v m).eval z := by
      intro ξ z
      obtain ⟨p, hpd, hpe⟩ := poly_nat_deg_le_of_diff_norm_lem_2 k (fun z => f (Fin.cons z ξ))
        (hf.comp (convex_measure_eq_of_diff_lem_38 ξ)) _ (hcons · ξ)
      have IsPolyCoeffNatDegLePred6 : p.degree < s.card := by
        rw [Finset.card_range]
        exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hpd)
      have := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate core_arithmetic_eq_lem_15176 IsPolyCoeffNatDegLePred6)
      rw [← hpe z, this, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp [hpe]
    have core_arithmetic_le_lem_6836 : ∀ m : ℕ, ∃ Q : MvPolynomial (Fin n) ℂ, ∀ ξ, MvPolynomial.eval ξ Q = f (Fin.cons (v m) ξ) := by
      intro m
      refine ih (fun ξ => f (Fin.cons (v m) ξ)) (hf.comp (convex_measure_eq_of_diff_lem_22 _))
        (C * (1 + ‖v m‖) ^ k) fun ξ => ?_
      calc ‖f (Fin.cons (v m) ξ)‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖v m‖) ^ k := hcons _ _
        _ = C * (1 + ‖v m‖) ^ k * (1 + ‖ξ‖) ^ k := by ring
    choose Q hQ using core_arithmetic_le_lem_6836
    refine ⟨∑ m ∈ s, MvPolynomial.rename Fin.succ (Q m) *
      Polynomial.aeval (MvPolynomial.X 0) (Lagrange.basis s v m), fun ξ => ?_⟩
    conv_rhs => rw [← Fin.cons_self_tail ξ, h_eq_hyp_5192]
    simp only [map_sum, map_mul, MvPolynomial.eval_rename]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    · rw [← hQ]
      rfl
    · rw [Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.eval_X, Polynomial.eval]
      congr 1
      ext c
      simp

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.PolynomialRingsNs1950.PolynomialRingsNs1024
