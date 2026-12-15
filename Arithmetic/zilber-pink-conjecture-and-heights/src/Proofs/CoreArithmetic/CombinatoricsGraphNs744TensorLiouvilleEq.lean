import Mathlib
import Proofs.MatrixLinear.ADiffOnDiff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs744

open Complex Metric Polynomial

theorem tensor_liouville_eq_lem_242 (u v : ℂ) : PolynomialRingsNs360.complexAnalyticDef_42 (u + v) = PolynomialRingsNs360.complexAnalyticDef_42 u * PolynomialRingsNs360.complexAnalyticDef_42 v := by
  unfold PolynomialRingsNs360.complexAnalyticDef_42
  rw [mul_add, Complex.exp_add]

theorem core_arithmetic_eq_lem_900 (k : ℕ) (v : ℂ) : PolynomialRingsNs360.complexAnalyticDef_42 ((k : ℂ) * v) = PolynomialRingsNs360.complexAnalyticDef_42 v ^ k := by
  unfold PolynomialRingsNs360.complexAnalyticDef_42
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem abs_mem_lem_324 (u : ℂ) (m : ℕ) : PolynomialRingsNs360.complexAnalyticDef_42 (u + m) = PolynomialRingsNs360.complexAnalyticDef_42 u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, PolynomialRingsNs360.artin_galois_eq_lem_8108, ih]

theorem core_arithmetic_lt_lem_606 {u : ℂ} (hu : u ∈ PolynomialRingsNs360.MatrixLinearNs4) : PolynomialRingsNs360.complexAnalyticDef_42 u ∈ ball (0 : ℂ) 1 := by
  have h : 0 < u.im := hu
  rw [mem_ball_zero_iff, PolynomialRingsNs360.exp_norm_eq_lem_42]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

theorem diff_eq_lem_44 : Differentiable ℂ PolynomialRingsNs360.complexAnalyticDef_42 := by
  unfold PolynomialRingsNs360.complexAnalyticDef_42
  fun_prop

theorem core_arithmetic_eq_lem_15586 : (Set.range (fun m : ℕ => PolynomialRingsNs360.complexAnalyticDef_42 (Complex.I * ((m : ℂ) + 1)))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have h := congrArg (fun z : ℂ => ‖z‖) hab
  simp only [PolynomialRingsNs360.exp_norm_eq_lem_42] at h
  have h2 := Real.exp_injective h
  have hpi := Real.pi_pos
  simpa [hpi.ne'] using h2

theorem core_arithmetic_eq_zero_of_sum_lem_14 {δ : ℕ} (c : Fin (δ + 1) → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ z ∈ S, ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  set p : ℂ[X] := ∑ i : Fin (δ + 1), C (c i) * X ^ (i : ℕ) with hp
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ z, p.eval z = ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) := by
    intro z
    simp [hp, eval_finsetSum]
  have h0 : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hS.mono (fun z hz => by
      show p.IsRoot z
      rw [IsRoot, matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact h z hz)
  intro i
  have hc := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h.symm)
  · simp

end PolynomialRingsNs360.A.CombinatoricsGraphNs744

namespace PolynomialRingsNs360.A

open PolynomialRingsNs360.A.CombinatoricsGraphNs744

theorem core_arithmetic_eq_lem_606 : PolynomialRingsNs360.A.IsSumEqZeroPred30 := by
  intro δ φ h i u hu
  have hS : (Set.range (fun m : ℕ => u + (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  refine core_arithmetic_eq_zero_of_sum_lem_14 (fun i => φ i (PolynomialRingsNs360.complexAnalyticDef_42 u)) _ hS ?_ i
  rintro z ⟨m, rfl⟩
  have hm : u + (m : ℂ) ∈ PolynomialRingsNs360.MatrixLinearNs4 := by
    have h0 : 0 < u.im := hu
    show 0 < (u + (m : ℂ)).im
    simpa using h0
  have hz := h _ hm
  rw [abs_mem_lem_324] at hz
  rw [← hz]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end PolynomialRingsNs360.A
