import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs4696

open Complex Metric Polynomial

theorem aux_eq_lem_4171 (u v : ℂ) : aux_sym_1422.aux_sym_2758 (u + v) = aux_sym_1422.aux_sym_2758 u * aux_sym_1422.aux_sym_2758 v := by
  unfold aux_sym_1422.aux_sym_2758
  rw [mul_add, Complex.exp_add]

theorem complex_eq_lem_30 (k : ℕ) (v : ℂ) : aux_sym_1422.aux_sym_2758 ((k : ℂ) * v) = aux_sym_1422.aux_sym_2758 v ^ k := by
  unfold aux_sym_1422.aux_sym_2758
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem eq_of_complex_lem_810 (u : ℂ) (m : ℕ) : aux_sym_1422.aux_sym_2758 (u + m) = aux_sym_1422.aux_sym_2758 u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, aux_sym_1422.eq_of_complex_lem_853, ih]

theorem complex_dist_mem_lem_9 {u : ℂ} (hu : u ∈ aux_sym_1422.AuxNs14) : aux_sym_1422.aux_sym_2758 u ∈ ball (0 : ℂ) 1 := by
  have h : 0 < u.im := hu
  rw [mem_ball_zero_iff, aux_sym_1422.norm_eq_lem_101]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

theorem complex_deriv_lem_104 : Differentiable ℂ aux_sym_1422.aux_sym_2758 := by
  unfold aux_sym_1422.aux_sym_2758
  fun_prop

theorem complex_lem_222 : (Set.range (fun m : ℕ => aux_sym_1422.aux_sym_2758 (Complex.I * ((m : ℂ) + 1)))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have h := congrArg (fun z : ℂ => ‖z‖) hab
  simp only [aux_sym_1422.norm_eq_lem_101] at h
  have h2 := Real.exp_injective h
  have hpi := Real.pi_pos
  simpa [hpi.ne'] using h2

theorem eq_zero_of_complex_sum_lem_7 {δ : ℕ} (c : Fin (δ + 1) → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ z ∈ S, ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  set p : ℂ[X] := ∑ i : Fin (δ + 1), C (c i) * X ^ (i : ℕ) with hp
  have aux_sym_398 : ∀ z, p.eval z = ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) := by
    intro z
    simp [hp, eval_finsetSum]
  have h0 : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hS.mono (fun z hz => by
      show p.IsRoot z
      rw [IsRoot, aux_sym_398]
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

end aux_sym_1422.A.AuxNs4696

namespace aux_sym_1422.A

open aux_sym_1422.A.AuxNs4696

theorem aux_lem_972 : aux_sym_1422.A.complexSumDef_45 := by
  intro δ φ h i u hu
  have hS : (Set.range (fun m : ℕ => u + (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  refine eq_zero_of_complex_sum_lem_7 (fun i => φ i (aux_sym_1422.aux_sym_2758 u)) _ hS ?_ i
  rintro z ⟨m, rfl⟩
  have hm : u + (m : ℂ) ∈ aux_sym_1422.AuxNs14 := by
    have h0 : 0 < u.im := hu
    show 0 < (u + (m : ℂ)).im
    simpa using h0
  have hz := h _ hm
  rw [eq_of_complex_lem_810] at hz
  rw [← hz]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end aux_sym_1422.A
