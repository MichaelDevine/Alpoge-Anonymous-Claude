import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

open Filter

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52
open Arithmetic2.MilnorWood.Order

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private lemma core_arithmetic_eq_zero_lem_260 (hW : CoreArithmeticStruct516 W δ) (g : Γ) : coreArithmeticDef_2784 W g g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [coreArithmeticDef_2784, inv_mul_cancel]
  omega

private lemma core_arithmetic_eq_zero_lem_970 (hW : CoreArithmeticStruct516 W δ) (g : Γ) : coreArithmeticDef_2784 W 1 g = 0 := by
  have h1 := hW.inv 1
  simp only [inv_one] at h1
  simp only [coreArithmeticDef_2784, inv_one, one_mul]
  omega

private lemma core_arithmetic_eq_zero_lem_408 (hW : CoreArithmeticStruct516 W δ) (g : Γ) : coreArithmeticDef_2784 W g 1 = 0 := by
  have h1 := hW.inv 1
  have h2 := hW.inv g
  simp only [inv_one] at h1
  simp only [coreArithmeticDef_2784, mul_one]
  omega

private lemma core_arithmetic_eq_lem_9538 (hW : CoreArithmeticStruct516 W δ) (g h : Γ) : coreArithmeticDef_2784 W h g = -coreArithmeticDef_2784 W g h := by
  have h1 := hW.inv (g⁻¹ * h)
  simp only [mul_inv_rev, inv_inv] at h1
  simp only [coreArithmeticDef_2784]
  omega

private lemma core_arithmetic_eq_lem_12690 (hW : CoreArithmeticStruct516 W δ) {a b c : Γ} (hab : coreArithmeticDef_2784 W a b = 1)
    (hbc : coreArithmeticDef_2784 W b c = 1) : coreArithmeticDef_2784 W a c = 1 := by
  have ha : a ≠ 1 := by rintro rfl; rw [core_arithmetic_eq_zero_lem_970 hW] at hab; omega
  have hc : c ≠ 1 := by rintro rfl; rw [core_arithmetic_eq_zero_lem_408 hW] at hbc; omega
  have hab' : a ≠ b := by rintro rfl; rw [core_arithmetic_eq_zero_lem_260 hW] at hab; omega
  have hbc' : b ≠ c := by rintro rfl; rw [core_arithmetic_eq_zero_lem_260 hW] at hbc; omega
  have e : (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := by group
  have key : coreArithmeticDef_2784 W a c = coreArithmeticDef_2784 W a b + coreArithmeticDef_2784 W b c - coreArithmeticDef_2784 W (a⁻¹ * b) (a⁻¹ * c) := by
    simp only [coreArithmeticDef_2784, e]
    ring
  by_cases hac : a = c
  · subst hac
    rw [core_arithmetic_eq_zero_lem_260 hW, inv_mul_cancel, core_arithmetic_eq_zero_lem_408 hW] at key
    omega
  · have hne1 : a⁻¹ * b ≠ 1 := fun h => hab' (inv_mul_eq_one.mp h)
    have hne2 : a⁻¹ * c ≠ 1 := fun h => hac (inv_mul_eq_one.mp h)
    have h_coeff_ne_zero_hyp_16 : a⁻¹ * b ≠ a⁻¹ * c := fun h => hbc' (mul_left_cancel h)
    rcases hW.unit a c ha hc hac with h | h
    · exact h
    · rcases hW.unit _ _ hne1 hne2 h_coeff_ne_zero_hyp_16 with h' | h' <;> omega

end Orientation

private lemma core_arithmetic_mem_lem_654 {d : ℕ} (S : Finset (Fin d)) : coreArithmeticDef_36 S ∈ core_arithmetic_prop_lem_12 S := by
  unfold coreArithmeticDef_36 abs_sum_exists_of_deg_lem core_arithmetic_prop_lem_12
  apply Subgroup.list_prod_mem
  intro x hx
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
  obtain ⟨i, ⟨-, hi⟩, rfl⟩ := hx
  exact Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem core_arithmetic_eq_lem_8986 : IsCoreArithmeticEqPred2524 := by
  intro h_step_hyp_41202 h_eq_hyp_3342 hchain d V _ _ ε S v h hS hoff r r' hr h_step_hyp_33272
  have hW := h_step_hyp_41202 d
  obtain ⟨-, core_arithmetic_eq_lem_3242, h_step_hyp_23106, -, hmul⟩ := h_eq_hyp_3342 d V ε v
  have h_mem_hyp_1054 := core_arithmetic_mem_lem_654 S
  obtain ⟨-, hch⟩ := hchain d V ε S v
  obtain ⟨hnc, -, h_eq_hyp_534, matrix_linear_eq_of_mvpoly_poly_lem_12, -⟩ := hch h hS hoff
  have hD : ∀ g, derivDef_8 ε v (coreArithmeticDef_36 S ^ r * g) = derivDef_8 ε v (coreArithmeticDef_36 S ^ r) * derivDef_8 ε v g := by
    intro g
    rw [(hmul _).1 g |>.2, h_step_hyp_33272]
  have h_step_hyp_59822 : ∀ k : ℕ, combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ (r * k)) = v := by
    intro k
    induction k with
    | zero => simpa using core_arithmetic_eq_lem_3242
    | succ k ih => rw [Nat.mul_succ, pow_add, ((hmul _).1 _).1, ih, h_step_hyp_33272]
  have hS' : coreArithmeticDef_36 S ^ r * h ∈ core_arithmetic_prop_lem_12 S := mul_mem (pow_mem h_mem_hyp_1054 r) hS
  have h_step_hyp_20590 : MatrixLinearNs2764 ε S v (coreArithmeticDef_36 S ^ r * h) := by
    intro n heq
    have e : coreArithmeticDef_36 S ^ n = coreArithmeticDef_36 S ^ r * coreArithmeticDef_36 S ^ (n - r) := by
      rw [← zpow_natCast, ← zpow_add]
      congr 1
      ring
    rw [e, hD, hD] at heq
    exact hoff (n - r) (mul_left_cancel heq)
  obtain ⟨-, -, -, -, matrix_linear_mem_lem_1702⟩ := hch _ hS' h_step_hyp_20590
  have hx0 : derivDef_8 ε v h ≠ 1 := by
    have := hoff 0
    rwa [zpow_zero, h_step_hyp_23106] at this
  have hx1 : derivDef_8 ε v (coreArithmeticDef_36 S ^ r * h) ≠ 1 := by
    have := h_step_hyp_20590 0
    rwa [zpow_zero, h_step_hyp_23106] at this
  have h_ne_zero_hyp_1472 : derivDef_8 ε v (coreArithmeticDef_36 S ^ r * h) ≠ derivDef_8 ε v h := by
    intro heq
    rw [hD] at heq
    exact hnc ⟨r, hr, by simpa using heq⟩
  have step : ∀ k : ℕ, coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S ^ (r * k) * h))
      (derivDef_8 ε v (coreArithmeticDef_36 S ^ (r * (k + 1)) * h)) = coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v h) (derivDef_8 ε v (coreArithmeticDef_36 S ^ r * h)) := by
    intro k
    have := matrix_linear_mem_lem_1702 h hS hoff ((r * k : ℕ) : ℤ) v (by rw [zpow_natCast]; exact h_step_hyp_59822 k)
    rwa [zpow_natCast, ← mul_assoc, ← pow_add, ← Nat.mul_succ] at this
  have h_step_hyp_37798 : coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S ^ r * h)) (derivDef_8 ε v h) = 1 := by
    rcases hW.unit _ _ hx1 hx0 h_ne_zero_hyp_1472 with h1 | h1
    · exact h1
    · exfalso
      have hlt : coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v h) (derivDef_8 ε v (coreArithmeticDef_36 S ^ r * h)) = 1 := by
        rw [core_arithmetic_eq_lem_9538 hW] at h1; omega
      have core_arithmetic_eq_lem_7230 : ∀ k : ℕ, coreArithmeticDef_2784 coreArithmeticDef_330 (derivDef_8 ε v h) (derivDef_8 ε v (coreArithmeticDef_36 S ^ (r * (k + 1)) * h)) = 1 := by
        intro k
        induction k with
        | zero => simpa using hlt
        | succ k ih => exact core_arithmetic_eq_lem_12690 hW ih ((step (k + 1)).trans hlt)
      obtain ⟨N, hN⟩ := eventually_atTop.mp (matrix_linear_eq_of_mvpoly_poly_lem_12 h)
      have h2 := hN (r * (N + 1)) (by nlinarith)
      have h3 := core_arithmetic_eq_lem_7230 N
      rw [core_arithmetic_eq_lem_9538 hW] at h2
      omega
  intro heq
  rcases Nat.eq_zero_or_pos r' with rfl | hr'
  · rw [pow_zero, mul_one] at heq
    rw [heq, core_arithmetic_eq_zero_lem_260 hW] at h_step_hyp_37798
    omega
  · have h2 := (h_eq_hyp_534 r' hr').2
    rw [← heq, core_arithmetic_eq_lem_9538 hW] at h2
    omega

end Arithmetic2.MilnorWood.CoreArithmeticNs52
