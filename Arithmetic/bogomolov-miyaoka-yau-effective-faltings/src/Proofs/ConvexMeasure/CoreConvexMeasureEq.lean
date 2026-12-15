import Proofs.PolynomialRings.MilnorWoodComp

open MeasureTheory Set Filter Topology

namespace Arithmetic2.MilnorWood.Core

section
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma convex_measure_eq_zero_lem_574 {U : MatrixLinearNs626 X n} {f : X → ℂ} {x : X} {m : ℕ} (hx : x ∈ U.Ω)
    (hm : 0 < m) (h : U.VanishesAt f x m) : f x = 0 := by
  obtain ⟨C, hC⟩ := h
  have hle := hC.self_of_nhdsWithin hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at hle
  exact norm_le_zero_iff.mp hle

private lemma convex_measure_exists_lem_236 (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs134) {U : MatrixLinearNs626 X n} (hU : U.IsMatrixLinearEqPred1430)
    {φ : X → ℝ} {σ : X → ℂ} (hσ : σ ∈ U.core_arithmetic_eq_lem_244 φ) (h_le_hyp_11494 : σ ≠ 0) {S : Set X} (hS : S ⊆ U.Ω)
    (hvol : volume (U.p '' S) ≠ 0) : ∃ w ∈ S, σ w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hx : ∃ x ∈ U.Ω, σ x ≠ 0 := by
    by_contra h
    push Not at h
    apply h_le_hyp_11494
    funext x
    by_cases hx : x ∈ U.Ω
    · exact h x hx
    · exact hσ.2.1 x hx
  have h_step_hyp_34084 := ((witt_subspace_eq_of_mvpoly_poly_lem_350.deriv_sum_eq_of_analytic_lem n X U hU.1).2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hx).2
  exact hvol (measure_mono_null (image_mono (t := {x ∈ U.Ω | σ x = 0}) fun w hw => ⟨hS hw, hcon w hw⟩) h_step_hyp_34084)

end

theorem convex_measure_eq_lem_7392 : IsMatrixLinearEqPred1890 := by
  classical
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 _ hbound n c μ t X _ U Λ hU hΛ hμ ht hvol
  let Chain : ℕ → Prop := fun r => ∃ x : Fin r → X, ∀ i, x i ∈ U.Ω ∧ U.ConvexMeasureNs280 c (x i) (t * μ) ∧
    ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.core_arithmetic_eq_lem_244 ((k : ℝ) • Λ), σ (x i) ≠ 0 ∧ ∀ j < i, U.VanishesAt σ (x j) (k * μ)
  set N := ⌈U.convex_measure_eq_lem_7024 (Λ + (c / t : ℝ) • U.α)⌉₊
  have hle : ∀ r, Chain r → r ≤ N := by
    rintro r ⟨x, hx⟩
    have hb := hbound n c μ t r X U Λ x hU hΛ ht hx
    have deriv_coeff_nat_deg_le_lem_6 : (1 : ℝ) ≤ (μ : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast hμ)
    have hr : (r : ℝ) ≤ N :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg r) deriv_coeff_nat_deg_le_lem_6) (hb.trans (Nat.le_ceil _))
    exact_mod_cast hr
  have h0 : Chain 0 := ⟨Fin.elim0, fun i => i.elim0⟩
  obtain ⟨r, h_step_hyp_22344⟩ : ∃ r, r = Nat.findGreatest Chain N := ⟨_, rfl⟩
  have hr : Chain r := h_step_hyp_22344 ▸ Nat.findGreatest_spec (Nat.zero_le N) h0
  obtain ⟨x, hx⟩ := hr
  refine ⟨r, x, ?_, fun i => (hx i).1, hbound n c μ t r X U Λ x hU hΛ ht hx, ?_⟩
  · intro i j hij
    by_contra coeff_ne_zero_of_val_lem
    have key : ∀ a b : Fin r, a < b → x a ≠ x b := by
      intro a b hab heq
      obtain ⟨-, -, k, hk, σ, -, h_step_hyp_22900, h_mem_hyp_1406⟩ := hx b
      have := convex_measure_eq_zero_lem_574 (hx a).1 (Nat.mul_pos hk hμ) (h_mem_hyp_1406 a hab)
      exact h_step_hyp_22900 (heq ▸ this)
    rcases lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ core_arithmetic_eq_lem_7230
    by_contra h_le_hyp_11494
    obtain ⟨w, ⟨h_step_hyp_51586, h_ideal_hyp_148⟩, hw⟩ :=
      convex_measure_exists_lem_236 witt_subspace_eq_of_mvpoly_poly_lem_350 hU hσ h_le_hyp_11494 (fun w hw => hw.1) hvol
    have hnext : Chain (r + 1) := by
      refine ⟨fun i => if h : (i : ℕ) < r then x ⟨i, h⟩ else w, fun i => ?_⟩
      by_cases hi : (i : ℕ) < r
      · obtain ⟨hm, hj, k', hk', σ', hσ', coeff_ne_zero_of_val_lem, h_mem_hyp_1406⟩ := hx ⟨i, hi⟩
        simp only [hi, ↓reduceDIte]
        refine ⟨hm, hj, k', hk', σ', hσ', coeff_ne_zero_of_val_lem, fun j hj => ?_⟩
        have hji : (j : ℕ) < i := hj
        have h_le_hyp_10940 : (j : ℕ) < r := hji.trans hi
        simp only [h_le_hyp_10940, ↓reduceDIte]
        exact h_mem_hyp_1406 ⟨j, h_le_hyp_10940⟩ hji
      · simp only [hi, ↓reduceDIte]
        refine ⟨h_step_hyp_51586, h_ideal_hyp_148, k, hk, σ, hσ, hw, fun j hj => ?_⟩
        have h_le_hyp_10940 : (j : ℕ) < r := lt_of_lt_of_le hj (Nat.lt_succ_iff.mp i.isLt)
        simp only [h_le_hyp_10940, ↓reduceDIte]
        exact core_arithmetic_eq_lem_7230 ⟨j, h_le_hyp_10940⟩
    exact Nat.findGreatest_is_greatest (h_step_hyp_22344 ▸ Nat.lt_succ_self r) (hle _ hnext) hnext

end Arithmetic2.MilnorWood.Core
