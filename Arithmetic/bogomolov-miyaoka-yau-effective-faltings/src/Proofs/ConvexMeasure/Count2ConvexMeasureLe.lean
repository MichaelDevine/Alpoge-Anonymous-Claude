import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

theorem convex_measure_le_lem_3948 (n : ℕ) :
    ∀ (f g : ℕ → ℤ) (m₀ : ℕ), (∀ k, m₀ ≤ k → f k = g k) →
      ∀ k, m₀ ≤ k → (fwdDiff 1)^[n] f k = (fwdDiff 1)^[n] g k := by
  induction n with
  | zero => intro f g m₀ h k hk; exact h k hk
  | succ n ih =>
    intro f g m₀ h k hk
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine ih _ _ m₀ (fun j hj => ?_) k hk
    simp only [fwdDiff]
    rw [h j hj, h (j + 1) (by omega)]

theorem abs_ne_zero_lem_228 : IsMatrixLinearEqPred1072 := by
  intro l sc n
  induction n with
  | zero =>
    intro X _ U B _ _
    simp only [polynomial_rings_exists_of_prime_lem, Filter.eventually_pure]
    intro m _
    rw [(l.line 0).2.2.2.1 X U]
    rfl
  | succ n ih =>
    intro X _ U B hU hB
    have polynomial_rings_eq_lem_5442 : ∀ᵐ a : Space2 (n + 1 + 1), (U.slice a).Δ ≠ 0 := (l.slice _ X U hU).1
    have mvpoly_poly_supp_mem_lem_114 : ∀ᵐ a : Space2 (n + 1 + 1), ∀ m : ℕ, 1 ≤ m →
        dim (U.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • U.α)) =
          dim (U.matrix_linear_eventually_lem_2 (B + (m : ℝ) • U.α)) +
            dim ((U.slice a).matrix_linear_eventually_lem_2 (B + (m : ℝ) • (U.slice a).α)) := by
      rw [ae_all_iff]
      intro m
      by_cases hm : 1 ≤ m
      · filter_upwards [sc (n + 1) X U B m hU hB hm] with a ha _ using ha
      · exact Filter.Eventually.of_forall fun a h => absurd h hm
    rw [polynomial_rings_exists_of_prime_lem, Filter.eventually_bind]
    filter_upwards [polynomial_rings_eq_lem_5442, mvpoly_poly_supp_mem_lem_114] with a ha hc
    obtain ⟨mvpoly_poly_submodule_exists_lem_6, -, -, -, h_supp_mem_hyp_54, -, -⟩ := (l.slice _ X U hU).2 a ha
    rw [Filter.eventually_map]
    filter_upwards [ih X (U.slice a) B mvpoly_poly_submodule_exists_lem_6 (h_supp_mem_hyp_54 B hB)] with L hL
    intro m hm
    rw [← (l.line n).2.2.2.2.1 X U a L, ← hL m hm, Function.iterate_succ_apply]
    refine convex_measure_le_lem_3948 n _ _ 1 (fun k hk => ?_) m hm
    simp only [fwdDiff]
    rw [hc k hk]
    push_cast
    ring

end Arithmetic2.MilnorWood.Count2
