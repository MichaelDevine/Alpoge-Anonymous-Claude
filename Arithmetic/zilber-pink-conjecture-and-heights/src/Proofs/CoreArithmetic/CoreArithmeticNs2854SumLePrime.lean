module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticLePart4
public import Proofs.WittSubspace.CoreArithmeticNs2854WittSubspaceEq

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2}

theorem sum_le_of_prime_lem_32 (b : CoreArithmeticStruct330 M T) (G : MatrixLinearNs130 M) {P : ℕ} (hP : P.Prime) (h_le_hyp_8720 : T.MatrixLinearNs P) {K : ℕ}
    (hK : 1 ≤ K) {x : T.Sub Unit} (hx : x ∈ T.L Unit) {φ : ℝ} (hxb : T.Bounded2 x φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), T.convexMeasureDef_562 (b.IsPolynomialRingsExistsPred102 (G.fib (v₀ + P * j))) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), T.convexMeasureDef_562 (b.IsPolynomialRingsExistsPred102 (G.fib (v₁ + P * j))) x +
        2 ^ (K - 1) * (4 * (K + 1) * G.dg) := by
  classical
  have hE : (0 : ℝ) ≤ 2 ^ (K + 1) := by positivity
  have h_finrank_le_hyp_98 : T.o ∈ T.L Unit := by
    have := T.matrix_mem_lem_52 Unit
    rwa [Closed2.matrix_mem_lem_262] at this
  have h_step_hyp_12022 : T.o ∈ T.C Unit := T.prop_fld_1106 Unit h_finrank_le_hyp_98
  have hxC : x ∈ T.C Unit := T.prop_fld_1106 Unit hx
  have prop_fld_1452 : T.tensorPower (-φ) x ∈ T.L Unit := Closed2.tendsto_mem_lem_8 _ hx
  have hon : T.o ≤ T.tensorPower (-φ) x := by
    have h1 : T.tensorPower (-φ) (T.tensorPower φ T.o) ≤ T.tensorPower (-φ) x :=
      (Closed2.submodule_abs_le_lem_32 (-φ) (T.submodule_lt_lem_10 _ _ h_step_hyp_12022) hxC).2 hxb.1
    rwa [← Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_12022, neg_add_cancel, Closed2.convex_measure_mem_lem_46 h_step_hyp_12022] at h1
  have h_le_hyp_6690 : T.tensorPower (-φ) x ≤ T.tensorPower (-(2 ^ (K + 1))) T.o := by
    have h2 : T.tensorPower (-φ) x ≤ T.tensorPower (-φ) (T.tensorPower (-φ) T.o) :=
      (Closed2.submodule_abs_le_lem_32 (-φ) hxC (T.submodule_lt_lem_10 _ _ h_step_hyp_12022)).2 hxb.2
    rw [← Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_12022] at h2
    exact h2.trans (Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_12022)
  have h_supp_eq_hyp_58 : T.o ≤ T.tensorPower (-(2 ^ (K + 1))) T.o := by
    have h3 := Closed2.convex_measure_le_lem_3892 (show -(2 : ℝ) ^ (K + 1) ≤ 0 by linarith) h_step_hyp_12022
    rwa [Closed2.convex_measure_mem_lem_46 h_step_hyp_12022] at h3
  have key : ∀ j : ℕ, T.convexMeasureDef_562 (b.IsPolynomialRingsExistsPred102 (G.fib (v₀ + P * j))) x ≤
      T.convexMeasureDef_562 (b.IsPolynomialRingsExistsPred102 (G.fib (v₁ + P * j))) x +
        tau_2 b (T.tensorPower (-φ) x) (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₀ + P * j) (2 ^ (K + 1)) +
        tau_2 b T.o (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₁ + P * j) (2 ^ (K + 1)) := by
    intro j
    have s₀ := (supp_sum_mem_lem_38 b hE prop_fld_1452 hon h_le_hyp_6690 G (2 ^ (K - 1)) (v₀ + P * j)).2
    have s₁ := (supp_sum_mem_lem_38 b hE prop_fld_1452 hon h_le_hyp_6690 G (2 ^ (K - 1)) (v₁ + P * j)).1
    have p₀ := Closed2.convex_measure_eq_lem_7230 (b.pure (G.fib (v₀ + P * j))).1 hx φ
    have p₁ := Closed2.convex_measure_eq_lem_7230 (b.pure (G.fib (v₁ + P * j))).1 hx φ
    have r₀ := (b.pure (G.fib (v₀ + P * j))).2
    have r₁ := (b.pure (G.fib (v₁ + P * j))).2
    rw [G.convex_measure_ne_zero_lem_90] at r₀ r₁
    rw [r₀] at p₀
    rw [r₁] at p₁
    linarith
  have a₀ := sum_le_of_prime_lem_8 b hP h_le_hyp_8720 hE prop_fld_1452 hon h_le_hyp_6690 G v₀ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have a₁ := sum_le_of_prime_lem_8 b hP h_le_hyp_8720 hE h_finrank_le_hyp_98 le_rfl h_supp_eq_hyp_58 G v₁ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 ^ (K - 1))) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsplit : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * G.dg) =
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) + 2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by ring
  linarith

end AnalyticZeroFree.Field.CoreArithmeticNs2854
