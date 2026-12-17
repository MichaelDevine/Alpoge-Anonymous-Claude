module
public import Proofs.Polynomial.PolyMatrixEnnrealLe
public import Proofs.Polynomial.PolyMatrixPrimeEq

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249 aux_sym_4249.aux_sym_10033

variable {𝔽 : Type} [Field 𝔽] {M : aux_sym_3844.{0} 𝔽} {T : aux_sym_223}

theorem finset_sum_le_of_prime_lem_3 (b : MatrixComapStruct M T) (G : AuxNs427 M) {P : ℕ} (hP : P.Prime) (h_step_31185 : T.AuxNs4 P) {K : ℕ}
    (hK : 1 ≤ K) {x : T.Sub Unit} (hx : x ∈ T.L Unit) {φ : ℝ} (hxb : T.aux_sym_388 x φ)
    (hφ : 2 * φ ≤ 2 ^ (K + 1)) (v₀ v₁ : ℤ) :
    ∑ j ∈ Finset.range (2 ^ (K - 1)), T.aux_sym_6907 (b.aux_sym_2528 (G.fib (v₀ + P * j))) x ≤
      ∑ j ∈ Finset.range (2 ^ (K - 1)), T.aux_sym_6907 (b.aux_sym_2528 (G.fib (v₁ + P * j))) x +
        2 ^ (K - 1) * (4 * (K + 1) * G.dg) := by
  classical
  have hE : (0 : ℝ) ≤ 2 ^ (K + 1) := by positivity
  have h_step_31796 : T.o ∈ T.L Unit := by
    have := T.aux_sym_2712 Unit
    rwa [aux_sym_223.aux_eq_lem_16223] at this
  have h_step_10594 : T.o ∈ T.C Unit := T.fld_1412 Unit h_step_31796
  have hxC : x ∈ T.C Unit := T.fld_1412 Unit hx
  have aux_sym_6924 : T.aux_sym_9569 (-φ) x ∈ T.L Unit := aux_sym_223.aux_mem_lem_1060 _ hx
  have hon : T.o ≤ T.aux_sym_9569 (-φ) x := by
    have h1 : T.aux_sym_9569 (-φ) (T.aux_sym_9569 φ T.o) ≤ T.aux_sym_9569 (-φ) x :=
      (aux_sym_223.aux_sym_4375 (-φ) (T.aux_sym_7336 _ _ h_step_10594) hxC).2 hxb.1
    rwa [← aux_sym_223.aux_lem_19528 _ _ h_step_10594, neg_add_cancel, aux_sym_223.aux_eq_lem_845 h_step_10594] at h1
  have h_step_23960 : T.aux_sym_9569 (-φ) x ≤ T.aux_sym_9569 (-(2 ^ (K + 1))) T.o := by
    have h2 : T.aux_sym_9569 (-φ) x ≤ T.aux_sym_9569 (-φ) (T.aux_sym_9569 (-φ) T.o) :=
      (aux_sym_223.aux_sym_4375 (-φ) hxC (T.aux_sym_7336 _ _ h_step_10594)).2 hxb.2
    rw [← aux_sym_223.aux_lem_19528 _ _ h_step_10594] at h2
    exact h2.trans (aux_sym_223.aux_sym_9837 (by linarith) h_step_10594)
  have h_step_49727 : T.o ≤ T.aux_sym_9569 (-(2 ^ (K + 1))) T.o := by
    have h3 := aux_sym_223.aux_sym_9837 (show -(2 : ℝ) ^ (K + 1) ≤ 0 by linarith) h_step_10594
    rwa [aux_sym_223.aux_eq_lem_845 h_step_10594] at h3
  have key : ∀ j : ℕ, T.aux_sym_6907 (b.aux_sym_2528 (G.fib (v₀ + P * j))) x ≤
      T.aux_sym_6907 (b.aux_sym_2528 (G.fib (v₁ + P * j))) x +
        aux_sym_358 b (T.aux_sym_9569 (-φ) x) (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₀ + P * j) (2 ^ (K + 1)) +
        aux_sym_358 b T.o (2 ^ (K + 1)) G (2 ^ (K - 1) + 1) (v₁ + P * j) (2 ^ (K + 1)) := by
    intro j
    have s₀ := (aux_lem_20450 b hE aux_sym_6924 hon h_step_23960 G (2 ^ (K - 1)) (v₀ + P * j)).2
    have s₁ := (aux_lem_20450 b hE aux_sym_6924 hon h_step_23960 G (2 ^ (K - 1)) (v₁ + P * j)).1
    have p₀ := aux_sym_223.aux_eq_lem_15594 (b.pure (G.fib (v₀ + P * j))).1 hx φ
    have p₁ := aux_sym_223.aux_eq_lem_15594 (b.pure (G.fib (v₁ + P * j))).1 hx φ
    have r₀ := (b.pure (G.fib (v₀ + P * j))).2
    have r₁ := (b.pure (G.fib (v₁ + P * j))).2
    rw [G.aux_sym_5305] at r₀ r₁
    rw [r₀] at p₀
    rw [r₁] at p₁
    linarith
  have a₀ := finset_sum_le_of_prime_lem_2 b hP h_step_31185 hE aux_sym_6924 hon h_step_23960 G v₀ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have a₁ := finset_sum_le_of_prime_lem_2 b hP h_step_31185 hE h_step_31796 le_rfl h_step_49727 G v₁ hK (N := 2 ^ (K - 1) + 1) (Nat.le_succ _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 ^ (K - 1))) => key j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsplit : (2 : ℝ) ^ (K - 1) * (4 * (K + 1) * G.dg) =
      2 ^ (K - 1) * (2 * (K + 1) * G.dg) + 2 ^ (K - 1) * (2 * (K + 1) * G.dg) := by ring
  linarith

end aux_sym_9833.Field.AuxNs4887
