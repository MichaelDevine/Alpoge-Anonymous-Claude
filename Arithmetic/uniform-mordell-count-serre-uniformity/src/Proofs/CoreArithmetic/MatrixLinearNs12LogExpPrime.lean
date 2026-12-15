module
public import Proofs.MatrixLinear.MatrixLinearNs12MatrixStruct98
import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
open Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12

private theorem log_exp_prime_lt_lem (Λ : ℝ) (w : Option Nat.Primes) : 0 < bound Λ w := by
  cases w <;> simp [bound, Real.exp_pos]

private theorem log_eq_of_prime_lem (Λ : ℝ) (w : Option Nat.Primes) :
    Real.log (bound Λ w) = w.elim Λ fun _ => 0 := by
  cases w <;> simp [bound]

private theorem log_sum_le_of_prime_lem_40 (card_le_lem_860 : WittSubspaceNs188) (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ)
    (z : ℚ) (hz : z ≠ 0) (ha : (Function.support fun w => Real.log (a w)).Finite)
    (ha' : (Function.support fun w => Real.log (a' w)).Finite)
    (h : ∀ w, 0 < a w ∧ 0 < a' w ∧
      padicNormAbsPrimeDef w z * a w ≤ matrixLinearDef_886 (norm_iff_lem w) N * bound Λ w ^ n * a' w) :
    ∑ᶠ w, Real.log (a w) ≤ Real.log N + n * Λ + ∑ᶠ w, Real.log (a' w) := by
  have h_eq_hyp_3012 := card_le_lem_860
  obtain ⟨zmodDef_48, -, mvpoly_poly_tot_deg_le_lem_206⟩ := card_le_lem_860
  obtain ⟨matrix_linear_eq_lem_13028, hz2, -⟩ := mvpoly_poly_tot_deg_le_lem_206 z hz
  classical
  set S : Finset (Option Nat.Primes) :=
    insert none (ha.toFinset ∪ ha'.toFinset ∪ matrix_linear_eq_lem_13028.toFinset) with hS
  have sub : ∀ {g : Option Nat.Primes → ℝ} (hg : (Function.support g).Finite),
      (Function.support g) ⊆ ↑(hg.toFinset) := fun hg w hw => by simpa using hw
  have s1 : ha.toFinset ⊆ S :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have s2 : ha'.toFinset ⊆ S :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans (Finset.subset_insert _ _)
  have witt_subspace_eq_lem_2272 : matrix_linear_eq_lem_13028.toFinset ⊆ S := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have e1 : ∑ᶠ w, Real.log (a w) = ∑ w ∈ S, Real.log (a w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha).trans (Finset.coe_subset.2 s1))
  have e2 : ∑ᶠ w, Real.log (a' w) = ∑ w ∈ S, Real.log (a' w) :=
    finsum_eq_sum_of_support_subset _ ((sub ha').trans (Finset.coe_subset.2 s2))
  have matrix_linear_eq_lem_9940 : ∑ w ∈ S, Real.log (padicNormAbsPrimeDef w z) = 0 := by
    rw [← hz2]
    exact (finsum_eq_sum_of_support_subset _ ((sub matrix_linear_eq_lem_13028).trans (Finset.coe_subset.2 witt_subspace_eq_lem_2272))).symm
  have hnone : none ∈ S := Finset.mem_insert_self _ _
  have matrix_linear_eq_lem_662 : ∑ w ∈ S, Real.log (matrixLinearDef_886 (norm_iff_lem w) N) = Real.log N := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [CoreArithmeticNs2636.core_arithmetic_eq_of_prime_lem_20 h_eq_hyp_3012]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [CoreArithmeticNs2636.core_arithmetic_eq_of_prime_lem_20 h_eq_hyp_3012]
  have matrix_linear_eq_lem_8308 : ∑ w ∈ S, (n : ℝ) * Real.log (bound Λ w) = n * Λ := by
    rw [Finset.sum_eq_single_of_mem none hnone]
    · simp [log_eq_of_prime_lem]
    · intro w _ hw
      cases w with
      | none => exact absurd rfl hw
      | some q => simp [log_eq_of_prime_lem]
  have loc : ∀ w, Real.log (padicNormAbsPrimeDef w z) + Real.log (a w) ≤
      Real.log (matrixLinearDef_886 (norm_iff_lem w) N) + n * Real.log (bound Λ w) + Real.log (a' w) := by
    intro w
    obtain ⟨h1, h2, h3⟩ := h w
    have hy : 0 < padicNormAbsPrimeDef w z := by rw [← zmodDef_48]; exact (norm_iff_lem w).pos hz
    have hb := log_exp_prime_lt_lem Λ w
    have hl : 0 < padicNormAbsPrimeDef w z * a w := mul_pos hy h1
    have hr := lt_of_lt_of_le hl h3
    have hs : matrixLinearDef_886 (norm_iff_lem w) N ≠ 0 := by
      intro h0; rw [h0] at hr; simp at hr
    have := Real.log_le_log hl h3
    rw [Real.log_mul hy.ne' h1.ne', Real.log_mul (mul_ne_zero hs (pow_ne_zero _ hb.ne')) h2.ne',
      Real.log_mul hs (pow_ne_zero _ hb.ne'), Real.log_pow] at this
    exact this
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ S) => loc w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308] at hsum
  rw [e1, e2]
  linarith

theorem core_arithmetic_eq_lem_12572 : IsMatrixLinearEqPred1938 := by
  intro card_le_lem_860 a a' Λ N n y hy ha ha' h
  have key := log_sum_le_of_prime_lem_40 card_le_lem_860 a a' Λ N n y hy ha ha' h
  have hN : 0 < N := by
    obtain ⟨h1, h2, h3⟩ := h none
    have hy0 : 0 < padicNormAbsPrimeDef none y := by rw [← card_le_lem_860.1]; exact (norm_iff_lem none).pos hy
    have hr := lt_of_lt_of_le (mul_pos hy0 h1) h3
    rw [CoreArithmeticNs2636.core_arithmetic_eq_of_prime_lem_20 card_le_lem_860] at hr
    have hb := log_exp_prime_lt_lem Λ none
    by_contra hN
    replace hN := not_lt.mp hN
    have : N * bound Λ none ^ n * a' none ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hN (pow_pos hb n).le) h2.le
    simp only [Option.elim] at hr
    linarith
  have diff_on_diff_exists_lem_8 := Real.log_le_sub_one_of_pos hN
  linarith

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs12
