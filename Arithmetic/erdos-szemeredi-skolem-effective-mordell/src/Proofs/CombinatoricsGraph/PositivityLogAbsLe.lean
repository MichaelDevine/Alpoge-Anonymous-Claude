import Mathlib.LinearAlgebra.Lagrange
import Proofs.WittSubspace.Subspace2LogHeightFinrank
import Proofs.AbelianHeights.Subspace2FinrankLt16
import Proofs.AbelianHeights.Subspace2LogHeightFinrank
import Proofs.AbelianHeights.Subspace2LogHeightEq

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

private theorem log_abs_le_lem_198 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem abs_le_lem_2156 {K : Type} [Field K] [NumberField K] (z : ℤ) :
    wittSubspaceDef_416 (z : K) ≤ |(z : ℝ)| := by
  have h1 := (witt_subspace_eq_lem_1154 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  linarith

private theorem combinatorics_graph_le_lem_236 {K : Type} [Field K] [NumberField K] (m : ℕ) :
    wittSubspaceDef_416 (m : K) ≤ m := by
  have h := abs_le_lem_2156 (K := K) (m : ℤ)
  simpa using h

private theorem combinatorics_graph_le_lem_946 {K : Type} [Field K] [NumberField K] (m : ℕ) :
    wittSubspaceDef_416 (-(m : K)) ≤ m := by
  have h := abs_le_lem_2156 (K := K) (-(m : ℤ))
  simpa using h

private theorem combinatorics_graph_le_lem_2252 {K : Type} [Field K] [NumberField K] (a b : K) :
    wittSubspaceDef_416 (a * b) ≤ wittSubspaceDef_416 a + wittSubspaceDef_416 b :=
  (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248 K a b).1

private theorem log_le_lem_384 {K : Type} [Field K] [NumberField K] (a b : K) :
    wittSubspaceDef_416 (a + b) ≤ wittSubspaceDef_416 a + wittSubspaceDef_416 b + Real.log 2 :=
  (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248 K a b).2

private theorem combinatorics_graph_eq_lem_3656 {K : Type} [Field K] [NumberField K] (a : K) (l : ℕ) :
    wittSubspaceDef_416 (a ^ l) = l * wittSubspaceDef_416 a := by
  have h := log_height_eq_lem_18 abelian_heights_eq_lem_248 K a (l : ℤ)
  simpa using h

private theorem combinatorics_graph_eq_lem_516 {K : Type} [Field K] [NumberField K] (a : K) :
    wittSubspaceDef_416 a⁻¹ = wittSubspaceDef_416 a := by
  simpa using log_height_eq_lem_18 abelian_heights_eq_lem_248 K a (-1)

def IsCoeffNatDegLePred (E h n : ℕ) : ℕ := (E + 1) * (h + E * n + 1)

theorem combinatorics_graph_le_of_coeff_nat_deg_lem {K : Type} [Field K] [NumberField K] {p : K[X]} {E h n j : ℕ}
    (IsPolyCoeffNatDegLePred6 : p.natDegree ≤ E) (hh : ∀ l, wittSubspaceDef_416 (p.coeff l) ≤ h) (hj : j ≤ n) :
    wittSubspaceDef_416 (p.eval (j : K)) ≤ IsCoeffNatDegLePred E h n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6)]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h_abs_hyp_36 : ∀ l ∈ Finset.range (E + 1),
      wittSubspaceDef_416 (p.coeff l * (j : K) ^ l) ≤ (h : ℝ) + E * n := by
    intro l hl
    have hl' : (l : ℝ) ≤ E := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := combinatorics_graph_le_lem_2252 (p.coeff l) ((j : K) ^ l)
    rw [combinatorics_graph_eq_lem_3656] at h1
    have h2 := combinatorics_graph_le_lem_236 (K := K) j
    have h3 : (l : ℝ) * wittSubspaceDef_416 (j : K) ≤ E * n :=
      mul_le_mul hl' (h2.trans hj') ((witt_subspace_eq_lem_1154 K).2.2.1 _) (Nat.cast_nonneg E)
    linarith [hh l]
  have hsum := (witt_subspace_eq_lem_1154 K).1 ℕ (Finset.range (E + 1))
    (fun l => p.coeff l * (j : K) ^ l)
  have hle := Finset.sum_le_sum h_abs_hyp_36
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have diff_on_diff_exists_lem_8 : ((E : ℝ) + 1) * Real.log 2 ≤ (E : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_abs_le_lem_198
  unfold IsCoeffNatDegLePred
  push_cast at hle hsum ⊢
  linarith

private theorem card_coeff_prod_le_lem_10 {K : Type} [Field K] [NumberField K]
    (n : ℕ) (S : Finset ℕ) :
    (∀ l ∈ S, l ≤ n) → ∀ t, wittSubspaceDef_416 ((∏ l ∈ S, (X - C (l : K))).coeff t) ≤
      3 ^ S.card * ((n : ℝ) + 1) := by
  have h0 : wittSubspaceDef_416 (0 : K) ≤ 0 := by
    simpa using (witt_subspace_eq_lem_1154 K).1 Unit ∅ fun _ => (0 : K)
  induction S using Finset.induction_on with
  | empty =>
    intro _ t
    have h1 : wittSubspaceDef_416 (1 : K) ≤ 0 := by
      simpa using (witt_subspace_eq_lem_1154 K).2.1 Unit ∅ fun _ => (0 : K)
    have hn : (0 : ℝ) ≤ 3 ^ (∅ : Finset ℕ).card * ((n : ℝ) + 1) := by positivity
    rw [Finset.prod_empty, coeff_one]
    split_ifs
    · linarith
    · linarith
  | insert a S ha ih =>
    intro hS t
    have hS' : ∀ l ∈ S, l ≤ n := fun l hl => hS l (Finset.mem_insert_of_mem hl)
    have han : (a : ℝ) ≤ n := by exact_mod_cast hS a (Finset.mem_insert_self a S)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hF : 0 ≤ (3 : ℝ) ^ S.card * ((n : ℝ) + 1) := by positivity
    have val_fld_1424 : (n : ℝ) + 1 ≤ 3 ^ S.card * ((n : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h_le_hyp_14620 : wittSubspaceDef_416 ((X * ∏ l ∈ S, (X - C (l : K))).coeff t) ≤
        3 ^ S.card * ((n : ℝ) + 1) := by
      cases t with
      | zero => rw [coeff_X_mul_zero]; exact h0.trans hF
      | succ t => rw [coeff_X_mul]; exact ih hS' t
    have matrix_linear_eq_lem_10524 : ((X - C (a : K)) * ∏ l ∈ S, (X - C (l : K))).coeff t =
        (X * ∏ l ∈ S, (X - C (l : K))).coeff t +
          (-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      ring
    rw [matrix_linear_eq_lem_10524]
    have h1 := log_le_lem_384 ((X * ∏ l ∈ S, (X - C (l : K))).coeff t)
      ((-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t)
    have h2 := combinatorics_graph_le_lem_2252 (-(a : K)) ((∏ l ∈ S, (X - C (l : K))).coeff t)
    have h3 := combinatorics_graph_le_lem_946 (K := K) a
    have h4 := ih hS' t
    have diff_on_diff_exists_lem_8 := log_abs_le_lem_198
    linarith

def IsCoeffNatDegLePred10 (n H : ℕ) : ℕ :=
  (n + 1) * (H + (n + 1) * n + 3 ^ (n + 1) * (n + 1) + 1)

theorem coeff_le_of_nat_deg_lem_8 {K : Type} [Field K] [NumberField K] {q : K[X]} {n H : ℕ}
    (IsPolyCoeffNatDegLePred6 : q.natDegree ≤ n) (zmodDef_48 : ∀ j ≤ n, wittSubspaceDef_416 (q.eval (j : K)) ≤ H) (t : ℕ) :
    wittSubspaceDef_416 (q.coeff t) ≤ IsCoeffNatDegLePred10 n H := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => (j : K)) (Finset.range (n + 1) : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  have h_finrank_le_hyp_42 : q.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hq := Lagrange.eq_interpolate hinj h_finrank_le_hyp_42
  have hbasis : ∀ j, Lagrange.basis (Finset.range (n + 1)) (fun j : ℕ => (j : K)) j =
      C (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        ∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K)) := by
    intro j
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have hcoeff : q.coeff t = ∑ j ∈ Finset.range (n + 1), q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) := by
    conv_lhs => rw [hq]
    rw [Lagrange.interpolate_apply, finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hbasis j, coeff_C_mul, coeff_C_mul]
  rw [hcoeff]
  have h_abs_hyp_36 : ∀ j ∈ Finset.range (n + 1), wittSubspaceDef_416 (q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)) ≤
      (H : ℝ) + (n + 1) * n + 3 ^ (n + 1) * (n + 1) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hjn
    have hmem : ∀ l ∈ (Finset.range (n + 1)).erase j, l ≤ n := fun l hl =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hl))
    have hcard : ((Finset.range (n + 1)).erase j).card ≤ n + 1 :=
      Finset.card_erase_le.trans (Finset.card_range _).le
    have h_card_le_hyp_198 : (((Finset.range (n + 1)).erase j).card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
    have hc : wittSubspaceDef_416 (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) ≤
        (n + 1) * n := by
      have hp := (witt_subspace_eq_lem_1154 K).2.1 ℕ ((Finset.range (n + 1)).erase j)
        (fun l => ((j : K) - l)⁻¹)
      have hl : ∀ l ∈ (Finset.range (n + 1)).erase j, wittSubspaceDef_416 (((j : K) - l)⁻¹) ≤ n := by
        intro l hl
        rw [combinatorics_graph_eq_lem_516]
        have h1 := abs_le_lem_2156 (K := K) ((j : ℤ) - l)
        push_cast at h1
        have hl' : (l : ℝ) ≤ n := by exact_mod_cast hmem l hl
        have hab : |(j : ℝ) - l| ≤ n :=
          abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)],
            by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
        linarith
      have det_eq_lem_132 := Finset.sum_le_sum hl
      beta_reduce at hp det_eq_lem_132
      rw [Finset.sum_const, nsmul_eq_mul] at det_eq_lem_132
      have h3 : (((Finset.range (n + 1)).erase j).card : ℝ) * n ≤ (n + 1) * n :=
        mul_le_mul_of_nonneg_right h_card_le_hyp_198 (Nat.cast_nonneg n)
      linarith
    have hP := card_coeff_prod_le_lem_10 (K := K) n ((Finset.range (n + 1)).erase j)
      hmem t
    have deriv_coeff_nat_deg_le_lem_6 : (3 : ℝ) ^ ((Finset.range (n + 1)).erase j).card ≤ 3 ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hP' : wittSubspaceDef_416 ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) ≤
        3 ^ (n + 1) * ((n : ℝ) + 1) :=
      hP.trans (mul_le_mul_of_nonneg_right deriv_coeff_nat_deg_le_lem_6 (by positivity))
    have h1 := combinatorics_graph_le_lem_2252 (q.eval (j : K))
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h2 := combinatorics_graph_le_lem_2252 (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹)
      ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h3 := zmodDef_48 j hjn
    linarith
  have hsum := (witt_subspace_eq_lem_1154 K).1 ℕ (Finset.range (n + 1)) (fun j => q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t))
  have hle := Finset.sum_le_sum h_abs_hyp_36
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have diff_on_diff_exists_lem_8 : ((n : ℝ) + 1) * Real.log 2 ≤ (n : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_abs_le_lem_198
  unfold IsCoeffNatDegLePred10
  push_cast at hle hsum ⊢
  linarith

end Arithmetic2.Roth.Positivity
