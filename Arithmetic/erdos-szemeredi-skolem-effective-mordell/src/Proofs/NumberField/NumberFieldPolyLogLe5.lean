import Mathlib.LinearAlgebra.Lagrange
import Proofs.NumberField.NumberFieldPlaceFinrankLt7
import Proofs.NumberField.NumberFieldFinrankLogLt3
import Proofs.NumberField.NumberFieldFinrankEq
import Proofs.General.AuxLemmas1002

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

private theorem log_le_lem_865 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem le_of_number_field_lem_115 {K : Type} [Field K] [NumberField K] (z : ℤ) :
    numberFieldDef_78 (z : K) ≤ |(z : ℝ)| := by
  have h1 := (aux_lem_11096 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  linarith

private theorem le_of_number_field_lem_11 {K : Type} [Field K] [NumberField K] (m : ℕ) :
    numberFieldDef_78 (m : K) ≤ m := by
  have h := le_of_number_field_lem_115 (K := K) (m : ℤ)
  simpa using h

private theorem le_of_number_field_lem_38 {K : Type} [Field K] [NumberField K] (m : ℕ) :
    numberFieldDef_78 (-(m : K)) ≤ m := by
  have h := le_of_number_field_lem_115 (K := K) (-(m : ℤ))
  simpa using h

private theorem le_of_number_field_lem_96 {K : Type} [Field K] [NumberField K] (a b : K) :
    numberFieldDef_78 (a * b) ≤ numberFieldDef_78 a + numberFieldDef_78 b :=
  (aux_lem_31187 aux_lem_2895 K a b).1

private theorem log_le_of_number_field_lem_10 {K : Type} [Field K] [NumberField K] (a b : K) :
    numberFieldDef_78 (a + b) ≤ numberFieldDef_78 a + numberFieldDef_78 b + Real.log 2 :=
  (aux_lem_31187 aux_lem_2895 K a b).2

private theorem eq_of_number_field_lem_38 {K : Type} [Field K] [NumberField K] (a : K) (l : ℕ) :
    numberFieldDef_78 (a ^ l) = l * numberFieldDef_78 a := by
  have h := aux_lem_11454 aux_lem_2895 K a (l : ℤ)
  simpa using h

private theorem eq_of_number_field_lem_6 {K : Type} [Field K] [NumberField K] (a : K) :
    numberFieldDef_78 a⁻¹ = numberFieldDef_78 a := by
  simpa using aux_lem_11454 aux_lem_2895 K a (-1)

def auxDef_233 (E h n : ℕ) : ℕ := (E + 1) * (h + E * n + 1)

theorem eval_le_of_number_field_poly_lem {K : Type} [Field K] [NumberField K] {p : K[X]} {E h n j : ℕ}
    (aux_sym_8921 : p.natDegree ≤ E) (hh : ∀ l, numberFieldDef_78 (p.coeff l) ≤ h) (hj : j ≤ n) :
    numberFieldDef_78 (p.eval (j : K)) ≤ auxDef_233 E h n := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le aux_sym_8921)]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h_step_12338 : ∀ l ∈ Finset.range (E + 1),
      numberFieldDef_78 (p.coeff l * (j : K) ^ l) ≤ (h : ℝ) + E * n := by
    intro l hl
    have hl' : (l : ℝ) ≤ E := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := le_of_number_field_lem_96 (p.coeff l) ((j : K) ^ l)
    rw [eq_of_number_field_lem_38] at h1
    have h2 := le_of_number_field_lem_11 (K := K) j
    have h3 : (l : ℝ) * numberFieldDef_78 (j : K) ≤ E * n :=
      mul_le_mul hl' (h2.trans hj') ((aux_lem_11096 K).2.2.1 _) (Nat.cast_nonneg E)
    linarith [hh l]
  have hsum := (aux_lem_11096 K).1 ℕ (Finset.range (E + 1))
    (fun l => p.coeff l * (j : K) ^ l)
  have hle := Finset.sum_le_sum h_step_12338
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have aux_sym_5417 : ((E : ℝ) + 1) * Real.log 2 ≤ (E : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_le_lem_865
  unfold auxDef_233
  push_cast at hle hsum ⊢
  linarith

private theorem card_coeff_le_of_number_field_lem {K : Type} [Field K] [NumberField K]
    (n : ℕ) (S : Finset ℕ) :
    (∀ l ∈ S, l ≤ n) → ∀ t, numberFieldDef_78 ((∏ l ∈ S, (X - C (l : K))).coeff t) ≤
      3 ^ S.card * ((n : ℝ) + 1) := by
  have h0 : numberFieldDef_78 (0 : K) ≤ 0 := by
    simpa using (aux_lem_11096 K).1 Unit ∅ fun _ => (0 : K)
  induction S using Finset.induction_on with
  | empty =>
    intro _ t
    have h1 : numberFieldDef_78 (1 : K) ≤ 0 := by
      simpa using (aux_lem_11096 K).2.1 Unit ∅ fun _ => (0 : K)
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
    have aux_sym_2568 : (n : ℝ) + 1 ≤ 3 ^ S.card * ((n : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h_step_52942 : numberFieldDef_78 ((X * ∏ l ∈ S, (X - C (l : K))).coeff t) ≤
        3 ^ S.card * ((n : ℝ) + 1) := by
      cases t with
      | zero => rw [coeff_X_mul_zero]; exact h0.trans hF
      | succ t => rw [coeff_X_mul]; exact ih hS' t
    have aux_sym_8282 : ((X - C (a : K)) * ∏ l ∈ S, (X - C (l : K))).coeff t =
        (X * ∏ l ∈ S, (X - C (l : K))).coeff t +
          (-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      ring
    rw [aux_sym_8282]
    have h1 := log_le_of_number_field_lem_10 ((X * ∏ l ∈ S, (X - C (l : K))).coeff t)
      ((-(a : K)) * (∏ l ∈ S, (X - C (l : K))).coeff t)
    have h2 := le_of_number_field_lem_96 (-(a : K)) ((∏ l ∈ S, (X - C (l : K))).coeff t)
    have h3 := le_of_number_field_lem_38 (K := K) a
    have h4 := ih hS' t
    have aux_sym_5417 := log_le_lem_865
    linarith

def auxDef_10904 (n H : ℕ) : ℕ :=
  (n + 1) * (H + (n + 1) * n + 3 ^ (n + 1) * (n + 1) + 1)

theorem coeff_le_of_number_field_poly_lem_4 {K : Type} [Field K] [NumberField K] {q : K[X]} {n H : ℕ}
    (aux_sym_8921 : q.natDegree ≤ n) (aux_sym_1515 : ∀ j ≤ n, numberFieldDef_78 (q.eval (j : K)) ≤ H) (t : ℕ) :
    numberFieldDef_78 (q.coeff t) ≤ auxDef_10904 n H := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => (j : K)) (Finset.range (n + 1) : Set ℕ) :=
    fun a _ b _ hab => Nat.cast_injective hab
  have h_step_13311 : q.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range, degree_lt_iff_coeff_zero]
    intro m hm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hq := Lagrange.eq_interpolate hinj h_step_13311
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
  have h_step_12338 : ∀ j ∈ Finset.range (n + 1), numberFieldDef_78 (q.eval (j : K) *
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
    have h_step_24792 : (((Finset.range (n + 1)).erase j).card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
    have hc : numberFieldDef_78 (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) ≤
        (n + 1) * n := by
      have hp := (aux_lem_11096 K).2.1 ℕ ((Finset.range (n + 1)).erase j)
        (fun l => ((j : K) - l)⁻¹)
      have hl : ∀ l ∈ (Finset.range (n + 1)).erase j, numberFieldDef_78 (((j : K) - l)⁻¹) ≤ n := by
        intro l hl
        rw [eq_of_number_field_lem_6]
        have h1 := le_of_number_field_lem_115 (K := K) ((j : ℤ) - l)
        push_cast at h1
        have hl' : (l : ℝ) ≤ n := by exact_mod_cast hmem l hl
        have hab : |(j : ℝ) - l| ≤ n :=
          abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)],
            by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩
        linarith
      have aux_sym_4074 := Finset.sum_le_sum hl
      beta_reduce at hp aux_sym_4074
      rw [Finset.sum_const, nsmul_eq_mul] at aux_sym_4074
      have h3 : (((Finset.range (n + 1)).erase j).card : ℝ) * n ≤ (n + 1) * n :=
        mul_le_mul_of_nonneg_right h_step_24792 (Nat.cast_nonneg n)
      linarith
    have hP := card_coeff_le_of_number_field_lem (K := K) n ((Finset.range (n + 1)).erase j)
      hmem t
    have aux_sym_5406 : (3 : ℝ) ^ ((Finset.range (n + 1)).erase j).card ≤ 3 ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) hcard
    have hP' : numberFieldDef_78 ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t) ≤
        3 ^ (n + 1) * ((n : ℝ) + 1) :=
      hP.trans (mul_le_mul_of_nonneg_right aux_sym_5406 (by positivity))
    have h1 := le_of_number_field_lem_96 (q.eval (j : K))
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h2 := le_of_number_field_lem_96 (∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹)
      ((∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t)
    have h3 := aux_sym_1515 j hjn
    linarith
  have hsum := (aux_lem_11096 K).1 ℕ (Finset.range (n + 1)) (fun j => q.eval (j : K) *
      ((∏ l ∈ (Finset.range (n + 1)).erase j, ((j : K) - l)⁻¹) *
        (∏ l ∈ (Finset.range (n + 1)).erase j, (X - C (l : K))).coeff t))
  have hle := Finset.sum_le_sum h_step_12338
  beta_reduce at hsum hle
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle hsum
  have aux_sym_5417 : ((n : ℝ) + 1) * Real.log 2 ≤ (n : ℝ) + 1 :=
    mul_le_of_le_one_right (by positivity) log_le_lem_865
  unfold auxDef_10904
  push_cast at hle hsum ⊢
  linarith

end aux_sym_5167.AuxNs191.AuxNs80
