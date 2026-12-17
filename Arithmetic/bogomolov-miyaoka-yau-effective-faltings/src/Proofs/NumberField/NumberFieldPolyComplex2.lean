import Proofs.NumberField.NumberFieldPlacePolyEq9
import Proofs.NumberField.NumberFieldPolyAlgHomEq3

noncomputable section

open NumberField Module Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_6479
open aux_sym_279

namespace AuxNs3844

def lift (n : ℕ) (t : ℂ) : ℂ[X] := X ^ n * (1 + X) - C t * (1 - X)

def complexDef_223 (z : ℂ) : ℂ := (1 + z ^ 2) / (1 - z ^ 2)

theorem complex_prod_eq_lem_8 {n : ℕ} (hn : 0 < n) (t : ℂ) :
    ∃ z : Fin (n + 1) → ℂ, lift n t = ∏ i, (X - C (z i)) := by
  have h : lift n t = X ^ (n + 1) + (X ^ n - C t * (1 - X)) := by unfold lift; ring
  have hlt : (X ^ n - C t * (1 - X) : ℂ[X]).degree < (n + 1 : ℕ) := by
    have : (X ^ n - C t * (1 - X) : ℂ[X]).natDegree ≤ n := by
      compute_degree
      omega
    exact (degree_le_of_natDegree_le this).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  refine prod_eq_of_poly_lem_4 (h ▸ monic_X_pow_add hlt) (IsAlgClosed.splits _) ?_
  rw [h, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

variable {n : ℕ} {t : ℂ} {z : Fin (n + 1) → ℂ}

theorem prod_eq_of_complex_lem_15 (hz : lift n t = ∏ i, (X - C (z i))) (x : ℂ) :
    ∏ i, (x - z i) = x ^ n * (1 + x) - t * (1 - x) := by
  simpa [lift, eval_prod] using (congrArg (eval x) hz).symm

theorem aux_sym_9206 (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    z i ^ n * (1 + z i) = t * (1 - z i) := by
  rw [← sub_eq_zero, ← prod_eq_of_complex_lem_15 hz]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem norm_prod_eq_lem_5 (hn : 0 < n) (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖z i‖ = ‖t‖ := by
  simpa [hn.ne'] using congrArg norm (prod_eq_of_complex_lem_15 hz 0)

theorem norm_prod_eq_lem_2 (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖1 - z i‖ = 2 := by
  have h := congrArg norm (prod_eq_of_complex_lem_15 hz 1)
  rw [norm_prod] at h
  rw [h]
  norm_num

theorem norm_prod_eq_lem_6 (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖1 + z i‖ = 2 * ‖t‖ := by
  have h := congrArg norm (prod_eq_of_complex_lem_15 hz (-1))
  rw [norm_prod] at h
  rw [Finset.prod_congr rfl fun i _ => (norm_neg (1 + z i)).symm]
  simp only [neg_add', h]
  norm_num [mul_comm]

theorem norm_prod_eq_lem_4 (hz : lift n t = ∏ i, (X - C (z i))) : ∏ i, ‖1 - z i ^ 2‖ = 4 * ‖t‖ := by
  rw [Finset.prod_congr rfl fun i _ => (show ‖1 - z i ^ 2‖ = ‖1 - z i‖ * ‖1 + z i‖ by
    rw [← norm_mul]; congr 1; ring), Finset.prod_mul_distrib, norm_prod_eq_lem_2 hz, norm_prod_eq_lem_6 hz]
  ring

theorem ne_zero_of_prod_lem_2 (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    1 - z i ^ 2 ≠ 0 := by
  intro h
  have h0 := norm_prod_eq_lem_4 hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, norm_zero])] at h0
  exact ht (by simpa using h0.symm)

theorem aux_ne_zero_lem_1139 (hn : 0 < n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    z i ≠ 0 := by
  intro h
  have h0 := aux_sym_9206 hz i
  rw [h, zero_pow hn.ne'] at h0
  exact ht (by simpa using h0.symm)

theorem norm_finset_eq_lem_2 (hn : 0 < n) (he : Even n) (ht : t ≠ 0) (hz : lift n t = ∏ i, (X - C (z i)))
    (i : Fin (n + 1)) : ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i + z j‖ = 2 * ‖t‖ := by
  have h := prod_eq_of_complex_lem_15 hz (-z i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), he.neg_pow] at h
  have h1 : (1 + z i) * ∏ j ∈ Finset.univ.erase i, (-z i - z j) = 2 * t := by
    apply mul_left_cancel₀ (aux_ne_zero_lem_1139 hn ht hz i)
    linear_combination (-(1 + z i) / 2) * h - ((1 - z i) / 2) * aux_sym_9206 hz i
  have h2 := congrArg norm h1
  rw [norm_mul, norm_prod, norm_mul, Complex.norm_ofNat] at h2
  rw [← h2]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [← norm_neg, neg_add']

theorem norm_finset_eq_lem_3 (hz : lift n t = ∏ i, (X - C (z i))) (i : Fin (n + 1)) :
    ‖z i‖ * ‖1 + z i‖ * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ = ‖t‖ * ‖n + 2 * z i - n * z i ^ 2‖ := by
  have h := AuxNs3056.finset_eval_eq_lem_6 z i
  rw [← hz] at h
  have hx : (X : ℂ[X]) * derivative (lift n t) = C (n : ℂ) * X ^ n * (1 + X) + X ^ n * X + C t * X := by
    rcases n with _ | n
    · simp [lift, mul_add]
    · simp only [lift, derivative_sub, derivative_mul, derivative_X_pow, derivative_add, derivative_one,
        derivative_X, derivative_C, Nat.add_sub_cancel]
      ring
  have h1 := congrArg (eval (z i)) hx
  simp only [eval_mul, eval_add, eval_X, eval_C, eval_pow, eval_one, h] at h1
  rw [← norm_prod, ← norm_mul, ← norm_mul, ← norm_mul]
  congr 1
  linear_combination (1 + z i) * h1 + (n * (1 + z i) + z i) * aux_sym_9206 hz i

end AuxNs3844

end aux_sym_5167.aux_sym_7962.aux_sym_6479
