module
public import Proofs.Polynomial.PolyMatrixDet56
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open scoped BigOperators

noncomputable section

namespace aux_sym_10207.Filter.DetFilterNs

private lemma aux_sym_8143 (v : Fin 3) : 0 < A v := by
  fin_cases v <;> simp [A]

private lemma aux_lem_863 (v : Fin 3) : 0 < aux_decl_274 v := by
  fin_cases v <;> simp [aux_decl_274, A] <;> norm_num

private lemma det_eq_lem_35 : det = 4 / 125 := by
  simp only [det, auxDef_2872, aux_sym_4933, aux_sym_3650]; norm_num

private lemma det_lt_lem : 0 < det := by
  rw [det_eq_lem_35]; norm_num

private lemma aux_lt_lem_900 (v : Fin 3) : 0 < la v :=
  Real.sqrt_pos.mpr (mul_pos (aux_lem_863 v) (aux_sym_8143 v))

private lemma aux_eq_lem_7873 (v : Fin 3) : la v ^ 2 = aux_decl_274 v * A v :=
  Real.sq_sqrt (mul_pos (aux_lem_863 v) (aux_sym_8143 v)).le

private lemma aux_eq_lem_5458 : A 0 + A 1 + A 2 = 1 := by
  simp [A]; norm_num

private lemma det_log_eq_lem_2 :
    Real.log (A 0) + Real.log (A 1) + Real.log (A 2) = 2 * Real.log (Real.sqrt det) := by
  have h : A 0 * A 1 * A 2 = det := by rw [det_eq_lem_35]; simp [A]; norm_num
  rw [Real.log_sqrt det_lt_lem.le, ← h, Real.log_mul (mul_pos (aux_sym_8143 0) (aux_sym_8143 1)).ne' (aux_sym_8143 2).ne',
    Real.log_mul (aux_sym_8143 0).ne' (aux_sym_8143 1).ne']
  ring

private lemma aux_sym_2689 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    Real.log (sd r v l) = Real.log ((r.choose l : ℕ) : ℝ) / 2 +
      ((r : ℝ) - 2 * ((l : ℕ) : ℝ)) * Real.log (la v) + ((l : ℕ) : ℝ) * Real.log (Real.sqrt det) := by
  have hl : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have hc : (0 : ℝ) < ((r.choose l : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have hla := aux_lt_lem_900 v
  have hd : 0 < Real.sqrt det := Real.sqrt_pos.mpr det_lt_lem
  unfold sd
  rw [Real.log_mul (mul_ne_zero (Real.sqrt_pos.mpr hc).ne' (pow_ne_zero _ hla.ne'))
      (pow_ne_zero _ (div_pos hd hla).ne'),
    Real.log_mul (Real.sqrt_pos.mpr hc).ne' (pow_ne_zero _ hla.ne'), Real.log_pow, Real.log_pow,
    Real.log_div hd.ne' hla.ne', Real.log_sqrt hc.le, Nat.cast_sub hl]
  ring

private lemma aux_sym_1413 (n : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range n, (a + b * (i : ℝ) + c * (i : ℝ) ^ 2) =
      a * n + b * (n * (n - 1) / 2) + c * (n * (n - 1) * (2 * n - 1) / 6) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_lem_124 (r : ℕ) (a b c : ℝ) :
    ∑ l : Fin (r + 1), (a + b * ((l : ℕ) : ℝ) + c * ((l : ℕ) : ℝ) ^ 2) =
      a * (r + 1) + b * ((r + 1) * r / 2) + c * ((r + 1) * r * (2 * r + 1) / 6) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => a + b * (i : ℝ) + c * (i : ℝ) ^ 2) (r + 1), aux_sym_1413]
  push_cast; ring

private lemma det_log_eq_lem_4 (r : ℕ) (v : Fin 3) :
    ∑ l, Real.log (sd r v l) = (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 2 +
      ((r + 1) * r / 2) * Real.log (Real.sqrt det) := by
  have e : ∀ l : Fin (r + 1), Real.log (sd r v l) = (1 / 2) * Real.log ((r.choose l : ℕ) : ℝ) +
      ((r : ℝ) + (-2) * ((l : ℕ) : ℝ) + 0 * ((l : ℕ) : ℝ) ^ 2) * Real.log (la v) +
      (0 + 1 * ((l : ℕ) : ℝ) + 0 * ((l : ℕ) : ℝ) ^ 2) * Real.log (Real.sqrt det) := by
    intro l; rw [aux_sym_2689]; ring
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, sum_lem_124, sum_lem_124]
  ring

private lemma log_sum_lem_3 (r : ℕ) :
    ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ) =
      r * (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 2 := by
  have h1 : ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ) =
      ∑ l : Fin (r + 1), ((l : ℕ) : ℝ) * Real.log ((r.choose l : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r : ℝ) - (i : ℝ)) * Real.log ((r.choose i : ℕ) : ℝ))
        (r + 1),
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ) * Real.log ((r.choose i : ℕ) : ℝ)) (r + 1),
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [show r + 1 - 1 - j = r - j by omega]
    rw [Nat.choose_symm hj', Nat.cast_sub hj']
    ring
  have h2 : ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ) +
      ∑ l : Fin (r + 1), ((l : ℕ) : ℝ) * Real.log ((r.choose l : ℕ) : ℝ) =
      r * ∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  linarith

private lemma det_log_lem_2 (r : ℕ) (v : Fin 3) :
    ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 4 +
      ((r + 1) * r * (r + 2) / 6) * Real.log (la v) +
      ((r + 1) * r * (r - 1) / 6) * Real.log (Real.sqrt det) := by
  have e : ∀ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      (1 / 2) * (((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log ((r.choose l : ℕ) : ℝ)) +
      ((r : ℝ) ^ 2 + (-3 * (r : ℝ)) * ((l : ℕ) : ℝ) + 2 * ((l : ℕ) : ℝ) ^ 2) * Real.log (la v) +
      (0 + (r : ℝ) * ((l : ℕ) : ℝ) + (-1) * ((l : ℕ) : ℝ) ^ 2) * Real.log (Real.sqrt det) := by
    intro l; rw [aux_sym_2689]; ring
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, sum_lem_124, sum_lem_124, log_sum_lem_3]
  ring

private lemma det_log_eq_lem (v : Fin 3) :
    Real.log (la v ^ 2 / Real.sqrt det) = 2 * Real.log (la v) - Real.log (Real.sqrt det) := by
  rw [Real.log_div (pow_ne_zero _ (aux_lt_lem_900 v).ne') (Real.sqrt_pos.mpr det_lt_lem).ne', Real.log_pow]
  push_cast; ring

theorem log_sum_eq_lem_13 (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) := by
  rw [det_log_eq_lem_4, det_log_eq_lem_4]

theorem det_log_eq_lem_3 : ∑ v, aux_decl_274 v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = aux_sym_9676 := by
  have e : ∀ v : Fin 3, Real.log (la v ^ 2 / Real.sqrt det) =
      Real.log (aux_decl_274 v) + Real.log (A v) - Real.log (Real.sqrt det) := by
    intro v
    rw [Real.log_div (pow_ne_zero _ (aux_lt_lem_900 v).ne') (Real.sqrt_pos.mpr det_lt_lem).ne', aux_eq_lem_7873,
      Real.log_mul (aux_lem_863 v).ne' (aux_sym_8143 v).ne']
  simp only [e]
  unfold aux_sym_9676
  simp only [Fin.sum_univ_three, aux_decl_274]
  linear_combination (1 / 2 : ℝ) * det_log_eq_lem_2 + (Real.log (Real.sqrt det) / 2) * aux_eq_lem_5458

theorem log_sum_lem_4 (r : ℕ) (v' : Fin 3) :
    ∑ v, aux_decl_274 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (aux_sym_7106 r : ℝ) * aux_sym_9676 := by
  have hN : (aux_sym_7106 r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
    unfold aux_sym_7106
    induction r with
    | zero => simp
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.choose_succ_succ', Nat.cast_add, ih]
      have h2 : ((n + 2).choose 2 : ℝ) = (n + 2) * (n + 1) / 2 := by
        rw [Nat.cast_choose_two ℝ]; push_cast; ring
      rw [h2]; push_cast; ring
  have hS : aux_decl_274 0 + aux_decl_274 1 + aux_decl_274 2 = 2 := by
    simp only [aux_decl_274]; linear_combination (-1 : ℝ) * aux_eq_lem_5458
  simp only [det_log_lem_2, det_log_eq_lem_4, ← det_log_eq_lem_3, det_log_eq_lem, Fin.sum_univ_three, hN]
  linear_combination
    (r * (∑ l : Fin (r + 1), Real.log ((r.choose l : ℕ) : ℝ)) / 4 +
      ((r + 1) * r * (r - 1) / 6) * Real.log (Real.sqrt det) +
      (r * (r + 1) * (r + 2) / 6) * Real.log (Real.sqrt det) / 2) * hS

end aux_sym_10207.Filter.DetFilterNs
