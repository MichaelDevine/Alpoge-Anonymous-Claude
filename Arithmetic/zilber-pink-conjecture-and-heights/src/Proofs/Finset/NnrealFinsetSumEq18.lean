module

public import Proofs.Measure.MeasureFilterExp11

@[expose] public section

open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs1524

variable {n : ℕ} (o : Fin n)

theorem sum_eq_of_nnreal_lem_18 (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (aux_sym_10420 o t j : ℝ) * f j = t * f o := by
  rw [Finset.sum_eq_single o (fun j _ hj => by simp [aux_sym_10420, hj]) (by simp)]
  simp [aux_sym_10420]

theorem le_of_nnreal_lem_181 (t : ℝ≥0) (l : ℕ) : aux_sym_5807 (aux_sym_10420 o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [aux_sym_5807, Finset.sum_eq_single o (fun j _ hj => by simp [aux_sym_10420, hj]) (by simp)]
  simp [aux_sym_10420]

theorem aux_eq_lem_7721 (i : ℕ) : nnrealDef_31 o (i + 1) = nnrealDef_31 o i + aux_sym_10420 o 1 := by
  funext j
  simp only [nnrealDef_31, aux_sym_10420, Pi.add_apply]
  split_ifs <;> simp

theorem aux_eq_zero_lem_379 (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : aux_sym_5807 (nnrealDef_31 o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [nnrealDef_31, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | rfl | omega

theorem aux_lt_lem_1065 (i : ℕ) (j : Fin n) :
    (nnrealDef_31 o i j : ℝ) - aux_sym_10420 o i j = if (j : ℕ) < o then 1 else 0 := by
  by_cases hj : j = o
  · subst hj; simp [nnrealDef_31, aux_sym_10420]
  · simp only [nnrealDef_31, aux_sym_10420, hj, ite_false, Fin.lt_def]
    split_ifs <;> simp

private theorem sum_lt_lem_25 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (o : ℕ) then f j else 0) n, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have := o.isLt
  omega

theorem sum_le_lem_363 (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((nnrealDef_31 o i j : ℝ) - aux_sym_10420 o i j) * (nnrealDef_31 o i j' - aux_sym_10420 o i j') * (min (j : ℕ) j' + 1)
      ≤ (o : ℕ) ^ 2 * n / 2 := by
  have hT : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.isLt
  calc _ ≤ ∑ j : Fin n, ∑ j' : Fin n,
        (if (j : ℕ) < o then 1 else 0) * (if (j' : ℕ) < o then (j' : ℝ) + 1 else 0) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
        rw [aux_lt_lem_1065, aux_lt_lem_1065]
        split_ifs <;> norm_num
    _ ≤ (o : ℕ) ^ 2 * n / 2 := by
        rw [← Finset.sum_mul_sum, sum_lt_lem_25 o fun _ => 1, sum_lt_lem_25 o fun j => (j : ℝ) + 1, hT]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        nlinarith [mul_nonneg (sq_nonneg ((o : ℕ) : ℝ)) (sub_nonneg.2 h)]

end aux_sym_4249.AuxNs1028.AuxNs1524
