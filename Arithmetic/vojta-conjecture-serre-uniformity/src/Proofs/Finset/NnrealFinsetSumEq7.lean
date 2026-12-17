module

public import Proofs.Measure.MeasureFilterExp2

@[expose] public section

open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs1524

variable {n : ℕ} (o : Fin n)

theorem sum_eq_of_nnreal_lem_18 (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (aux_sym_10420 o t j : ℝ) * f j = t * f o := by
  simp [aux_sym_10420, apply_ite NNReal.toReal]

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
  split_ifs <;> first | omega | rfl

theorem aux_lt_lem_1065 (i : ℕ) (j : Fin n) : (nnrealDef_31 o i j : ℝ) - aux_sym_10420 o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [nnrealDef_31, aux_sym_10420, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem sum_lt_lem_25 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_le_lem_363 (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((nnrealDef_31 o i j : ℝ) - aux_sym_10420 o i j) * (nnrealDef_31 o i j' - aux_sym_10420 o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((nnrealDef_31 o i j : ℝ) - aux_sym_10420 o i j) * (nnrealDef_31 o i j' - aux_sym_10420 o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sum_lt_lem_25]
    simp only [aux_lt_lem_1065]
    split_ifs <;> simp
  simp only [inner]
  rw [sum_lt_lem_25 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), finset_sum_mem_lem_93]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end aux_sym_4249.AuxNs1028.AuxNs1524
