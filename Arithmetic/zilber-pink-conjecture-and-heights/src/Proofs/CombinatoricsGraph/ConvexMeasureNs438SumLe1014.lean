module

public import Proofs.ConvexMeasure.HeightsArtinGalois1548Part2

@[expose] public section

open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs438

variable {n : ℕ} (o : Fin n)

theorem sum_le_lem_1014 (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (artinGaloisDef_1548 o t j : ℝ) * f j = t * f o := by
  rw [Finset.sum_eq_single o (fun j _ hj => by simp [artinGaloisDef_1548, hj]) (by simp)]
  simp [artinGaloisDef_1548]

theorem core_arithmetic_le_lem_6102 (t : ℝ≥0) (l : ℕ) : core_arithmetic_eq_of_matrix_lem_476 (artinGaloisDef_1548 o t) l = if l ≤ (o : ℕ) then t else 0 := by
  rw [core_arithmetic_eq_of_matrix_lem_476, Finset.sum_eq_single o (fun j _ hj => by simp [artinGaloisDef_1548, hj]) (by simp)]
  simp [artinGaloisDef_1548]

theorem core_arithmetic_eq_zero_lem_498 (i : ℕ) : IsConvexMeasureLtPred16 o (i + 1) = IsConvexMeasureLtPred16 o i + artinGaloisDef_1548 o 1 := by
  funext j
  simp only [IsConvexMeasureLtPred16, artinGaloisDef_1548, Pi.add_apply]
  split_ifs <;> simp

theorem abs_eq_zero_lem_50 (i : ℕ) {l : ℕ} (h : (o : ℕ) < l) : core_arithmetic_eq_of_matrix_lem_476 (IsConvexMeasureLtPred16 o i) l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [IsConvexMeasureLtPred16, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | rfl | omega

theorem abs_sum_lt_lem_12 (i : ℕ) (j : Fin n) :
    (IsConvexMeasureLtPred16 o i j : ℝ) - artinGaloisDef_1548 o i j = if (j : ℕ) < o then 1 else 0 := by
  by_cases hj : j = o
  · subst hj; simp [IsConvexMeasureLtPred16, artinGaloisDef_1548]
  · simp only [IsConvexMeasureLtPred16, artinGaloisDef_1548, hj, ite_false, Fin.lt_def]
    split_ifs <;> simp

private theorem sum_lt_lem_146 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < (o : ℕ) then f j else 0) n, ← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  have := o.isLt
  omega

theorem core_arithmetic_le_of_sum_lem_48 (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((IsConvexMeasureLtPred16 o i j : ℝ) - artinGaloisDef_1548 o i j) * (IsConvexMeasureLtPred16 o i j' - artinGaloisDef_1548 o i j') * (min (j : ℕ) j' + 1)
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
        rw [abs_sum_lt_lem_12, abs_sum_lt_lem_12]
        split_ifs <;> norm_num
    _ ≤ (o : ℕ) ^ 2 * n / 2 := by
        rw [← Finset.sum_mul_sum, sum_lt_lem_146 o fun _ => 1, sum_lt_lem_146 o fun j => (j : ℝ) + 1, hT]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        nlinarith [mul_nonneg (sq_nonneg ((o : ℕ) : ℝ)) (sub_nonneg.2 h)]

end PlacedTensorLiouville.Heights.ConvexMeasureNs438
