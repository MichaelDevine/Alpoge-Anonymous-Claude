module

public import Proofs.ConvexMeasure.HeightsArtinGalois1548

@[expose] public section

open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs438

variable {n : ℕ} (o : Fin n)

theorem sum_le_lem_1014 (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (artinGaloisDef_1548 o t j : ℝ) * f j = t * f o := by
  simp [artinGaloisDef_1548, apply_ite NNReal.toReal]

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
  split_ifs <;> first | omega | rfl

theorem abs_sum_lt_lem_12 (i : ℕ) (j : Fin n) : (IsConvexMeasureLtPred16 o i j : ℝ) - artinGaloisDef_1548 o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [IsConvexMeasureLtPred16, artinGaloisDef_1548, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp

private theorem sum_lt_lem_146 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem core_arithmetic_le_of_sum_lem_48 (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((IsConvexMeasureLtPred16 o i j : ℝ) - artinGaloisDef_1548 o i j) * (IsConvexMeasureLtPred16 o i j' - artinGaloisDef_1548 o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((IsConvexMeasureLtPred16 o i j : ℝ) - artinGaloisDef_1548 o i j) * (IsConvexMeasureLtPred16 o i j' - artinGaloisDef_1548 o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sum_lt_lem_146]
    simp only [abs_sum_lt_lem_12]
    split_ifs <;> simp
  simp only [inner]
  rw [sum_lt_lem_146 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), sum_mem_lem_2078]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith

end PlacedTensorLiouville.Heights.ConvexMeasureNs438
