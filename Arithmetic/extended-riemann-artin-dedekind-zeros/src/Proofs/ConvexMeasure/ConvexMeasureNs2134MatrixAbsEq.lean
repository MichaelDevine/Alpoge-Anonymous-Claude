module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs2134

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {Φ : Type} {κ m k : ℕ}

private theorem matrix_abs_eq_lem_18 (v : Node2) (Z Z' : Fin (m + 1) → ℤ) : IsAbsLePred v (Z + Z') = IsAbsLePred v Z + IsAbsLePred v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_add (matrixDef_820 m s) Z Z'

private theorem matrix_abs_eq_lem_34 (v : Node2) (Z Z' : Fin (m + 1) → ℤ) : IsAbsLePred v (Z - Z') = IsAbsLePred v Z - IsAbsLePred v Z' := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_sub (matrixDef_820 m s) Z Z'

private theorem matrix_abs_eq_lem_46 (v : Node2) (c : ℤ) (Z : Fin (m + 1) → ℤ) : IsAbsLePred v (c • Z) = c • IsAbsLePred v Z := by
  cases v with
  | none => rfl
  | some s => exact Matrix.mulVec_smul (matrixDef_820 m s) c Z

theorem convex_measure_eq_lem_478 (v : Node2) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    IsConvexMeasureLePred98 v i (x + y) = IsConvexMeasureLePred98 v i x + IsConvexMeasureLePred98 v i y := by
  funext p
  exact congrFun (matrix_abs_eq_lem_18 v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem convex_measure_eq_lem_3076 (v : Node2) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    IsConvexMeasureLePred98 v i (x - y) = IsConvexMeasureLePred98 v i x - IsConvexMeasureLePred98 v i y := by
  funext p
  exact congrFun (matrix_abs_eq_lem_34 v (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

theorem convex_measure_eq_lem_5680 (v : Node2) (i : ℕ) (c : ℤ) (x : Φ × Fin (m + 1) → ℤ) :
    IsConvexMeasureLePred98 v i (c • x) = c • IsConvexMeasureLePred98 v i x := by
  funext p
  exact congrFun (matrix_abs_eq_lem_46 v c (fun l => x (p.1, l))) p.2

private theorem convex_measure_eq_lem_566 (s : ℤ) (artin_galois_eq_lem_8704 : k ≤ m) (D : MatrixLinearNs1586 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1))
    (hl : (l : ℕ) ≤ k) :
    IsAbsLePred (some s) (fun j => IsConvexMeasureLePred46 (m := m) k D (φ, j)) l =
      IsAbsLePred (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ := by
  set g : ℕ → ℤ := fun j => if h : j ≤ k then ((j.choose l : ℕ) : ℤ) * s ^ (j - l) * D (φ, ⟨j, Nat.lt_succ_of_le h⟩)
    else 0 with hg
  have h1 : IsAbsLePred (some s) (fun j => IsConvexMeasureLePred46 (m := m) k D (φ, j)) l = ∑ j : Fin (m + 1), g j := by
    simp only [IsAbsLePred, sumDef_528, Matrix.mulVec, dotProduct, matrixDef_820, IsConvexMeasureLePred46, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h2 : IsAbsLePred (some s) (fun j => D (φ, j)) ⟨l, Nat.lt_succ_of_le hl⟩ = ∑ j : Fin (k + 1), g j := by
    simp only [IsAbsLePred, sumDef_528, Matrix.mulVec, dotProduct, matrixDef_820, hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.lt_succ_iff.mp j.2, ↓reduceDIte]
  rw [h1, h2, Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj => ?_
  simp only [Finset.mem_range] at hj
  have hjk : ¬ j ≤ k := by omega
  simp only [hg, hjk, ↓reduceDIte]

theorem convex_measure_prop_lem_1820 (s : ℤ) {i : ℕ} (hi : i ≤ k) (artin_galois_eq_lem_8704 : k ≤ m) {D D' : MatrixLinearNs1586 κ k → ℤ}
    (h : IsConvexMeasureLePred98 (some s) i D = IsConvexMeasureLePred98 (some s) i D') :
    IsConvexMeasureLePred98 (some s) i (IsConvexMeasureLePred46 (m := m) k D) = IsConvexMeasureLePred98 (some s) i (IsConvexMeasureLePred46 (m := m) k D') := by
  funext p
  have hl : ((p.2 : Fin (m + 1)) : ℕ) ≤ k := le_trans p.2.2 hi
  have e := congrFun h (p.1, ⟨⟨p.2, Nat.lt_succ_of_le hl⟩, p.2.2⟩)
  simp only [IsConvexMeasureLePred98] at e ⊢
  rw [convex_measure_eq_lem_566 s artin_galois_eq_lem_8704 D p.1 p.2 hl, convex_measure_eq_lem_566 s artin_galois_eq_lem_8704 D' p.1 p.2 hl]
  exact e

private theorem convex_measure_eq_lem_2238 (D : MatrixLinearNs1586 κ k → ℤ) (φ : Fin κ) (l : Fin (m + 1)) :
    IsAbsLePred none (fun j => IsConvexMeasureLePred46 (m := m) k D (φ, j)) l =
      if h : m - (l : ℕ) ≤ k then D (φ, ⟨m - l, Nat.lt_succ_of_le h⟩) else 0 := by
  simp only [IsAbsLePred, Function.comp, IsConvexMeasureLePred46, Fin.val_rev]
  split_ifs with h1 h2 h2
  · congr 3; omega
  · omega
  · omega
  · rfl

theorem convex_measure_prop_lem_562 {i : ℕ} (hi : i + k < m) (D : MatrixLinearNs1586 κ k → ℤ) :
    IsConvexMeasureLePred98 none i (IsConvexMeasureLePred46 (m := m) k D) = 0 := by
  funext p
  have hl := p.2.2
  simp only [IsConvexMeasureLePred98, Pi.zero_apply]
  have hk : ¬ m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k := by omega
  rw [convex_measure_eq_lem_2238]
  simp only [hk, ↓reduceDIte]

theorem convex_measure_prop_lem_1276 {i : ℕ} (hi : m ≤ i + k) (artin_galois_eq_lem_8704 : k ≤ m) {D D' : MatrixLinearNs1586 κ k → ℤ}
    (h : IsConvexMeasureLePred98 none (i + k - m) D = IsConvexMeasureLePred98 none (i + k - m) D') :
    IsConvexMeasureLePred98 none i (IsConvexMeasureLePred46 (m := m) k D) = IsConvexMeasureLePred98 none i (IsConvexMeasureLePred46 (m := m) k D') := by
  funext p
  have hl := p.2.2
  have hlm := p.2.1.2
  simp only [IsConvexMeasureLePred98]
  rw [convex_measure_eq_lem_2238, convex_measure_eq_lem_2238]
  by_cases hk : m - ((p.2 : Fin (m + 1)) : ℕ) ≤ k
  · simp only [hk, ↓reduceDIte]
    have e := congrFun h (p.1, ⟨⟨(p.2 : ℕ) - (m - k), by omega⟩, by simp only; omega⟩)
    simp only [IsConvexMeasureLePred98, IsAbsLePred, Function.comp, Fin.rev] at e
    have hidx : k - ((p.2 : ℕ) - (m - k)) = m - (p.2 : ℕ) := by omega
    convert e using 3 <;> simp [hidx]
  · simp only [hk, ↓reduceDIte]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs2134
