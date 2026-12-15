module

public import Proofs.ConvexMeasure.IsSaturatedCoreArithmeticNs2290
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs2144
import Proofs.ConvexMeasure.ConeConvexMeasureEq
import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs1786
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.IsSaturated

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem convex_measure_le_lem_2376 (k' : ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    core_arithmetic_eq_lem_18000 r k' (CoreArithmeticNs1482 r (r - k') k' f) i j μ =
      if k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ then ((5 * r - k' + (r - i - j) : ℕ) : ℝ≥0) else 0 := by
  have hi := i.isLt
  simp only [core_arithmetic_eq_lem_18000, CoreArithmeticNs1482]
  by_cases h1 : k' ≤ (i : ℕ)
  · rw [dif_pos ⟨h1, by omega⟩]
    have h3 : r - k' - ((i : ℕ) - k') - j = r - i - j := by omega
    simp only [h3, h1, true_and]
  · rw [dif_neg (fun h => h1 h.1)]
    simp [h1]

private theorem convex_measure_eq_zero_lem_436 {i : Fin (r + 1)} {j : ℕ} {μ : ℝ}
    (h : ∀ k' ≤ k, ¬ (k' ≤ (i : ℕ) ∧ (i : ℕ) - k' + j < f μ)) : convexMeasureDef_206 r k f i j μ = 0 := by
  refine le_antisymm (Finset.sup_le fun k' hk' => ?_) (zero_le)
  rw [convex_measure_le_lem_2376, if_neg (h k' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk')))]

private theorem convex_measure_le_lem_2432 {k' : ℕ} (hk' : k' ≤ k) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    core_arithmetic_eq_lem_18000 r k' (CoreArithmeticNs1482 r (r - k') k' f) i j μ ≤ convexMeasureDef_206 r k f i j μ :=
  Finset.le_sup (f := fun k' => core_arithmetic_eq_lem_18000 r k' (CoreArithmeticNs1482 r (r - k') k' f) i j μ)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk'))

private def artinGaloisDef_40 (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (μ : ℝ) : ℝ≥0 :=
  if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k then ((5 * r - (k + 1) + (r - i - (f μ + k - i)) : ℕ) : ℝ≥0) else 0

private theorem convex_measure_le_lem_1114 (hk : k < r) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    (core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f) i j μ ≤ artinGaloisDef_40 r k f i μ ∨
        core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f) i j μ ≤ convexMeasureDef_206 r k f i j μ) ∧
      (convexMeasureDef_206 r k f i j μ ≤ core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f) i j μ ∨
        artinGaloisDef_40 r k f i μ ≤ core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f) i j μ) := by
  have hi := i.isLt
  rw [convex_measure_le_lem_2376]
  unfold artinGaloisDef_40
  by_cases artin_galois_le_lem_3434 : k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ f μ + k
  · rw [if_pos artin_galois_le_lem_3434]
    rcases lt_trichotomy j (f μ + k - i) with hj | hj | hj
    · rw [if_pos (by omega)]
      refine ⟨Or.inr ?_, Or.inr (Nat.cast_le.2 (by omega))⟩
      refine le_trans ?_ (convex_measure_le_lem_2432 (k' := (i : ℕ) + j + 1 - f μ) (by omega) i j μ)
      rw [convex_measure_le_lem_2376, if_pos (by omega)]
      exact Nat.cast_le.2 (by omega)
    · subst hj
      rw [if_pos (by omega), convex_measure_eq_zero_lem_436 (fun k' hk' => by omega)]
      exact ⟨Or.inl le_rfl, Or.inl (zero_le)⟩
    · rw [if_neg (by omega), convex_measure_eq_zero_lem_436 (fun k' hk' => by omega)]
      exact ⟨Or.inr le_rfl, Or.inl le_rfl⟩
  · rw [if_neg artin_galois_le_lem_3434, if_neg (by omega)]
    exact ⟨Or.inl le_rfl, Or.inr le_rfl⟩

theorem measurable_le_lem_56 (hf : CoreArithmeticNs2290 p n ϖ f) {k : ℕ} (hk : k < r) :
    ∃ c : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, Measurable (c i)) ∧
      (∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f) i j μ - c i μ ≤
        convexMeasureDef_206 r k f i j μ - c i μ) ∧
      ∀ i j, ∀ μ ∈ matrix_linear_eq_lem_80 p, min (convexMeasureDef_206 r k f i j μ) (c i μ) ≤
        min (core_arithmetic_eq_lem_18000 r (k + 1) (CoreArithmeticNs1482 r (r - (k + 1)) (k + 1) f) i j μ) (c i μ) := by
  refine ⟨artinGaloisDef_40 r k f, fun i => ?_, fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · exact (measurable_from_nat (f := fun t : ℕ => if k + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ t + k then
      ((5 * r - (k + 1) + (r - i - (t + k - i)) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  · rcases (convex_measure_le_lem_1114 hk i j μ).1 with h | h
    · rw [tsub_eq_zero_of_le h]
      exact zero_le
    · exact tsub_le_tsub_right h _
  · rcases (convex_measure_le_lem_1114 hk i j μ).2 with h | h
    · exact min_le_min_right _ h
    · exact le_min (min_le_right _ _ |>.trans h) (min_le_right _ _)

end ArtinDedekindLSeries.IsSaturated.ConvexMeasureNs1786
