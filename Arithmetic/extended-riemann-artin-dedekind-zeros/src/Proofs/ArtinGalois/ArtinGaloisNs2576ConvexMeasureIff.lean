module
public import Proofs.ArtinGalois.MatrixLinearNs2048ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2576

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem convex_measure_iff_lem_282 (y : h.W.M.F) {R : ℕ} (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (b : ℕ) : ConvexMeasureNs2026.ConvexMeasureNs836 (y.convex_measure_le_lem_8 (b : ℝ≥0)) b := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [FilteredRingGrading.convex_measure_le_lem_2954, NNReal.coe_natCast]
    have hca : a ≤ ((⌈a⌉ : ℤ) : ℝ) := Int.le_ceil a
    by_cases h1 : a ≤ -(b : ℝ)
    · have h2 : ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := by
        have : ⌈a⌉ ≤ -(b : ℤ) := Int.ceil_le.2 (by push_cast; exact h1)
        exact_mod_cast this
      simp [h1, h2]
    · have h4 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ -(b : ℝ) := not_le.2 (by have := not_le.1 h1; linarith)
      by_cases h3 : a ≤ (b : ℝ)
      · have h5 : ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := by
          have : ⌈a⌉ ≤ (b : ℤ) := Int.ceil_le.2 (by push_cast; exact h3)
          exact_mod_cast this
        simp [h1, h3, h4, h5, hy.1 a]
      · have h5 : ¬ ((⌈a⌉ : ℤ) : ℝ) ≤ (b : ℝ) := not_le.2 (by have := not_le.1 h3; linarith)
        simp [h1, h3, h4, h5]
  · simp [FilteredRingGrading.convex_measure_le_lem_2954]
  · rw [FilteredRingGrading.convex_measure_le_lem_2954]
    simp only [NNReal.coe_natCast]
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 (by linarith))]

theorem artin_galois_eq_lem_4788 (y : h.W.M.F) (hy : h.ConvexMeasureReductionNs2 y) (c : ℝ≥0) : h.ConvexMeasureReductionNs2 (y.convex_measure_le_lem_8 c) := by
  refine ⟨?_, fun a => ?_⟩
  · refine ((hy.1.insert ⊤).insert ⊥).subset ?_
    rintro _ ⟨a, rfl⟩
    rw [FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    · simp
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
    · simp
  · rw [FilteredRingGrading.convex_measure_le_lem_2954]
    split_ifs
    · exact CoreArithmeticNs170.ConvexMeasureNs104.gen h.W.convex_measure_mem_lem_316
    · exact hy.2 a
    · exact CoreArithmeticNs170.ConvexMeasureNs104.bot Unit

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048.ArtinGaloisNs2576
