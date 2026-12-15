module

public import Proofs.ConvexMeasure.ConvexMeasureNs212ConvexMeasureLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem convex_measure_prop_lem_318 {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 m k d n : ℕ} (hK : i₀ + val_fld_1420 ≤ g.K) (hmn : m ≤ n)
    (abs_exists_lem_270 : k + (d + 1) = m) {row : ℕ} (artin_galois_le_lem_3434 : row ≤ k) :
    AnalyticZeroFree.ConvexMeasureNs1910 n (zmodDef_234 m k (absDef_558 g i₀ kl val_fld_1420 m d) row) ∧ AnalyticZeroFree.ConvexMeasureNs1910 n (combinatorics_graph_le_lem_2652 (absDef_558 g i₀ kl val_fld_1420 m d) row) ∧
      g.CoreArithmeticNs2604 (zmodDef_234 m k (absDef_558 g i₀ kl val_fld_1420 m d) row) ∧ g.CoreArithmeticNs2604 (combinatorics_graph_le_lem_2652 (absDef_558 g i₀ kl val_fld_1420 m d) row) := by
  classical
  obtain ⟨⟨htm, -, h_step_hyp_20374, h_step_hyp_18114⟩, ⟨htc, hto⟩, h_norm_le_hyp_118⟩ := convex_measure_le_lem_74 (kl := kl) hK hmn d row
  obtain ⟨-, -, -, hbl, -⟩ := convex_measure_le_lem_2666 (g := g) (i₀ := i₀) (kl := kl) (val_fld_1420 := val_fld_1420) abs_exists_lem_270 artin_galois_le_lem_3434
  have h_step_hyp_26216 := (convex_measure_eq_zero_lem_56 (kl := kl) (k := m) (row := row) hK hmn).2.2
  have h_val_hyp_138 : ∀ j μ, absDef_558 g i₀ kl val_fld_1420 m d row j μ ≤ 1 := fun j μ =>
    (h_norm_le_hyp_118 j μ).trans (by rcases h_step_hyp_26216 j μ with h | h <;> simp [h])
  have mvpoly_poly_ideal_exists_lem_42 : ∀ j μ, absDef_558 g i₀ kl val_fld_1420 m d row (j + 1) μ = 1 → absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1 := by
    intro j μ h
    have h' := h_step_hyp_20374 j μ
    rw [h] at h'
    exact le_antisymm (h_val_hyp_138 j μ) h'
  refine ⟨⟨fun j => ?_, ⟨convexMeasureDef_508 m k, hbl⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩⟩
  · exact Measurable.ite (p := fun μ => absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const (htm j)
  · by_cases h1 : absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1
    · calc zmodDef_234 m k (absDef_558 g i₀ kl val_fld_1420 m d) row (j + 1) μ ≤ convexMeasureDef_508 m k := hbl _ _
        _ = zmodDef_234 m k (absDef_558 g i₀ kl val_fld_1420 m d) row j μ := by simp [zmodDef_234, h1]
    · have h2 : absDef_558 g i₀ kl val_fld_1420 m d row (j + 1) μ ≠ 1 := fun h => h1 (mvpoly_poly_ideal_exists_lem_42 j μ h)
      simpa [zmodDef_234, h1, h2] using h_step_hyp_20374 j μ
  · funext μ
    simp [zmodDef_234, h_step_hyp_18114 j hj]
  · exact Measurable.ite (p := fun μ => absDef_558 g i₀ kl val_fld_1420 m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const measurable_const
  · simp only [combinatorics_graph_le_lem_2652]
    split_ifs <;> simp
  · by_cases h2 : absDef_558 g i₀ kl val_fld_1420 m d row (j + 1) μ = 1
    · simp [combinatorics_graph_le_lem_2652, h2, mvpoly_poly_ideal_exists_lem_42 j μ h2]
    · simp [combinatorics_graph_le_lem_2652, h2]
  · funext μ
    simp [combinatorics_graph_le_lem_2652, h_step_hyp_18114 j hj]
  · simp only [zmodDef_234]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [zmodDef_234, hto j μ hμ]
  · simp only [combinatorics_graph_le_lem_2652]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [combinatorics_graph_le_lem_2652, hto j μ hμ]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs946
