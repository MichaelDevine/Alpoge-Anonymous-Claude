module

public import Proofs.Measure.MeasurableMeasureFilterEq14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_lem_5440 {g : aux_sym_6503} {i₀ kl aux_sym_2565 m k d n : ℕ} (hK : i₀ + aux_sym_2565 ≤ g.K) (hmn : m ≤ n)
    (aux_sym_5302 : k + (d + 1) = m) {row : ℕ} (aux_sym_10077 : row ≤ k) :
    aux_sym_9833.AuxNs5949 n (nnrealDef_132 m k (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row) ∧ aux_sym_9833.AuxNs5949 n (aux_decl_930 (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row) ∧
      g.AuxNs4445 (nnrealDef_132 m k (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row) ∧ g.AuxNs4445 (aux_decl_930 (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row) := by
  classical
  obtain ⟨⟨htm, -, h_step_18026, h_step_16013⟩, ⟨htc, hto⟩, h_step_37723⟩ := aux_le_lem_164 (kl := kl) hK hmn d row
  obtain ⟨-, -, -, hbl, -⟩ := aux_ne_zero_lem_746 (g := g) (i₀ := i₀) (kl := kl) (aux_sym_2565 := aux_sym_2565) aux_sym_5302 aux_sym_10077
  have h_step_23173 := (aux_eq_zero_lem_104 (kl := kl) (k := m) (row := row) hK hmn).2.2
  have h_step_22516 : ∀ j μ, nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ ≤ 1 := fun j μ =>
    (h_step_37723 j μ).trans (by rcases h_step_23173 j μ with h | h <;> simp [h])
  have aux_sym_10764 : ∀ j μ, nnrealDef_218 g i₀ kl aux_sym_2565 m d row (j + 1) μ = 1 → nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1 := by
    intro j μ h
    have h' := h_step_18026 j μ
    rw [h] at h'
    exact le_antisymm (h_step_22516 j μ) h'
  refine ⟨⟨fun j => ?_, ⟨nnrealDef_127 m k, hbl⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩,
    ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩⟩
  · exact Measurable.ite (p := fun μ => nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const (htm j)
  · by_cases h1 : nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1
    · calc nnrealDef_132 m k (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row (j + 1) μ ≤ nnrealDef_127 m k := hbl _ _
        _ = nnrealDef_132 m k (nnrealDef_218 g i₀ kl aux_sym_2565 m d) row j μ := by simp [nnrealDef_132, h1]
    · have h2 : nnrealDef_218 g i₀ kl aux_sym_2565 m d row (j + 1) μ ≠ 1 := fun h => h1 (aux_sym_10764 j μ h)
      simpa [nnrealDef_132, h1, h2] using h_step_18026 j μ
  · funext μ
    simp [nnrealDef_132, h_step_16013 j hj]
  · exact Measurable.ite (p := fun μ => nnrealDef_218 g i₀ kl aux_sym_2565 m d row j μ = 1)
      (htm j (measurableSet_singleton 1)) measurable_const measurable_const
  · simp only [aux_decl_930]
    split_ifs <;> simp
  · by_cases h2 : nnrealDef_218 g i₀ kl aux_sym_2565 m d row (j + 1) μ = 1
    · simp [aux_decl_930, h2, aux_sym_10764 j μ h2]
    · simp [aux_decl_930, h2]
  · funext μ
    simp [aux_decl_930, h_step_16013 j hj]
  · simp only [nnrealDef_132]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [nnrealDef_132, hto j μ hμ]
  · simp only [aux_decl_930]
    rw [htc j i hi μ hμ μ' hμ']
  · simp [aux_decl_930, hto j μ hμ]

end aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077
