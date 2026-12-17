module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero50
public import Proofs.Measure.MeasureIntegralGalois16
public import Proofs.Measure.MeasurableMeasureIntegrable152

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs199
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem aux_lem_4742 (g : aux_sym_6503) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.AuxNs4445 (g.nnrealFinsetIndicatorDef_9 i₀ i₁) := by
  classical
  have hind : ∀ {i : ℕ} {μ : ℝ}, μ ∈ g.aux_sym_2084 i →
      ∀ i', (g.aux_sym_2084 i').indicator (1 : ℝ → ℝ≥0) μ = if i' = i then 1 else 0 := by
    intro i μ hμ i'
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · simp only [hi, ↓reduceIte]
      exact Set.indicator_of_notMem
        (fun h' => Set.disjoint_left.mp (aux_sym_9833.AuxNs589.aux_lem_23971 g hi) h' hμ) _
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold aux_sym_6503.nnrealFinsetIndicatorDef_9
    split_ifs
    · rw [Finset.sum_congr rfl (fun i' _ => hind hμ i'), Finset.sum_congr rfl (fun i' _ => hind hμ' i')]
    · rfl
  · unfold aux_sym_6503.nnrealFinsetIndicatorDef_9
    split_ifs
    · exact Finset.sum_eq_zero fun i hi =>
        Set.indicator_of_notMem (hμ i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 h)) _
    · rfl

theorem aux_lem_17933 (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (aux_sym_4014 : κ ⊕ Unit → ℕ) (hQ : ∀ γ, K.logCardDef_6 (aux_sym_4014 γ)) :
    K.algHomNnrealDef_10 aux_sym_4014 (AuxNs1686.algHomNnrealDef_2 (Sum.inl : κ → κ ⊕ Unit) σ fun α => nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) := by
  classical
  have hP : (1 : ℝ) ≤ (aux_sym_1974 p : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
  have h_step_8187 : (1 : ℝ) ≤ aux_sym_11017 p := one_le_pow₀ hP
  have aux_sym_6647 : AuxNs5949 sc.n (0 : ℕ → ℝ → ℝ≥0) ∧ g.AuxNs4445 (0 : ℕ → ℝ → ℝ≥0) ∧
      ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
    ⟨⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
      ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩
  refine ⟨fun i => ?_, hQ⟩
  rcases i with ⟨x, τ⟩
  simp only [AuxNs1686.algHomNnrealDef_2]
  split_ifs with h
  · rcases x with α | u
    · rw [Sum.inl_injective.extend_apply]
      obtain ⟨-, ⟨hm, hb, hd, hz⟩, hle, -⟩ := exp_log_ne_zero_lem_15 g (K.iA α) h_step_8187
      exact ⟨⟨hm, hb, hd, fun m hm' => hz m (le_trans sc.aux_sym_1418 hm')⟩,
        aux_lem_4742 g (K.fld_1628 α), hle⟩
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; cases ha)]
      exact aux_sym_6647
  · exact aux_sym_6647

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs199
