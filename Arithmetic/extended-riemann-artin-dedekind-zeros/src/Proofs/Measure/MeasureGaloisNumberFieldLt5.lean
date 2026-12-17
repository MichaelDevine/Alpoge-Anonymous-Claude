module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasurableMeasureGalois8

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs548
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem indicator_lt_of_alg_hom_lem_2 (E : AuxNs3964 L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.aux_sym_205 (aux_sym_7240 τ i F) τ' k μ =
      if τ' = τ ∧ i < E.aux_sym_7328 ∧ k < F then (E.aux_sym_3794 i).indicator 1 μ else 0 := by
  unfold AuxNs3964.aux_sym_205 aux_sym_7240
  by_cases hτ : τ' = τ
  · by_cases hi : i < E.aux_sym_7328
    · rw [Finset.sum_eq_single i]
      · by_cases hk : k < F <;> simp [hτ, hi, hk]
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.2 hi) h
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro j hj
        have hji : j ≠ i := fun h => hi (by rw [← h]; exact Finset.mem_range.1 hj)
        simp [hji]
  · rw [Finset.sum_eq_zero]
    · simp [hτ]
    · intro j _
      simp [hτ]

theorem le_of_alg_hom_lem_73 (E : AuxNs3964 L) (f : AuxNs2220 L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.aux_sym_205 (aux_sym_7240 τ i (f τ i)) τ' k μ ≤ E.aux_sym_205 f τ' k μ := by
  rw [indicator_lt_of_alg_hom_lem_2]
  by_cases hc : τ' = τ ∧ i < E.aux_sym_7328 ∧ k < f τ i
  · rw [if_pos hc, hc.1]
    unfold AuxNs3964.aux_sym_205
    calc (E.aux_sym_3794 i).indicator 1 μ
        = (fun j => if k < f τ j then (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ≥0) μ else 0) i := by
          simp [hc.2.2]
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => if k < f τ j then (E.aux_sym_3794 j).indicator (1 : ℝ → ℝ≥0) μ else 0)
          (fun _ _ => zero_le) (Finset.mem_range.2 hc.2.1)
  · rw [if_neg hc]
    exact zero_le

theorem of_alg_hom_lem_7 (E : AuxNs3964 L) {m : ℕ} {f : AuxNs2220 L} (h : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_205 f))
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) : aux_sym_4209.aux_sym_7508 E.g m (E.aux_sym_205 (aux_sym_7240 τ i (f τ i))) := by
  intro τ'
  obtain ⟨⟨-, -, -, hz⟩, -, h1⟩ := h τ'
  have hle := le_of_alg_hom_lem_73 E f τ i τ'
  refine ⟨⟨?_, ⟨1, fun k μ => (hle k μ).trans (h1 k μ)⟩, ?_, ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · intro k
    by_cases hc : τ' = τ ∧ i < E.aux_sym_7328 ∧ k < f τ i
    · have hf : E.aux_sym_205 (aux_sym_7240 τ i (f τ i)) τ' k = (E.aux_sym_3794 i).indicator 1 :=
        funext fun μ => by rw [indicator_lt_of_alg_hom_lem_2, if_pos hc]
      rw [hf]
      exact measurable_const.indicator (MeasurableMeasureNs12.measurable_lem_33 E i)
    · have hf : E.aux_sym_205 (aux_sym_7240 τ i (f τ i)) τ' k = 0 :=
        funext fun μ => by rw [indicator_lt_of_alg_hom_lem_2, if_neg hc]; rfl
      rw [hf]
      exact measurable_const
  · intro k μ
    rw [indicator_lt_of_alg_hom_lem_2, indicator_lt_of_alg_hom_lem_2]
    by_cases h2 : τ' = τ ∧ i < E.aux_sym_7328 ∧ k + 1 < f τ i
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, (Nat.lt_succ_self k).trans h2.2.2⟩]
    · rw [if_neg h2]
      exact zero_le
  · intro k hk
    funext μ
    exact le_antisymm ((hle k μ).trans (congrFun (hz k hk) μ).le) (zero_le)
  · intro k t _ μ hμ μ' hμ'
    rw [indicator_lt_of_alg_hom_lem_2, indicator_lt_of_alg_hom_lem_2]
    by_cases hc : τ' = τ ∧ i < E.aux_sym_7328 ∧ k < f τ i
    · rw [if_pos hc, if_pos hc]
      by_cases hti : t ∈ E.aux_decl_89 i
      · simp [Set.indicator_of_mem ((MeasurableMeasureNs12.aux_iff_lem_828 E hμ).2 hti),
          Set.indicator_of_mem ((MeasurableMeasureNs12.aux_iff_lem_828 E hμ').2 hti)]
      · simp [Set.indicator_of_notMem (fun h => hti ((MeasurableMeasureNs12.aux_iff_lem_828 E hμ).1 h)),
          Set.indicator_of_notMem (fun h => hti ((MeasurableMeasureNs12.aux_iff_lem_828 E hμ').1 h))]
    · rw [if_neg hc, if_neg hc]
  · intro k μ hμ
    rw [indicator_lt_of_alg_hom_lem_2]
    by_cases hc : τ' = τ ∧ i < E.aux_sym_7328 ∧ k < f τ i
    · rw [if_pos hc]
      refine Set.indicator_of_notMem (fun hp => ?_) _
      simp only [AuxNs3964.aux_sym_3794, Set.mem_iUnion, exists_prop] at hp
      obtain ⟨t, ht, hμt⟩ := hp
      exact hμ t (MeasurableMeasureNs12.aux_lt_lem_1010 E ht hc.2.1) hμt
    · rw [if_neg hc]

end aux_sym_10207.AuxNs3964.AuxNs548

end
