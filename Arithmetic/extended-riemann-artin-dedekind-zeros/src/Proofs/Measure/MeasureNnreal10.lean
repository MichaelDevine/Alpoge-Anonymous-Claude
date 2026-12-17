module
public import Proofs.Measure.MeasureLogNnrealDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

private theorem of_nnreal_lem_428 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (t : ℝ≥0) :
    aux_sym_9833.AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

private theorem of_nnreal_lem_463 {aux_sym_8744 : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} (ha : aux_sym_8744.AuxNs4445 a) (t : ℝ≥0) :
    aux_sym_8744.AuxNs4445 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

theorem aux_exists_lem_395 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam) :
    (∃ ζ : ZmodDistLogStruct2 w sc q p, aux_sym_7357.ZmodNnrealStruct ζ) ∧ (∃ ζ : ZmodDistLogStruct2 w sc q ((1 - lam) • g'), aux_sym_7357.ZmodNnrealStruct ζ) ∧
      (∃ ζ : ZmodDistLogStruct2 w sc q' ((1 - lam) • g), aux_sym_7357.ZmodNnrealStruct ζ) ∧ (∃ ζ : ZmodDistLogStruct2 w sc q' ((1 - lam) • g'), aux_sym_7357.ZmodNnrealStruct ζ) ∧
      (∃ ζ : ZmodDistLogStruct2 w sc q ((1 - lam) • g), aux_sym_7357.ZmodNnrealStruct ζ) := by
  obtain ⟨sp, sg, h_step_24422, -⟩ := H.aux_sym_3831
  obtain ⟨aux_sym_5862, tg, tg', -⟩ := H.tiles
  have hp : ∀ j μ, p j μ ≤ top j μ := fun j μ =>
    le_trans (le_add_of_nonneg_right (by positivity)) (H.le_top j μ)
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    refine le_trans ?_ (hg' j μ)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.aux_sym_1786 j μ) (by positivity)
  have aux_sym_5458 := H.aux_sym_8401 p sp aux_sym_5862 hp
  have h_step_55156 := H.aux_sym_8401 _ (of_nnreal_lem_428 h_step_24422 (1 - lam)) (of_nnreal_lem_463 tg' (1 - lam)) hg'
  have aux_sym_4990 := H.aux_sym_8401 _ (of_nnreal_lem_428 sg (1 - lam)) (of_nnreal_lem_463 tg (1 - lam)) hg
  exact ⟨aux_sym_5458.2.1, h_step_55156.2.1, aux_sym_4990.2.2, h_step_55156.2.2, aux_sym_4990.2.1⟩

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
