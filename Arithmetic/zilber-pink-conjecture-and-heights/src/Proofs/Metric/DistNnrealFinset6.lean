import Proofs.General.AuxLemmas296
import Proofs.Measure.MeasureFilterContinuousEq3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs4508
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_sym_4402 (hT : AuxNs228) : AuxNs4508 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP h_step_55255 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at h_step_55255
    obtain ⟨⟨hP1, hP2⟩, h_step_9506⟩ := h_step_55255
    have t := (hc P hP h_step_9506).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have aux_sym_3409 := aux_sym_4249.aux_sym_10020.dist_lem_19 (A.auxDef_6224 P y) (A.auxDef_6224 P y') (w P E) (w' P E)
    have aux_sym_9805 := dist_triangle (A.auxDef_6224 P (y ⊞₂ y')) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P y') (w P E ⊞₂ w' P E)
    linarith

theorem aux_sym_467 (hT : AuxNs228) : distCardDef_2 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, h_step_55255⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra aux_sym_8036
    push_neg at aux_sym_8036
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => aux_sym_8036 P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at h_step_55255
  obtain ⟨⟨⟨hP1, hP2⟩, h_step_9506⟩, h_step_20804⟩ := h_step_55255
  obtain ⟨E, hE⟩ := hf P hP h_step_9506
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP h_step_20804).2.2.1
  have aux_sym_10973 : dist (A.auxDef_6224 P y) (A.auxDef_6224 P y') ≤ dist y y' := by
    simpa using (aux_sym_4249.aux_sym_279.aux_lem_20003 (A := A) P).dist_le_mul y y'
  have aux_sym_1558 : 0 ≤ S.aux_sym_79 := Real.sqrt_nonneg _
  have aux_sym_7890 := dist_triangle4 (w P E) (A.auxDef_6224 P y) (A.auxDef_6224 P y') (w' P E)
  have aux_sym_7706 := dist_triangle4 (A.auxDef_6224 P y) (w P E) (w' P E) (A.auxDef_6224 P y')
  rw [dist_comm (w P E) (A.auxDef_6224 P y)] at aux_sym_7890
  rw [dist_comm (w' P E) (A.auxDef_6224 P y')] at aux_sym_7706
  rw [abs_le]
  constructor <;> linarith

theorem aux_lem_33374 : auxDef_1950 := fun _ _ hT => aux_sym_4402 hT

theorem aux_lem_3008 : auxDef_7470 := fun _ _ hT => aux_sym_467 hT

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs4508
