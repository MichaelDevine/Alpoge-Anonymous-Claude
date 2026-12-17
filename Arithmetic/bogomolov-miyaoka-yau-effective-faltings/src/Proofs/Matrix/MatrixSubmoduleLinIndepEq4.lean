import Proofs.Galois.GaloisIntermediateFieldValuation6

noncomputable section

namespace aux_sym_5167.AuxNs6291.MatrixSubmoduleNs19

open scoped NNReal

theorem eq_of_nnreal_lem_198 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (μ : V → ℝ≥0) (v : V) :
    aux_sym_10069 Ω μ ![v] = μ v := by
  have hg : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω, g.1 0 0 = 1 := fun g => by
    have h := g.2
    rwa [Matrix.det_fin_one] at h
  have hc : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω,
      ∏ i, μ (∑ j, g.1 i j • (![v] : Fin 1 → V) j) = μ v := fun g => by
    simp [hg g]
  unfold aux_sym_10069
  simp only [hc, ciInf_const]

end aux_sym_5167.AuxNs6291.MatrixSubmoduleNs19

namespace aux_sym_5167.AuxNs6291

open MatrixSubmoduleNs19

theorem aux_lem_25527 : auxDef_11138 := by
  intro _ _ hSub h_step_6052 L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W v hW aux_sym_6589 aux_sym_10642
  have h_step_26873 : Submodule.span Ω (Set.range ![v]) = Ω ∙ v := by
    rw [Set.range_unique]; rfl
  have h_step_39849 : AuxNs1126 ν (Ω ∙ v) :=
    hSub L Ω t hb V V' V'' ν W _ hW ((Submodule.span_singleton_le_iff_mem v W).2 aux_sym_6589)
  have hli : LinearIndependent Ω ![v] := linearIndependent_unique_iff.2 aux_sym_10642
  obtain ⟨hs, aux_sym_8921, -, -⟩ := h_step_6052 L Ω t hb V V' V'' ν 1 ![v] (h_step_26873 ▸ h_step_39849) hli
  simp only [eq_of_nnreal_lem_198] at hs aux_sym_8921
  exact ⟨hs, h_step_26873 ▸ aux_sym_8921⟩

end aux_sym_5167.AuxNs6291
