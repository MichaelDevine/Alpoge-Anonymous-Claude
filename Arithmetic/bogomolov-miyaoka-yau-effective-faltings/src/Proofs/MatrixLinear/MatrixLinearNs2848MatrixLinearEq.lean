import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2848

open scoped NNReal

theorem matrix_linear_eq_lem_5348 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (μ : V → ℝ≥0) (v : V) :
    convex_measure_eq_lem_7024 Ω μ ![v] = μ v := by
  have hg : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω, g.1 0 0 = 1 := fun g => by
    have h := g.2
    rwa [Matrix.det_fin_one] at h
  have hc : ∀ g : Matrix.SpecialLinearGroup (Fin 1) Ω,
      ∏ i, μ (∑ j, g.1 i j • (![v] : Fin 1 → V) j) = μ v := fun g => by
    simp [hg g]
  unfold convex_measure_eq_lem_7024
  simp only [hc, ciInf_const]

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2848

namespace Arithmetic2.CoreArithmeticNs3662

open MatrixLinearNs2848

theorem submodule_eq_lem_362 : IsArtinGaloisEqPred1732 := by
  intro _ _ hSub h_step_hyp_6928 L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν W v hW core_arithmetic_eq_lem_15176 abs_sum_le_lem_246
  have h_mem_hyp_2074 : Submodule.span Ω (Set.range ![v]) = Ω ∙ v := by
    rw [Set.range_unique]; rfl
  have h_step_hyp_45128 : MatrixLinearLocalNs ν (Ω ∙ v) :=
    hSub L Ω t hb V V' V'' ν W _ hW ((Submodule.span_singleton_le_iff_mem v W).2 core_arithmetic_eq_lem_15176)
  have hli : LinearIndependent Ω ![v] := linearIndependent_unique_iff.2 abs_sum_le_lem_246
  obtain ⟨hs, IsPolyCoeffNatDegLePred6, -, -⟩ := h_step_hyp_6928 L Ω t hb V V' V'' ν 1 ![v] (h_mem_hyp_2074 ▸ h_step_hyp_45128) hli
  simp only [matrix_linear_eq_lem_5348] at hs IsPolyCoeffNatDegLePred6
  exact ⟨hs, h_mem_hyp_2074 ▸ IsPolyCoeffNatDegLePred6⟩

end Arithmetic2.CoreArithmeticNs3662
