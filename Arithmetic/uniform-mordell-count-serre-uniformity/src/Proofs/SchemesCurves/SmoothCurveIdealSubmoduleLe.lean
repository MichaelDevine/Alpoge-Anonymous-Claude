import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs454

theorem ideal_submodule_le_lem {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (P : ValuationSubring K) (hF : ∀ c : F, algebraMap F K c ∈ P) (hδ : ∀ f ∈ P, δ f ∈ P)
    {ω : Ω[K⁄F]} (hω : ω ∈ formsOn F (P : Set K)) : δ.liftKaehlerDifferential ω ∈ P := by
  unfold formsOn at hω
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, u, hu, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem hc (hδ u hu)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul K a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hF a) hx

end SchemesCurvesNs454

theorem SchemesCurvesNs454 : IsCoreArithmeticEqPred1012 := by
  intro h_eq_hyp_6574 h_step_hyp_47210 M Γ s z hs
  simp only [core_arithmetic_eq_lem_2900, Submodule.mem_iInf]
  intro Q hQ
  obtain ⟨A, hA⟩ := h_eq_hyp_6574 M Γ Q hQ
  obtain ⟨c, hc, h_step_hyp_61688, -⟩ := hA.artin_galois_eq_lem_7100
  have h_mem_hyp_452 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (h_step_hyp_61688 hx)
  obtain ⟨-, h_step_hyp_35344, -⟩ := M.atlas.artin_galois_eq_lem_7100 c hc
  obtain ⟨δ, -, -, h_le_hyp_7578, -, h_step_hyp_26672⟩ := h_step_hyp_47210 M Γ ⟨c.2, h_mem_hyp_452 h_step_hyp_35344⟩ c hc h_mem_hyp_452 rfl
  obtain ⟨f', hf', hDz⟩ := h_step_hyp_26672 z
  have hsA : s.1 * f'.1 ∈ A := by
    obtain ⟨a, ha, h_le_hyp_12114⟩ := hA.normal (s.1 * f'.1) (fun P hP h_eq_hyp_2550 => by
      simp only [core_arithmetic_eq_lem_2900, Submodule.mem_iInf] at hs
      have h1 := SchemesCurvesNs454.ideal_submodule_le_lem δ P hP (h_le_hyp_7578 P hP (fun x hx => h_eq_hyp_2550 (h_step_hyp_61688 hx)))
        (hs P hP)
      rwa [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, ← hf',
        smul_eq_mul] at h1)
    exact hA.tensor_liouville_exists_lem_34 _ (mul_mem s.2 f'.2) a ha h_le_hyp_12114
  rw [hDz, smul_smul, ← map_mul]
  apply Submodule.subset_span
  refine ⟨Γ.ρ (s * f'), ?_, Γ.ρ ⟨c.2, h_mem_hyp_452 h_step_hyp_35344⟩, ?_, rfl⟩
  · rw [← hA.image]; exact ⟨s * f', hsA, rfl⟩
  · rw [← hA.image]; exact ⟨_, h_step_hyp_61688 h_step_hyp_35344, rfl⟩

end Arithmetic2.SmoothCurve
