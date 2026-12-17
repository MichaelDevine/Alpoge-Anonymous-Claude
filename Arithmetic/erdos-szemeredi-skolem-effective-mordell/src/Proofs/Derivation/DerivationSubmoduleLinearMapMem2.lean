import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs3182

theorem aux_sym_2630 {F K : Type} [Field F] [Field K] [Algebra F K] (δ : Derivation F K K)
    (P : ValuationSubring K) (hF : ∀ c : F, algebraMap F K c ∈ P) (hδ : ∀ f ∈ P, δ f ∈ P)
    {ω : Ω[K⁄F]} (hω : ω ∈ submoduleDef_49 F (P : Set K)) : δ.liftKaehlerDifferential ω ∈ P := by
  unfold submoduleDef_49 at hω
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

end AuxNs3182

theorem AuxNs3182 : auxDef_4803 := by
  intro h_step_37764 h_step_41732 M Γ s z hs
  simp only [aux_decl_512, Submodule.mem_iInf]
  intro Q hQ
  obtain ⟨A, hA⟩ := h_step_37764 M Γ Q hQ
  obtain ⟨c, hc, h_step_54585, -⟩ := hA.aux_sym_7565
  have h_step_5169 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hA.le (h_step_54585 hx)
  obtain ⟨-, h_step_31160, -⟩ := M.atlas.aux_sym_7565 c hc
  obtain ⟨δ, -, -, h_step_27092, -, h_step_23599⟩ := h_step_41732 M Γ ⟨c.2, h_step_5169 h_step_31160⟩ c hc h_step_5169 rfl
  obtain ⟨f', hf', hDz⟩ := h_step_23599 z
  have hsA : s.1 * f'.1 ∈ A := by
    obtain ⟨a, ha, h_step_43564⟩ := hA.normal (s.1 * f'.1) (fun P hP h_step_14678 => by
      simp only [aux_decl_512, Submodule.mem_iInf] at hs
      have h1 := AuxNs3182.aux_sym_2630 δ P hP (h_step_27092 P hP (fun x hx => h_step_14678 (h_step_54585 hx)))
        (hs P hP)
      rwa [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, ← hf',
        smul_eq_mul] at h1)
    exact hA.aux_sym_2694 _ (mul_mem s.2 f'.2) a ha h_step_43564
  rw [hDz, smul_smul, ← map_mul]
  apply Submodule.subset_span
  refine ⟨Γ.ρ (s * f'), ?_, Γ.ρ ⟨c.2, h_step_5169 h_step_31160⟩, ?_, rfl⟩
  · rw [← hA.image]; exact ⟨s * f', hsA, rfl⟩
  · rw [← hA.image]; exact ⟨_, h_step_54585 h_step_31160, rfl⟩

end aux_sym_5167.AuxNs2369
