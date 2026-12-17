import Proofs.MvPolynomial.MvpolyMatrixDet30
import Proofs.Submodule.SubmoduleLinearMapComplexEq2
set_option autoImplicit false
noncomputable section
open aux_sym_4033 aux_sym_4033.aux_sym_8701 UniformSpace
namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_12355 : complexDef_411 → auxDef_11799 → complexNormDef → complexAnalyticDerivDef_12 → auxDef_11973 := by
  intro ge om aux_sym_6762 aux_sym_2124 n N d J
  obtain ⟨m, ⟨Γ⟩⟩ := ge n
  have h1 : ∀ G : J → aux_sym_7951 N, ∃ (Z : AuxNs6851 n) (ε : Z.M → aux_sym_5046 N), (∃ (Z' : AuxNs6851 n) (ε' : Z'.M → aux_sym_5046 N), AuxNs244 d G Z' ε') →
      AuxNs244 d G Z ε := fun G => by
    by_cases h : ∃ (Z' : AuxNs6851 n) (ε' : Z'.M → aux_sym_5046 N), AuxNs244 d G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@AuxNs6851.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε aux_sym_5944 using h1
  have K := fun G => (om n _ Γ (Z G)).1.some
  choose b hb using fun G => ((om n _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (AuxNs4929.aux_sym_369 (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → aux_sym_7951 N) →ₗ[ℂ] complexDef_525, AuxNs244 d G (Z G) (ε G) → ∀ ξ μ, auxDef_6963 d G ξ (ε G) μ →
      θ ξ = ((√((K G).aux_sym_332 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (aux_sym_317 (auxDef_10385 (b G) ((K G).aux_sym_1211 μ))) := fun G => by
    by_cases h : AuxNs244 d G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (aux_sym_2124.1 n N d J G ξ _ _ h).2
    have f := fun ξ μ aux_sym_444 μ' p q => aux_sym_6762 n _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v aux_sym_444).2 μ' q).1
    refine (AuxNs4929.aux_eq_lem_16258 (fun ξ μ => auxDef_6963 d G ξ (ε G) μ) _ (v 0).1 (fun a ξ μ aux_sym_444 μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a aux_sym_444 μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_comm]
    · rw [(f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)]
  choose θ hθ using h2
  refine ⟨θ, m, Γ, Z, ε, K, fun G h => ⟨aux_sym_5944 G h, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (aux_sym_5944 G h)⟩

end aux_sym_7646.aux_sym_8701
