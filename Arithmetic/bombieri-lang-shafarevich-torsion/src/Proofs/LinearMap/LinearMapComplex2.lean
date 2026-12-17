import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.Submodule.SubmoduleLinearMapComplexEq2
set_option autoImplicit false
noncomputable section
open aux_sym_4033 aux_sym_4033.aux_sym_8701 UniformSpace
namespace aux_sym_7646.aux_sym_8701
theorem aux_lem_8124 : AuxStruct87 → auxDef_8099 := by
  intro o n N d a J
  have om := o.aux_sym_3143
  have aux_sym_6762 := o.aux_sym_1772
  obtain ⟨m, ⟨𝒢⟩⟩ := o.aux_sym_10825 n
  have h1 : ∀ G : J → aux_sym_7951 N, ∃ (Z Y : AuxNs6851 n) (ε : Z.M → aux_sym_5046 N) (Γ : Z.M → ℂ) (π : Y.M → Z.M) (Ω : Y.M → ℂ),
      (∃ (Z' : AuxNs6851 n) (ε' : Z'.M → aux_sym_5046 N) (Γ' : Z'.M → ℂ), AuxNs244 d G Z' ε' ∧ auxDef_2363 a Z' Γ') → AuxNs244 d G Z ε ∧ AuxNs151 a Z Γ Y π Ω := fun G => by
    by_cases h : ∃ (Z' : AuxNs6851 n) (ε' : Z'.M → aux_sym_5046 N) (Γ' : Z'.M → ℂ), AuxNs244 d G Z' ε' ∧ auxDef_2363 a Z' Γ'
    · obtain ⟨Z, ε, Γ, p, q⟩ := h
      obtain ⟨Y, π, Ω, r⟩ := o.aux_sym_4170 n a Z Γ q
      exact ⟨Z, Y, ε, Γ, π, Ω, fun _ => ⟨p, r⟩⟩
    · have Z : AuxNs6851 n := @AuxNs6851.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim
      exact ⟨Z, Z, fun _ => 0, fun _ => 0, id, fun _ => 0, fun q => (h q).elim⟩
  choose Z Y ε Γ π Ω aux_sym_5944 using h1
  have K := fun G => (om n _ 𝒢 (Y G)).1.some
  choose b hb using fun G => ((om n _ 𝒢 (Y G)).2 (K G)).2
  have ι := fun r => (AuxNs4929.aux_sym_369 (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → aux_sym_7951 N) →ₗ[ℂ] complexDef_525, AuxNs244 d G (Z G) (ε G) ∧ AuxNs151 a (Z G) (Γ G) (Y G) (π G) (Ω G) → ∀ ξ μ, auxDef_6963 d G ξ (ε G) μ →
      θ ξ = ((√((K G).aux_sym_332 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (aux_sym_317 (auxDef_10385 (b G) ((K G).aux_sym_1211 (μ ∘ π G)))) := fun G => by
    by_cases h : AuxNs244 d G (Z G) (ε G) ∧ AuxNs151 a (Z G) (Γ G) (Y G) (π G) (Ω G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (o.aux_sym_9640.1 n N d J G ξ _ _ h.1).2
    have c := (o.aux_sym_10278 n a _ _ _ _ _ h.2).2.2.2.2.1
    have f := fun ξ μ aux_sym_444 μ' p q => aux_sym_6762 n _ 𝒢 _ (K G) _ _ (hb G) (μ ∘ π G) (μ' ∘ π G) ((c _).1 ((v ξ).2 μ p).1) ((c _).1 ((v aux_sym_444).2 μ' q).1)
    refine (AuxNs4929.aux_eq_lem_16258 (fun ξ μ => auxDef_6963 d G ξ (ε G) μ) _ (v 0).1 (fun t ξ μ aux_sym_444 μ' p q => ⟨_, ((v ξ).2 μ p).2.2 t aux_sym_444 μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [show (t • μ + μ') ∘ π G = t • (μ ∘ π G) + μ' ∘ π G from rfl, ((f _ _ _ _ p q).1 t).2, map_add, map_add, map_add, map_smul, map_smul,
        map_smul, smul_add, smul_comm]
    · have e := (c (μ - μ')).2.1 (((v 0).2 μ p).2.1 μ' q)
      rw [show (μ - μ') ∘ π G = μ ∘ π G - μ' ∘ π G from rfl] at e
      rw [(f _ _ _ _ p q).2.1 e]
  choose θ hθ using h2
  refine ⟨θ, m, 𝒢, Z, Y, ε, Γ, π, Ω, K, fun G h => ⟨(aux_sym_5944 G h).1, (aux_sym_5944 G h).2, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (aux_sym_5944 G h)⟩
end aux_sym_7646.aux_sym_8701
