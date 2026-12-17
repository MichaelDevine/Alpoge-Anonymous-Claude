import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

theorem aux_lem_6029 : auxDef_5926 := by
  intro h_step_7988 aux_sym_9179 h_step_10487 h_step_9985 h_step_10585 h_step_21885 M Γ g g' hg hg'
  obtain ⟨c, hc, h_step_5169, z, hz, -⟩ := Γ.aux_sym_7162
  have hsep : auxDef_12956 M.F c.2 := (h_step_10487 M c hc).2.1
  have hbij : Function.Bijective fun s : M.K => s • KaehlerDifferential.D M.F M.K c.2 :=
    (h_step_7988 M.F M.K M.function.1).2.2 c.2 hsep
  obtain ⟨-, h_step_18697⟩ := ((aux_sym_9179 M.F M.K).1 g).mp hg
  have h_step_24950 : FiniteDimensional M.F (aux_decl_512 M.F M.K) := ((aux_sym_9179 M.F M.K).2 M.function).1
  obtain ⟨h_step_45727, h_step_54951⟩ := ((aux_sym_9179 M.auxDef_206 Γ.L).1 g').mp hg'
  have h_step_25778 : FiniteDimensional M.auxDef_206 (aux_decl_512 M.auxDef_206 Γ.L) := ((aux_sym_9179 M.auxDef_206 Γ.L).2 h_step_45727).1
  obtain ⟨-, -, -, -, hD, -⟩ := h_step_10585 M Γ z c hc h_step_5169 hz
  let φ : M.K →ₗ[M.F] Ω[M.K⁄M.F] :=
    { toFun := fun s => s • KaehlerDifferential.D M.F M.K c.2
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a s => by simp [smul_assoc] }
  let e : M.K ≃ₗ[M.F] Ω[M.K⁄M.F] := LinearEquiv.ofBijective φ hbij
  let E : Submodule M.F M.K := (aux_decl_512 M.F M.K).comap e.toLinearMap
  have aux_sym_5060 : E.map e.toLinearMap = aux_decl_512 M.F M.K :=
    Submodule.map_comap_eq_of_surjective e.surjective _
  let aux_sym_801 : E ≃ₗ[M.F] aux_decl_512 M.F M.K :=
    (e.submoduleMap E).trans (LinearEquiv.ofEq _ _ aux_sym_5060)
  have h_step_37586 : FiniteDimensional M.F E := LinearEquiv.finiteDimensional aux_sym_801.symm
  obtain ⟨E', h_step_42058, hrk⟩ := h_step_9985 M Γ E h_step_37586
  let aux_sym_2052 : E' →ₗ[M.auxDef_206] Ω[Γ.L⁄M.auxDef_206] :=
    { toFun := fun s => s.1 • KaehlerDifferential.D M.auxDef_206 Γ.L (Γ.ρ z)
      map_add' := fun a b => by simp [add_smul]
      map_smul' := fun a s => by simp [smul_assoc] }
  have hψ : ∀ s, aux_sym_2052 s ∈ aux_decl_512 M.auxDef_206 Γ.L := by
    intro s
    have hs : s.1 ∈ (E' : Set Γ.L) := s.2
    rw [h_step_42058] at hs
    obtain ⟨f, hf, aux_sym_6822⟩ := hs
    have hfE : f.1 • KaehlerDifferential.D M.F M.K z.1 ∈ aux_decl_512 M.F M.K := by
      rw [hz]; exact hf
    have := h_step_21885 M Γ f z hfE
    show s.1 • KaehlerDifferential.D M.auxDef_206 Γ.L (Γ.ρ z) ∈ aux_decl_512 M.auxDef_206 Γ.L
    rw [← aux_sym_6822]; exact this
  let ψ : E' →ₗ[M.auxDef_206] aux_decl_512 M.auxDef_206 Γ.L := LinearMap.codRestrict _ aux_sym_2052 hψ
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro s hs
    have h0 : s.1 • KaehlerDifferential.D M.auxDef_206 Γ.L (Γ.ρ z) = 0 := congrArg Subtype.val hs
    rcases smul_eq_zero.mp h0 with h | h
    · exact Subtype.ext h
    · exact absurd h hD
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [← h_step_18697, ← h_step_54951, ← aux_sym_801.finrank_eq, ← hrk]
  exact hle

end aux_sym_5167.AuxNs2369
