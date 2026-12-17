import Proofs.Submodule.SubmoduleLocalRingAlgHom

namespace aux_sym_5167.AuxNs6291

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_sym_9762.aux_sym_210 (P : aux_sym_9762 k F) : P.aux_sym_61 0 = 0 := by
  unfold aux_sym_9762.aux_sym_61
  simp only [ZeroMemClass.zero_mem, if_true]
  unfold aux_sym_9762.localRingDef_6
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem Frame.aux_ne_zero_lem_598 (hC : algHomDef_173) (hE : auxDef_7911) (hO : derivationDef_38) (Φ : Frame k F)
    (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) : Φ.D z ≠ 0 := by
  have hnc : ∀ c : k, z ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.aux_sym_210] at hz
      exact absurd hz (by norm_num)
    · rw [hc, hC k F P c h0] at hz
      exact absurd hz (by norm_num)
  obtain ⟨aux_sym_1382, hDz⟩ := hE k F z hnc
  intro h
  have hD := hO k F aux_sym_1382 Φ.D z hDz
  rw [h, zero_smul] at hD
  have := Φ.hD
  rw [hD] at this
  simp at this

theorem Frame.aux_ne_zero_lem_1183 (hC : algHomDef_173) (hE : auxDef_7911) (hO : derivationDef_38) (hK : auxDef_10702) (Φ : Frame k F)
    (P : aux_sym_9762 k F) {z : F} (hz : P.aux_sym_61 z = 1) : Φ.D z ≠ 0 ∧ Φ.K P = -(P.aux_sym_61 (Φ.D z)) :=
  ⟨Φ.aux_ne_zero_lem_598 hC hE hO P hz, hK k F Φ P z hz⟩

end aux_sym_5167.AuxNs6291
