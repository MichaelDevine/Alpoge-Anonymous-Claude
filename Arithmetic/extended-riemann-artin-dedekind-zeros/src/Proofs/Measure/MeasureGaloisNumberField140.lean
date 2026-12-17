module

public import Proofs.Measure.MeasureGaloisNumberFieldLe203
public import Proofs.Measure.MeasureGaloisNumberField241
import Proofs.Measure.MeasureFilterDist22

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_22579 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {a : aux_sym_1797 → Γ} {b : aux_sym_1797 → Δ}
    {c : aux_sym_1797 → Θ} (h : AuxNs2909 fun ω => (a ω, b ω, c ω)) : AuxNs2909 (aux_sym_352 b a) := by
  let e : Γ × Δ × Θ ≃ (Δ × Γ) × Θ :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun q => (q.1.2, q.1.1, q.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : AuxNs2909 (aux_sym_352 (aux_sym_352 b a) c) := AuxNs2796.aux_lem_29502 h e.bijective
  exact AuxNs2909.aux_decl_90 h2

theorem aux_lem_7015 {E : AuxNs3964 L} {m r : ℕ} {δ δ' : ℝ} {a : aux_sym_4209 L} (h : E.AuxNs2658 m r δ a) (hδ : δ ≤ δ') :
    E.AuxNs2658 m r δ' a := by
  intro q q' _ _ X X' hs hs' hX hX' hp
  exact (h q q' X X' hs hs' hX hX' hp).trans hδ

theorem aux_le_lem_2528 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_344 F.auxDef_5833) - F.σ 0 * H F.X.V - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.aux_sym_594 (E.S.aux_sym_344 F.auxDef_5833) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := AuxNs6305.aux_decl_213 hH k
  obtain ⟨k₂, c₂, h₂⟩ := AuxNs6305.aux_lem_63 hH k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE F hR => ?_⟩
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_14199 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_5944
  have hR₁ : E.AuxNs2658 F.m F.r (E.Z ^ k₁)⁻¹ (E.aux_sym_8338 F.v) :=
    aux_lem_7015 hR (inv_anti₀ (pow_pos h_step_14199 _) (pow_le_pow_right₀ aux_sym_5944 (le_max_left _ _)))
  have hR₂ : E.AuxNs2658 F.m F.r (E.Z ^ k₂)⁻¹ (E.aux_sym_8338 F.v) :=
    aux_lem_7015 hR (inv_anti₀ (pow_pos h_step_14199 _) (pow_le_pow_right₀ aux_sym_5944 (le_max_right _ _)))
  have hU : AuxNs2909 (aux_sym_352 F.X.V F.X.aux_sym_1535) := aux_lem_22579 F.X.aux_sym_4795
  obtain ⟨u', hp, h_step_19063, hfix, h_step_1592⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) hU 1
  rw [one_smul] at h_step_19063 hfix h_step_1592
  have a := h₁ E (hE.mono (le_max_left _ _)) F hR₁ u' hp h_step_19063 hfix h_step_1592
  have b := h₂ E (hE.mono (le_max_right _ _)) F hR₂ u' hp h_step_19063 hfix h_step_1592
  linarith

end aux_sym_10207.AuxNs3964.AuxNs4305

end
