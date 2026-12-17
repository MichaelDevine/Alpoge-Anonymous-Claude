module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Measure.MeasureGaloisNumberFieldEq7
public import Proofs.Measure.MeasureGaloisNumberField174
public import Proofs.Measure.MeasureGaloisNumberFieldEq53
public import Proofs.Measure.MeasureGaloisNumberFieldLe200
public import Proofs.ZMod.ZmodFinsetCard17

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_6598 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 F.finsetDef_305) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 F.auxDef_5833) := by
  intro k
  obtain ⟨aux_sym_5336, c1, h1⟩ := AuxNs6460.aux_sym_2300 hH (k + 2)
  obtain ⟨aux_sym_5555, c2, h2⟩ := AuxNs6460.add hH (k + 2)
  obtain ⟨aux_sym_3657, aux_sym_10146, h3⟩ := AuxNs6460.aux_sym_7026 hH (k + 2)
  refine ⟨max aux_sym_5336 (max aux_sym_5555 aux_sym_3657), max c1 (max c2 aux_sym_10146), ?_⟩
  intro E hE F hF
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_505 : ∀ {m r : ℕ} {a : aux_sym_4209 L} {δ δ' : ℝ}, δ ≤ δ' → E.AuxNs2658 m r δ a → E.AuxNs2658 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595
    exact (h q q' X X' e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595).trans hδ
  have aux_sym_9911 : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  obtain ⟨m, C, hC, hCf, h_step_21196⟩ := aux_sym_141.AuxNs5544.ZmodFinsetNs4.aux_exists_lem_426 F.X
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (h_step_505 (aux_sym_9911 (le_max_left _ _)) hF)
  have e2 := h2 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (h_step_505 (aux_sym_9911 (le_max_of_le_right (le_max_left _ _))) hF) C hC hCf h_step_21196
  have aux_sym_7858 := h3 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (h_step_505 (aux_sym_9911 (le_max_of_le_right (le_max_right _ _))) hF)
  rw [AuxNs6460.aux_lem_537 F C hC hCf h_step_21196] at e2
  have hk : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.fld_2271
    have e : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : 3 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith
    have h_step_48525 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 3 * (E.g.β * ((E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹))
        = 3 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end aux_sym_10207.AuxNs3964

end
