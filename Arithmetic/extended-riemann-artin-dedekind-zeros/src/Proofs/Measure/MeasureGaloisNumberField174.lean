module
public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.Measure.MeasureGaloisNumberFieldLe142
public import Proofs.Measure.MeasureGaloisNumberFieldLe116

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem add (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      ∀ {m : ℕ} (C : aux_sym_1797 → Fin m), AuxNs2909 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      auxDef_10189 C (fun ω => (F.X.V ω, F.X.A ω)) →
      auxDef_10189 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      E.S.b F.B (E.S.aux_sym_344 (finsetDef_164 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 (finsetDef_164 F ⊞₂ finsetDef_405 F C)) := by
  intro k
  obtain ⟨aux_sym_5336, c1, h1⟩ := AuxNs6324.aux_le_lem_10376 hH (k + 1)
  obtain ⟨aux_sym_5555, c2, h2⟩ := AuxNs6324.aux_le_lem_10406 hH (k + 1)
  refine ⟨max aux_sym_5336 aux_sym_5555, max c1 c2, ?_⟩
  intro E hE F hF m C hC hCf h_step_21196
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_505 : ∀ {m r : ℕ} {a : aux_sym_4209 L} {δ δ' : ℝ}, δ ≤ δ' → E.AuxNs2658 m r δ a → E.AuxNs2658 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595
    exact (h q q' X X' e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595).trans hδ
  have aux_sym_9911 : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have e1 := h1 E (hE.mono (le_max_left _ _)) F (h_step_505 (aux_sym_9911 (le_max_left _ _)) hF) C hC hCf h_step_21196
  have e2 := h2 E (hE.mono (le_max_right _ _)) F (h_step_505 (aux_sym_9911 (le_max_right _ _)) hF) C hC hCf h_step_21196
  have hk : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hβ := E.g.fld_2271
    have e : (E.Z ^ (k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
      rw [← mul_inv, ← pow_succ]
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    have h_step_48525 : 0 < E.g.β * (E.Z ^ k)⁻¹ := by positivity
    rw [e]
    calc 2 * (E.g.β * ((E.Z ^ k)⁻¹ * E.Z⁻¹))
        = 2 * E.Z⁻¹ * (E.g.β * (E.Z ^ k)⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ k)⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ := one_mul _
  linarith

end aux_sym_10207.AuxNs3964.AuxNs6460

end
