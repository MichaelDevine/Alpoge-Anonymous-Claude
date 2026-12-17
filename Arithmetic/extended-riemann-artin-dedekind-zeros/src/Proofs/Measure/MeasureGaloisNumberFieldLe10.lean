module

public import Proofs.Galois.GaloisNumberFieldDistLe21
public import Proofs.Measure.MeasureGaloisNumberFieldEq83
public import Proofs.Measure.MeasureGaloisNumberField166
public import Proofs.Measure.MeasureGaloisNumberField54
public import Proofs.Measure.MeasureGaloisNumberField15

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_10550 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.B (E.S.aux_sym_344 (F.u)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.aux_sym_344 (F.u ⊞₂ AuxNs2213.finsetDef_253 F)) := by
  intro k
  obtain ⟨κ, cs, hs⟩ := AuxNs4336.aux_sym_16 hH
  obtain ⟨aux_sym_6806, cr, hr⟩ := aux_eq_zero_lem_283 (L := L) κ (k + 1)
  obtain ⟨aux_sym_3011, co, ho⟩ := AuxNs4336.aux_sym_8686 hH (aux_sym_6806 + 1)
  obtain ⟨cp, hp⟩ := AuxNs4336.aux_sym_233 hH (aux_sym_6806 + 1)
  obtain ⟨cl, hl⟩ := AuxNs4336.AuxNs336 hH (k + 1)
  refine ⟨aux_sym_3011, cs + cr + co + cp + cl, ?_⟩
  intro E hE F hR
  obtain ⟨hy0, h_step_16070, hu0, h_step_51652, hw0, hwn⟩ := hs E (hE.mono (by omega)) F
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hb : 0 < E.g.β := E.g.fld_2271
  have ho' := ho E (hE.mono (by omega)) F hR
  have hp' := hp E (hE.mono (by omega)) F
  have hl' := hl E (hE.mono (by omega)) F
  have h_step_12450 : 2 * E.Z⁻¹ ≤ 1 := by
    calc 2 * E.Z⁻¹ = 2 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one h_step_1054]; linarith
  have h2 : 2 * (E.Z ^ (aux_sym_6806 + 1))⁻¹ ≤ (E.Z ^ aux_sym_6806)⁻¹ := by
    have hi : 0 ≤ (E.Z ^ aux_sym_6806)⁻¹ := inv_nonneg.2 (pow_nonneg h_step_1054.le _)
    calc 2 * (E.Z ^ (aux_sym_6806 + 1))⁻¹ = (E.Z ^ aux_sym_6806)⁻¹ * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.Z ^ aux_sym_6806)⁻¹ * 1 := mul_le_mul_of_nonneg_left h_step_12450 hi
      _ = (E.Z ^ aux_sym_6806)⁻¹ := mul_one _
  have h_step_45035 : aux_sym_6129 (E.S.aux_sym_27 (AuxNs4336.u₀ F)) (E.S.aux_sym_27 (AuxNs4336.aux_sym_6227 F)) - aux_sym_6129 (AuxNs4336.u₀ F) (AuxNs4336.aux_sym_6227 F) ≤
      (E.Z ^ aux_sym_6806)⁻¹ := by linarith
  have h_step_45986 := hr E (hE.mono (by omega)) F.B (AuxNs4336.u₀ F) (AuxNs4336.aux_sym_6227 F) hy0 hu0 hw0 h_step_16070 h_step_51652 hwn h_step_45035
  rw [AuxNs4336.aux_eq_lem_5840, ← AuxNs4336.aux_lem_68] at h_step_45986
  have h_step_1806 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hi : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hb.le (inv_nonneg.2 (pow_nonneg h_step_1054.le _))
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 = (E.g.β * (E.Z ^ k)⁻¹) * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left h_step_12450 hi
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end aux_sym_10207.AuxNs3964.AuxNs2213

end
