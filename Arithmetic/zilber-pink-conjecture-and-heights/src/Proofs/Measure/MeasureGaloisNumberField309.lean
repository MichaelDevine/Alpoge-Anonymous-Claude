module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def AuxNs1736 (ω : AuxNs26) (Y : ℕ) (ζ : ℝ) : Prop :=
  ω.AuxNs397 Y ζ ∧ w.AuxStruct101 ω ∧ ∃ (m₀ : ℕ) (H : 𝓞 L) (𝔞 : Ideal (𝓞 L)), 0 < m₀ ∧ (m₀ : ℝ) ≤ w.aux_sym_9065 ∧
    Ideal.absNorm 𝔞 = Y ∧ (∀ x ∈ 𝔞, H ∣ (m₀ : 𝓞 L) * x) ∧
    (∀ φ : L →+* ℂ, (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ w.aux_sym_9065 * ‖φ (H : L)‖ ∧
      ‖φ (H : L)‖ ≤ w.aux_sym_9065 * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)) ∧
    ∀ P ∈ ω.S, w.aux_sym_3555 P 1 H ≠ 0 ∧ ∃ u : 𝓞 L,
      NumberField.house (u : L) ≤ ζ * (Y : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ∧
      w.aux_sym_3555 P 1 (H + (m₀ : 𝓞 L) * u) = 0 ∧ w.aux_sym_3555 P 2 (H + (m₀ : 𝓞 L) * u) ≠ 0

theorem AuxNs1736.mono {ω : AuxNs26} {Y : ℕ} {ζ ζ' : ℝ} (hζ : ζ ≤ ζ') (h : w.AuxNs1736 ω Y ζ) :
    w.AuxNs1736 ω Y ζ' := by
  obtain ⟨hT, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, h_step_13798, hP⟩ := h
  refine ⟨fun P h_step_32314 => ⟨(hT P h_step_32314).1, (hT P h_step_32314).2.trans ?_⟩, hIn, m₀, H, 𝔞, h0, hm, hN, hdvd, h_step_13798,
    fun P h_step_32314 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · obtain ⟨aux_sym_8036, u, hu, h1, h2⟩ := hP P h_step_32314
    exact ⟨aux_sym_8036, u, hu.trans (mul_le_mul_of_nonneg_right hζ (Real.rpow_nonneg (Nat.cast_nonneg _) _)), h1, h2⟩

theorem AuxNs1736.aux_decl_403 {ω : AuxNs26} {Y : ℕ} {ζ : ℝ} (h : w.AuxNs1736 ω Y ζ) : ω.AuxNs397 Y ζ := h.1

theorem AuxNs1736.aux_sym_1790 {ω : AuxNs26} {Y : ℕ} {ζ : ℝ} (h : w.AuxNs1736 ω Y ζ) : w.AuxStruct101 ω := h.2.1

def AuxNs5751 (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) (T' : ℝ) : Prop :=
  aux_sym_4585 c sc g T' ∧ w.AuxNs1736 sc.ω ⌊sc.lo⌋₊ (T' ^ c)⁻¹ ∧ w.aux_sym_9065 ^ 10 ≤ T'

def AuxNs3444 (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) : Prop := AuxNs1240 c sc g ∧ w.AuxNs5751 c sc g sc.T

theorem AuxNs5751.aux_lem_21635 {c c' : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {T' : ℝ} (hW : w.AuxNs5751 c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : w.AuxNs5751 c' sc g T' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241⟩, h_step_49311, aux_sym_10160⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have h_step_45884 : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ h_step_45884 hc
  have hinv : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  refine ⟨⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, aux_sym_10106, fun P hP => ?_, h_step_21241⟩, AuxNs1736.mono w hinv h_step_49311, aux_sym_10160⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  gcongr

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
