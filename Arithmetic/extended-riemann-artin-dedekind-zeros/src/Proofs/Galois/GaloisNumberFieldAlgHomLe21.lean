module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Galois.GaloisNumberFieldExp2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe42
public import Proofs.Measure.MeasurableGaloisNumberField
public import Proofs.Galois.GaloisNumberFieldAlgHomLe31
public import Proofs.Galois.GaloisNumberFieldAlgHomLe47
public import Proofs.Galois.GaloisNumberFieldAlgHomLe50

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs3715.aux_lem_53 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      (∀ p : R.supp, ∀ b : Fin AuxStruct101.I,
        (R.L' p).AlgHomExpLogStruct AuxStruct101.a₀ (fun k : {k : R.AuxStruct203 // R.auxDef_8728 k = b} => R.S k.1) AuxStruct101.sc.n ⌈AuxStruct101.x ^ (a + 3)⌉₊) ∧
      (∀ (p : R.supp) (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
          R.S k ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin AuxStruct101.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).aux_sym_7328 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
          R.S k ((R.L' p).aux_sym_2504 ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ AuxStruct101.sc.n) ∧
      (∀ k, AuxNs5212 AuxStruct101.w R.sc' R.aux_sym_2847 R.B' AuxStruct101.aux_sym_3042 (algHomDef_93 AuxStruct101.a₀ (R.S k))) ∧
      aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 AuxStruct101.q ∧ aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 R.q' ∧
      (∀ p : R.supp, (R.L' p).auxDef_6628 AuxStruct101.aux_sym_3042 AuxStruct101.aux_sym_3042 AuxStruct101.q ∧ (R.L' p).AuxNs421 AuxStruct101.aux_sym_3042 (AuxStruct101.aux_sym_3042 / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((AuxStruct101.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.finsetDef_14, (R.L' p).auxDef_6628 AuxStruct101.sc.n R.r' AuxStruct101.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).AuxNs421 AuxStruct101.aux_sym_3042 AuxStruct101.sc.n R.q') ∧
      (Fintype.card AuxStruct101.w.D : ℝ) * R.q' ≤ R.sc'.τ * AuxStruct101.q / 32 ∧
      (Fintype.card R.AuxStruct203 : ℝ) ≤ R.Z ∧ R.logCardDef_2 ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := AuxNs1279.flat (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := AuxNs1279.aux_decl_327 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := AuxNs1279.aux_sym_939 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := AuxNs1279.aux_decl_282 (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_step_17870, h₅⟩ := AuxNs1279.aux_sym_244 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := AuxNs1279.aux_sym_9519 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max h_step_17870 c₆)))), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc₁, hc₂, hc₃, hc₄, h_step_26086, h_step_48336⟩ := hc
  obtain ⟨x₁, g₁⟩ := h₁ h_step_22687 hc₁ aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, g₂⟩ := h₂ h_step_22687 hc₂ aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₃, g₃⟩ := h₃ h_step_22687 hc₃ aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₄, g₄⟩ := h₄ h_step_22687 hc₄ aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₅, h_step_40358⟩ := h₅ h_step_22687 h_step_26086 aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₆, h_step_34614⟩ := h₆ h_step_22687 h_step_48336 aux_sym_10075 aux_sym_1105 c B
  refine ⟨max x₁ (max x₂ (max x₃ (max x₄ (max x₅ x₆)))), fun AuxStruct101 R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hx₁, hx₂, hx₃, h_step_11152, h_step_39124, h_step_8949⟩ := hx
  have f := g₁ AuxStruct101 R hx₁
  obtain ⟨o₁, o₂⟩ := g₂ AuxStruct101 R hx₂
  have t := g₃ AuxStruct101 R hx₃
  obtain ⟨a₁, a₂, a₃⟩ := g₄ AuxStruct101 R h_step_11152
  obtain ⟨s₁, s₂, s₃⟩ := h_step_40358 AuxStruct101 R h_step_39124
  obtain ⟨k₁, k₂⟩ := h_step_34614 AuxStruct101 R h_step_8949
  exact ⟨f, o₁, o₂, t, a₁, a₂, s₁, s₂, s₃, a₃, k₁, k₂⟩

end aux_sym_10207
