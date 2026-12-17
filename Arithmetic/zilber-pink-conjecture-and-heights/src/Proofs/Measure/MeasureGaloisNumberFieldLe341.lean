module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs14
public import Proofs.Measure.MeasureGaloisNumberFieldLe321
public import Proofs.Measure.MeasureGaloisNumberFieldLe313
public import Proofs.Measure.MeasureGaloisNumberField279
public import Proofs.Galois.GaloisNumberFieldAlgHom42

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_finset_le_lem_4 (hH : expNnrealDef_4 L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ h_step_42504 : ℕ, c₂ ≤ h_step_42504 ∧ ∀ cF : ℕ, h_step_42504 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    Nonempty (AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps) := by
  obtain ⟨aux_sym_9065, aux_sym_10160, hL⟩ := alg_hom_finset_le_lem_12 hH c₂ hc₂
  obtain ⟨aux_sym_6769, h_step_43568, hC⟩ := alg_hom_finset_le_lem_14 hH c₂ hc₂
  refine ⟨max aux_sym_9065 aux_sym_6769, le_trans aux_sym_10160 (le_max_left _ _), ?_⟩
  intro cF hcF
  obtain ⟨cS, hS⟩ := aux_le_lem_9610 (L := L) c₂ cF (by omega)
  obtain ⟨c₁, hL'⟩ := hL cF (le_trans (le_max_left _ _) hcF)
  obtain ⟨c₃, hC'⟩ := hC cF (le_trans (le_max_right _ _) hcF)
  refine ⟨max cS (max c₁ c₃), ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s hyp
  have h_step_13127 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨sc₂, hI⟩ := hS w sc g (AuxNs1686.AuxNs3444.mono w h_step_13127 hyp.aux_sym_7415) hyp.eta
  obtain ⟨lv⟩ := hL' c hc₁ w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp sc₂ hI
  have hK := hC' c hc₃ w sc g σ κ iA aux_sym_6470 S q J Θ X V Ps s hyp sc₂ hI
  choose K hK using hK
  exact ⟨⟨sc₂, hI, lv, K, fun p hp ↦ (hK p hp).1, fun p hp ↦ (hK p hp).2.1, fun p hp ↦ (hK p hp).2.2⟩⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869
