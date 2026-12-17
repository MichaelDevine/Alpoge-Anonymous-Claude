module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe165
public import Proofs.Measure.MeasureGaloisNumberFieldLe259
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem swap (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r₁ F → E.AuxNs232 m r₂ F' → E.algHomDef_125 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AuxNs421 m (r₁ + r₂) Q →
      E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, aux_sym_7570 E.w E.sc m (q z)) → E.auxDef_4480 X →
      E.auxDef_846 F F' t q X ≤
        E.auxDef_846 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ring_hom_alg_hom_le_lem_2 hH κ k
  obtain ⟨c₂, h₂⟩ := ring_hom_alg_hom_le_lem_6 hH κ k
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749 hle hQ hS1 hS2 aux_sym_2784
    h_step_14307 hqz h_step_12497 aux_sym_5952
  have hi : i < r₁ := by
    have h := (hle x).1
    rw [htx] at h
    exact h
  have hj : j < r₂ := by
    have h := (hle x).2
    rw [htx] at h
    exact h
  obtain ⟨τ, j₁, hj₁, aux_sym_5024⟩ := hF.2.1 i hi
  obtain ⟨τ', j₂, hj₂, h_step_8220⟩ := hF'.2.1 j hj
  by_cases hk : RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
  · exact h₁ E (AuxNs149.mono (le_max_left _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF
      hF' h_step_8167 hxy htx h_step_40749 hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ aux_sym_5024 h_step_8220 hk
  · exact h₂ E (AuxNs149.mono (le_max_right _ _) hE) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF
      hF' h_step_8167 hxy htx h_step_40749 hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ aux_sym_5024 h_step_8220 hk

end aux_sym_10207.AuxNs3964

end
