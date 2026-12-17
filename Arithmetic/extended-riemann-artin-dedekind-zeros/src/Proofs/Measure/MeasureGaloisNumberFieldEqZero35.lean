module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero19
public import Proofs.Measure.MeasureGaloisNumberFieldLe215
public import Proofs.Measure.MeasureGaloisNumberField178
public import Proofs.Measure.MeasureGaloisNumberFieldLe264
public import Proofs.Measure.MeasureGaloisNumberField38

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_2126 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : AuxNs4072 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.aux_sym_7328 →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.expDef_32 i)) →
      E.AuxNs2627 m (E.aux_sym_8338 v) q → E.AuxNs2658 m r (E.Z ^ k')⁻¹ (E.aux_sym_8338 v) → E.AuxNs421 m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
      E.auxDef_5233 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 v) q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) := by
  intro k
  obtain ⟨c0, h0⟩ := alg_hom_exp_eq_zero_lem hH k
  obtain ⟨aux_sym_5555, c2, h2⟩ := aux_le_lem_5054 hH (k + 3)
  obtain ⟨aux_sym_3657, aux_sym_10146, h3⟩ := aux_le_lem_3437 hH (k + 3)
  obtain ⟨aux_sym_9236, aux_sym_10046, h4⟩ := aux_le_lem_6598 hH (k + 3)
  obtain ⟨aux_sym_4183, aux_sym_4544, h5⟩ := aux_le_lem_7707 hH (k + 3)
  refine ⟨max (max aux_sym_5555 aux_sym_3657) (max aux_sym_9236 aux_sym_4183), max (max c0 (max c2 aux_sym_10146)) (max aux_sym_10046 aux_sym_4544), ?_⟩
  intro E hE m m' r q _ σ α τ i v X hm hmm hrm h_step_38147 hmn hi hσ h_step_17872 h_step_41279 hα0 h_step_45532 h_step_42465 h_step_34073 h_step_31698 h_step_51285 hq hX
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_1054 : 0 < E.Z := by linarith
  have h_step_505 : ∀ {m r : ℕ} {a : aux_sym_4209 L} {δ δ' : ℝ}, δ ≤ δ' → E.AuxNs2658 m r δ a → E.AuxNs2658 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' h1 h2 h3 h4 h5
    exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ
  have aux_sym_9911 : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have hk : 4 * (E.g.β * (E.Z ^ (k + 3))⁻¹) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have hβ := E.g.fld_2271
    have e : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : (E.Z ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      nlinarith
    have h_step_48525 : 0 < E.g.β * (E.Z ^ (k + 1))⁻¹ := by positivity
    rw [e]
    calc 4 * (E.g.β * ((E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹))
        = 4 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := one_mul _
  refine h0 E (hE.mono (le_max_of_le_left (le_max_left _ _))) _ ?_ m m' r q σ α τ i v X hm hmm hrm h_step_38147 hmn
    hi hσ h_step_17872 h_step_41279 hα0 h_step_45532 h_step_42465 h_step_34073 h_step_31698 h_step_51285 hq hX
  intro F hF
  have e2 := h2 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))) F
    (h_step_505 (aux_sym_9911 (le_max_of_le_left (le_max_left _ _))) hF)
  have aux_sym_7858 := h3 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))) F
    (h_step_505 (aux_sym_9911 (le_max_of_le_left (le_max_right _ _))) hF)
  have aux_sym_755 := h4 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (h_step_505 (aux_sym_9911 (le_max_of_le_right (le_max_left _ _))) hF)
  have aux_sym_6595 := h5 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (h_step_505 (aux_sym_9911 (le_max_of_le_right (le_max_right _ _))) hF)
  linarith

end aux_sym_10207.AuxNs3964

end
