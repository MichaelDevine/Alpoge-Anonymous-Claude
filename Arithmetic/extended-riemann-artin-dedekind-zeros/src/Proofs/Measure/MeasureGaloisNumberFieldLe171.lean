module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureExists
public import Proofs.Measure.MeasureGaloisNumberFieldLe28
public import Proofs.Measure.MeasureGaloisNumberFieldLe153
public import Proofs.Measure.MeasureGaloisNumberFieldLe189
public import Proofs.Measure.MeasureGaloisNumberFieldEq102

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5390
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_card_le_lem : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : aux_sym_4209 L) (b : ι → aux_sym_4209 L)
      (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
      (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.AuxNs2627 m s₀ (E.P ^ e) → E.AuxNs2627 m s₀ (E.P ^ e * E.Υ ^ 2) → E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.AuxNs2627 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.AuxNs2627 m (b z) (E.P ^ e)) →
      E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₀ → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (b z)) →
      E.AuxNs421 m r (E.P ^ e) → E.AuxNs421 m r (E.P ^ e * E.Υ ^ 4) →
      AuxNs2909 (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 X Y) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ Y ⊞₂ E.finsetDef_88 b (fun _ => E.P ^ e) T))
          (E.S.aux_sym_27 (E.ℛ.aux_sym_3555 s₁ _ (E.aux_sym_10502 (E.zmodDef_105 r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.aux_sym_3555 s₀ _ X ⊞₂
        E.finsetDef_88 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨aux_sym_5336, c1, h1⟩ := AuxNs1842.dist_card_le_lem_13 (L := L) κ (k + 1)
  obtain ⟨aux_sym_5555, c2, h2⟩ := AuxNs1842.dist_card_le_lem_3 (L := L) κ (k + 1)
  obtain ⟨aux_sym_3657, aux_sym_10146, h3⟩ := AuxNs1842.dist_card_le_lem_9 (L := L) κ (k + 1)
  obtain ⟨aux_sym_9236, aux_sym_10046, h4⟩ := AuxNs1842.dist_card_le_lem_6 (L := L) κ (k + 1)
  refine ⟨max (max aux_sym_5336 aux_sym_5555) (max aux_sym_3657 aux_sym_9236), max (max c1 c2) (max aux_sym_10146 aux_sym_10046), ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr aux_sym_8919 hs aux_sym_706 h_step_14599 hf1 h_step_5156 hfb h_step_12408 hR1 hRb hS hS' hU
  have h_step_1054 : 0 < E.Z := by linarith [E.aux_sym_5516]
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h_step_29834 : ∀ {j : ℕ}, j ≤ max (max aux_sym_5336 aux_sym_5555) (max aux_sym_3657 aux_sym_9236) → ∀ {a : aux_sym_4209 L},
      E.AuxNs2658 m r (E.Z ^ (max (max aux_sym_5336 aux_sym_5555) (max aux_sym_3657 aux_sym_9236)))⁻¹ a → E.AuxNs2658 m r (E.Z ^ j)⁻¹ a :=
    fun hj _ ha => AuxNs3964.AuxNs2658.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos h_step_1054 _) (pow_le_pow_right₀ aux_sym_1266 hj)) ha
  obtain ⟨H', hU'⟩ := AuxNs1842.aux_exists_lem_9 (Θ := aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have e1 := h1 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr aux_sym_8919 hs aux_sym_706 h_step_14599 hf1 h_step_5156 hfb (h_step_29834 (by simp) h_step_12408) (h_step_29834 (by simp) hR1)
    (fun z => h_step_29834 (by simp) (hRb z)) hS hS' hU'
  have e2 := h2 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr aux_sym_8919 hs aux_sym_706 h_step_14599 hf1 h_step_5156 hfb (h_step_29834 (by simp) h_step_12408) (h_step_29834 (by simp) hR1)
    (fun z => h_step_29834 (by simp) (hRb z)) hS hS' hU'
  have aux_sym_7858 := h3 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr aux_sym_8919 hs aux_sym_706 h_step_14599 hf1 h_step_5156 hfb (h_step_29834 (by simp) h_step_12408) (h_step_29834 (by simp) hR1)
    (fun z => h_step_29834 (by simp) (hRb z)) hS hS' hU'
  have aux_sym_755 := h4 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr aux_sym_8919 hs aux_sym_706 h_step_14599 hf1 h_step_5156 hfb (h_step_29834 (by simp) h_step_12408) (h_step_29834 (by simp) hR1)
    (fun z => h_step_29834 (by simp) (hRb z)) hS hS' hU'
  have h_step_45489 : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h4 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_step_1054]
      linarith [E.aux_sym_5516]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg h_step_1054.le _)
    nlinarith
  have t1 := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add e1 e2) aux_sym_7858)
  have t2 := (dist_triangle _ _ _).trans (add_le_add t1 aux_sym_755)
  refine t2.trans ?_
  linarith

end aux_sym_10207.AuxNs3964.AuxNs5390

end
