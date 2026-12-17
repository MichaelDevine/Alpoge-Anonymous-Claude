module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldLe58
public import Proofs.Measure.MeasureGaloisNumberFieldLe64
public import Proofs.Measure.MeasureGaloisNumberFieldLe232

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs8

theorem matrix_det_eq_zero_lem_13 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (aux_sym_4611 h_step_55642 : ι → ℕ) [∀ i, NeZero (aux_sym_4611 i)]
      [∀ i, NeZero (h_step_55642 i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i))
      (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ aux_sym_4611 i) → (∀ i, E.P ^ r ∣ h_step_55642 i) → (∀ i, h_step_55642 i * E.Υ ≤ aux_sym_4611 i) → (∀ i, aux_sym_4611 i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      AuxNs2909 (aux_sym_352 (fun ω i => AuxNs4475.aux_sym_1173 E G r D H i ω) (fun ω i => AuxNs4475.aux_sym_840 (X i) (D i) ω)) ∧
      (∀ i, aux_sym_297 (fun o => E.w.algHomDef_175 1 (AuxNs4475.matrixZmodSumDef_2 E G (AuxNs4475.aux_sym_1173 E G r D H)
          (fun l => AuxNs4475.aux_sym_840 (X l) (D l)) i) o ≠
          1 * E.w.algHomDef_175 1 (AuxNs4475.aux_sym_1173 E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (AuxNs4475.aux_sym_840 (X l) (D l) o)) ≤ E.sc.τ / 8) ∧
      Real.log (Fintype.card (∀ i, aux_sym_8728 E.w.D (aux_sym_4611 i))) ≤ E.sc.T ^ 2 := by
  intro κ
  obtain ⟨c₁, h₁⟩ := MeasureGaloisNs135.matrix_det_eq_zero_lem_6 (L := L) κ
  obtain ⟨c₂, h₂⟩ := MeasureGaloisNs81.log_card_le_lem_93 (L := L) κ
  refine ⟨max c₁ c₂, fun E hE => ?_⟩
  intro ι _ _ r G aux_sym_4611 h_step_55642 _ _ X D H hι hr hG aux_sym_6395 hX hD h_step_45902 hqX hU
  exact ⟨MeasureGaloisNs96.matrix_det_le_lem_24 E r G aux_sym_4611 h_step_55642 X D H hr aux_sym_6395 hD hU,
    h₁ E (hE.mono (le_max_left _ _)) r G aux_sym_4611 h_step_55642 X D H hι hr hG aux_sym_6395 hX hD h_step_45902 hqX hU,
    h₂ E (hE.mono (le_max_right _ _)) aux_sym_4611 hι hqX⟩

end MeasureGaloisNs8

end aux_sym_10207.AuxNs3964

end
