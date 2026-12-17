module
public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberField195

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs4475

theorem card_le_lem_146 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (a c : ι → aux_sym_4209 L) (s : aux_sym_4209 L) (aux_sym_4611 h_step_22569 h_step_55642 : ι → ℕ)
      [∀ i, NeZero (aux_sym_4611 i)] [∀ i, NeZero (h_step_22569 i)] [∀ i, NeZero (h_step_55642 i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i))
      (W : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_22569 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AuxNs2627 m (a i) (aux_sym_4611 i)) →
      (∀ i, E.AuxNs2627 m (c i) (h_step_22569 i)) → (∀ i, E.AuxNs2627 m s (h_step_55642 i)) → E.AuxNs2658 m r (E.Z ^ k')⁻¹ s →
      (∀ i, E.AuxNs2658 m r (E.Z ^ k')⁻¹ (c i)) → (∀ i, E.AuxNs421 m r (h_step_55642 i)) → (∀ i, E.AuxNs421 m r (h_step_22569 i)) →
      E.auxDef_4480 X → E.auxDef_4480 W → E.auxDef_4480 D → AuxNs2909 (fun ω => ((fun i => X i ω), (fun i => D i ω))) →
      aux_sym_4249.aux_sym_1256.Indep (fun ω => ((fun i => X i ω), (fun i => W i ω))) (fun ω i => D i ω) →
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X)) (E.S.aux_sym_27 (E.finsetDef_88 c h_step_22569 W)) ≤
        aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 a aux_sym_4611 X ⊞₂ E.finsetDef_88 (fun _ => s) h_step_55642 D)) (E.S.aux_sym_27 (E.finsetDef_88 c h_step_22569 W)) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₀, h⟩ := AuxNs3013.card_le_lem_19 (L := L) κ k
  refine ⟨k', c₀, ?_⟩
  intro E hE ι _ _ m r a c s aux_sym_4611 h_step_22569 h_step_55642 _ _ _ X W D hcard hr hFa hFc hFs hRs _ h_step_49945 _ hX hW hD hXD _
  exact h E hE m r a c s aux_sym_4611 h_step_22569 h_step_55642 X W D hcard hr hFa hFc hFs hRs h_step_49945 hX hW hD hXD

end AuxNs4475

end aux_sym_10207.AuxNs3964

end
