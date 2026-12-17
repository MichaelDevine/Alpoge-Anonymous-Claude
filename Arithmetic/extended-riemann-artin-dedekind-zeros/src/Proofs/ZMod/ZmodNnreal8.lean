module

public import Proofs.Measure.MeasurableMeasureZmod16
public import Proofs.Measure.MeasureZmodFinset

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem zmod_lem_4 {q D Ω P : ℕ} [NeZero q] [NeZero D] (hP : 1 ≤ P) (h_step_54887 : 1 ≤ Ω) {X'' : aux_sym_1797 → ZMod q}
    {Y₀ : aux_sym_1797 → ZMod D} (hU : AuxNs2909 (aux_sym_352 X'' Y₀)) :
    let X : aux_sym_1797 → ZMod q := fun ω => X'' ω - ((P * (Y₀ ω).val : ℕ) : ZMod q)
    let τ₀ : ℝ := 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω)
    ∃ (C : aux_sym_1797 → ℕ) (Y' : aux_sym_1797 → ZMod D), auxDef_10189 C (aux_sym_352 X'' Y₀) ∧ Indep C X'' ∧ auxDef_10189 Y' (aux_sym_352 X Y₀) ∧
      auxDef_10189 Y₀ (aux_sym_352 X Y') ∧ AuxNs2909 (aux_sym_352 X Y') ∧
      ∃ (f : ZMod q × ℕ → ZMod P × ℕ × ZMod D) (g : ZMod P × ℕ × ZMod D → ZMod q × ℕ),
        aux_sym_297 (fun ω => f (X'' ω, C ω) ≠ (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω)) ≤ τ₀ ∧
        aux_sym_297 (fun ω => g (((X ω).val : ZMod P), (X ω).val / Ω, Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  have hPp : 0 < P := hP
  have h_step_43206 : 0 < Ω := h_step_54887
  refine ⟨fun ω => AuxNs1826.aux_decl_164 P Ω (X'' ω) (Y₀ ω), fun ω => AuxNs1826.zmodDef_168 P Ω (X'' ω) (Y₀ ω),
    ?_, ?_, ?_, ?_, ?_, AuxNs1826.aux_decl_354 P Ω, AuxNs1826.aux_decl_257 P Ω, ?_, ?_⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show AuxNs1826.aux_decl_164 P Ω (X'' ω) (Y₀ ω) = AuxNs1826.aux_decl_164 P Ω (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have aux_sym_2947 : AuxNs2909 (aux_sym_352 X'' fun ω => AuxNs1826.zmodDef_110 P Ω (X'' ω) (Y₀ ω)) :=
      hU.comp (aux_lem_18682 (AuxNs1826.zmodDef_103 P Ω))
    obtain ⟨-, -, hind⟩ := aux_sym_3104.1 aux_sym_2947
    refine hind.symm.mono ?_ (aux_sym_1069.aux_lem_22342 X'')
    intro ω ω' h
    have h' : AuxNs1826.zmodDef_110 P Ω (X'' ω) (Y₀ ω) = AuxNs1826.zmodDef_110 P Ω (X'' ω') (Y₀ ω') := h
    show AuxNs1826.aux_decl_164 P Ω (X'' ω) (Y₀ ω) = AuxNs1826.aux_decl_164 P Ω (X'' ω') (Y₀ ω')
    unfold AuxNs1826.aux_decl_164
    rw [h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h_step_48525 : AuxNs1826.zmodDef_262 P (X'' ω) (Y₀ ω) = AuxNs1826.zmodDef_262 P (X'' ω') (Y₀ ω') := h1
    show AuxNs1826.zmodDef_168 P Ω (X'' ω) (Y₀ ω) = AuxNs1826.zmodDef_168 P Ω (X'' ω') (Y₀ ω')
    unfold AuxNs1826.zmodDef_168
    rw [h_step_48525, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h_step_48525 : AuxNs1826.zmodDef_262 P (X'' ω) (Y₀ ω) = AuxNs1826.zmodDef_262 P (X'' ω') (Y₀ ω') := h1
    have h2' : AuxNs1826.zmodDef_168 P Ω (X'' ω) (Y₀ ω) = AuxNs1826.zmodDef_168 P Ω (X'' ω') (Y₀ ω') := h2
    unfold AuxNs1826.zmodDef_168 at h2'
    rw [h_step_48525] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (aux_lem_18682 (AuxNs1826.auxDef_10220 P))).comp (aux_lem_18682 (AuxNs1826.aux_sym_8386 P Ω))
  · refine le_trans (AuxNs1826.aux_le_lem_8408 ?_) (AuxNs1826.le_of_zmod_lem_21 P Ω hP h_step_54887 hU)
    intro ω hω hg
    exact hω (AuxNs1826.zmod_eq_lem_104 P Ω hPp h_step_43206 hg).1
  · refine le_trans (AuxNs1826.aux_le_lem_8408 ?_) (AuxNs1826.le_of_zmod_lem_21 P Ω hP h_step_54887 hU)
    intro ω hω hg
    exact hω (AuxNs1826.zmod_eq_lem_104 P Ω hPp h_step_43206 hg).2

end aux_sym_9833
