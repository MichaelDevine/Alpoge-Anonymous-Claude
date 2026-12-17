module
public import Proofs.Measure.MeasureGaloisNumberFieldLe399
public import Proofs.Measure.MeasureGaloisNumberField327
public import Proofs.Measure.MeasureGaloisNumberFieldLe390

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxNs1686.of_zmod_nnreal_lem_24 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G)
    {β : L ≃ₐ[ℚ] L} {q₁ : ℕ} [NeZero q₁] (h_step_34073 : w.AuxNs2627 ω S 1 (fun _ : Unit => q₁)) {Z : aux_sym_1797 → aux_sym_8728 w.D q₁}
    (aux_sym_5944 : AuxNs2909 Z) {V₂ : aux_sym_1797 → 𝓞 L} (hV₂ : Loc V₂) {f g : Nat.Primes → ℝ → ℝ≥0}
    (h_step_23434 : AuxNs2219 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)))
    (hst : AuxNs2219 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ 1)),
      w.AuxNs1163 P 1 (aux_sym_358 S) (Sum.elim E E') (Sum.elim (fun _ => w.algHomDef_175 β Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (aux_sym_352 (fun o (_ : Unit) => w.algHomDef_175 β Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.AuxNs3528 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P)))
      (Sum.elim (fun _ => w.algHomDef_175 β Z) (fun _ => V₂)) B e) :
    w.AuxNs346 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)) β (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have h_step_7259 : AuxNs2909 fun o (_ : Unit) => Z o := aux_lem_17925 aux_sym_5944 (Equiv.funUnique Unit (aux_sym_8728 w.D q₁)).symm
  have aux_sym_7163 : w.AuxNs5212 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)) (fun _ => w.algHomDef_175 β Z) :=
    aux_sym_9833.Field.AuxNs305.aux_lem_33213 w hS hreg.2.1 h_step_23434 h_step_34073 (X := fun _ => Z) h_step_7259
  have h_step_43280 : Loc (w.algHomDef_175 β Z) := aux_sym_5944.1.aux_decl_1006 fun ω ω' e => by simp [AuxNs1686.algHomDef_175, e]
  have aux_sym_3332 : w.AuxNs5212 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P)))
      (Sum.elim (fun _ => w.algHomDef_175 β Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact h_step_43280
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by
    nlinarith [hreg.1.2.1, hreg.1.1, pow_pos (by linarith [hreg.1.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg aux_sym_3332 aux_sym_7163 hind (by linarith) (by linarith)
  exact AuxNs1686.of_nnreal_lem_119 h_step_23434 hreg.2.1 (X := fun _ => Z) h_step_7259 h1

end aux_sym_9833.Field.AuxNs305
