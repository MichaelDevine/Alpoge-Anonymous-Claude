module
public import Proofs.Measure.MeasureZmodDistLe83
public import Proofs.Measure.MeasureZmodNnreal37
public import Proofs.Measure.MeasureDistLog11
public import Proofs.Measure.MeasureZmodNnreal34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_4249.aux_sym_1256.aux_sym_1069

theorem AuxNs1686.of_zmod_nnreal_lem_24 {w : AuxNs1686} {ω : AuxNs26} {S G : ℝ} (hreg : AuxNs6363 ω S G) {q₁ : ℕ} [NeZero q₁]
    (h_step_34073 : AuxNs2627 ω S 1 (fun _ : Unit => q₁)) {Z : aux_sym_1797 → ZMod q₁} (aux_sym_5944 : AuxNs2909 Z) {V₂ : aux_sym_1797 → ℤ} (hV₂ : Loc V₂)
    {f g : Nat.Primes → ℝ → ℝ≥0} (h_step_23434 : AuxNs2219 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)))
    (hst : AuxNs2219 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P))))
    (hind : ∀ P ∈ ω.S, ∃ (E E' : Unit → aux_sym_1797 → ZMod ((P : ℕ) ^ 1)),
      AuxNs1163 (aux_sym_358 S) (Sum.elim E E') (Sum.elim (fun _ => aux_sym_1850 Z) (fun _ => V₂)) ∧
        Indep (fun o α => E' α o) (aux_sym_352 (fun o (_ : Unit) => aux_sym_1850 Z o) (fun o α => E α o)))
    {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1)
    (h : w.AuxNs3528 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P)))
      (Sum.elim (fun _ => aux_sym_1850 Z) (fun _ => V₂)) B e) :
    w.AuxNs346 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)) (fun _ => q₁) (B + S ^ 30) (e + 1 / S) := by
  have hS : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h_step_7259 : AuxNs2909 fun o (_ : Unit) => Z o := aux_lem_17925 aux_sym_5944 (Equiv.funUnique Unit (ZMod q₁)).symm
  have aux_sym_7163 : AuxNs5212 ω S 1 (fun P (_ : Unit) => aux_sym_8013 (f P)) (fun _ => aux_sym_1850 Z) :=
    aux_lem_33213 hS h_step_23434 h_step_34073 (X := fun _ => Z) h_step_7259
  have h_step_43280 : Loc (aux_sym_1850 Z) := aux_sym_5944.1.aux_decl_1006 fun ω ω' e => by simp [aux_sym_1850, e]
  have aux_sym_3332 : AuxNs5212 ω S 1 (fun P => Sum.elim (fun (_ : Unit) => aux_sym_8013 (f P)) (fun (_ : Unit) => aux_sym_8013 (g P)))
      (Sum.elim (fun _ => aux_sym_1850 Z) (fun _ => V₂)) := by
    refine ⟨fun α => ?_, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, ?_⟩⟩
    · cases α with
      | inl _ => exact h_step_43280
      | inr _ => exact hV₂
    · obtain ⟨E, E', hE, -⟩ := hind P hP
      exact ⟨Sum.elim E E', hE⟩
  have hG : (0 : ℝ) ≤ G := by nlinarith [hreg.2.1, hreg.1, pow_pos (by linarith [hreg.1] : (0 : ℝ) < S) 50]
  have h1 := h.drop hreg aux_sym_3332 aux_sym_7163 hind (by linarith) (by linarith)
  exact AuxNs1686.of_nnreal_lem_119 h_step_23434 (X := fun _ => Z) h_step_7259 h1

end aux_sym_9833
