module
public import Proofs.Measure.MeasureGaloisNumberFieldIff3

@[expose] public section

noncomputable section
open MeasureTheory
namespace aux_sym_10207.AuxNs3964.AuxNs1842
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem aux_exists_lem_9 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] [Nonempty Θ] (Z : aux_sym_1797 → Γ) (aux_sym_5944 : AuxNs2909 Z) :
    ∃ W : aux_sym_1797 → Θ, AuxNs2909 (fun ω => (Z ω, W ω)) := by
  obtain ⟨W, hW, hI⟩ := aux_sym_10207.AuxNs205.aux_exists_lem_103 (σ := Unit) (Γ := fun _ => Γ) (fun _ => Z)
    (fun _ => aux_sym_5944.1) Θ
  refine ⟨W, aux_sym_3104.mpr ⟨aux_sym_5944, hW, aux_sym_5944.1, hW.1, fun c z => ?_⟩⟩
  have h := hI.2.2 (fun _ => c) z
  simp only [funext_iff, forall_const] at h
  exact h

end aux_sym_10207.AuxNs3964.AuxNs1842

end
