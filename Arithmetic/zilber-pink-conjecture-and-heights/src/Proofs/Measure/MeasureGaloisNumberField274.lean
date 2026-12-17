module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Ideal.IdealRingHomZmodEq

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs164
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_24752 (w : AuxNs1686 L) (p : aux_sym_360 L) {q q' : ℕ} [NeZero q] [NeZero q'] {X : aux_sym_1797 → aux_sym_8728 w.D q}
    {Y : aux_sym_1797 → aux_sym_8728 w.D q'} (hXY : AuxNs2909 (aux_sym_352 X Y)) (hP : aux_sym_1974 p ∣ q') :
    Indep (fun o => auxDef_7175 p X o - auxDef_7175 p Y o) X := by
  obtain ⟨R, _, e, he⟩ := aux_sym_9833.Field.IdealRingHomNs.ideal_ring_hom_eq_lem_4 (w.aux_decl_33 1) p.1.ι hP
  obtain ⟨_, hY, h_step_23585⟩ := aux_sym_3104.1 hXY
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  have h_step_38122 : AuxNs2909 fun o => e (Y o) := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_17925 hY e
  obtain ⟨hC, -, -⟩ := aux_sym_3104.1 (show AuxNs2909 (aux_sym_352 (fun o => (e (Y o)).1) fun o => (e (Y o)).2) from h_step_38122)
  have hCX : Indep (fun o => (e (Y o)).1) X :=
    h_step_23585.symm.mono (fun ω ω' h => by simp only [h]) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 X)
  have hS := (Indep.aux_sym_4519 hC hCX fun x =>
    Equiv.subLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (aux_sym_1850 (w.aux_decl_33 1) x))).2
  refine hS.mono (fun ω ω' h => ?_) (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_lem_22342 X)
  simp only [Equiv.subLeft_apply, he] at h
  have key : ∀ o, auxDef_7175 p X o - auxDef_7175 p Y o = RingHom.kerLift p.1.ι
      (Ideal.Quotient.mk (RingHom.ker p.1.ι) (aux_sym_1850 (w.aux_decl_33 1) (X o)) -
        Ideal.Quotient.mk (RingHom.ker p.1.ι) (aux_sym_1850 (w.aux_decl_33 1) (Y o))) := by
    intro o
    simp only [map_sub, RingHom.kerLift_mk, auxDef_7175, AuxNs1686.algHomDef_175]
  rw [key ω, key ω', h]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs164
