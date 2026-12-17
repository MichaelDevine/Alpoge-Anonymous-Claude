import Proofs.MvPolynomial.MvpolyIdealLocalRing10
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHom23
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_1902
open aux_sym_4504
theorem aux_lem_1308 (el : aux_sym_8539) (aux_sym_6886 : powerSeriesIdealRingHomDef) (w : auxDef_6781) : ringHomDef_34 := fun _ => ⟨1, one_pos, fun p e _ _ r m U V π h d n z hz => by
  obtain ⟨⟨-, _, m'⟩, pa, -, l, -, ac, -⟩ := w.2 p e
  have k : RingHom.ker (IsLocalRing.residue e.W) = aux_sym_6695 p e.W := IsLocalRing.ker_residue.trans
    (m'.trans (congrArg (fun a => Ideal.span {a}) (Subtype.ext (e.hϖ.trans (map_natCast e.W.subtype p).symm))))
  have hp := e.v.hp.1
  have c : π.comp (MvPolynomial.eval₂Hom U.j U.t) = MvPolynomial.eval₂Hom V.j V.t := by
    rw [MvPolynomial.comp_eval₂Hom, h.1, funext h.2]
  have aux_sym_10544 : AuxNs2954 p (π.comp (MvPolynomial.eval₂Hom U.j U.t)) := c ▸ V.aux_sym_4369
  obtain ⟨f, F, f1, f2, aux_sym_2616⟩ := ring_hom_eq_of_mvpoly_ideal_lem IsLocalRing.residue_surjective k pa.2 (aux_sym_6886 p 1 e.W _ hp pa l).2.2.1.2 U.aux_sym_4369 aux_sym_10544 (aux_sym_4565 el hp U.pad U.aux_sym_4369)
    (aux_sym_4565 el hp V.pad) d (fun t => bot_ne_top (Ideal.jacobson_eq_top_iff.1 (top_le_iff.1
      (t.ge.trans (@IsAdicComplete.le_jacobson_bot _ _ _ V.pad.2))))) (z := z)
    (fun c => (congrArg z (MvPolynomial.eval₂Hom_C ..)).trans (RingHom.congr_fun hz c)) r.aux_sym_3807.1.2 r.aux_sym_3807.2.2.1 r.ι r.aux_sym_3807.2.2.2
  exact ⟨f, F, RingHom.ext fun c => (congrArg f (MvPolynomial.eval₂Hom_C ..)).symm.trans (f1 c), f2, aux_sym_2616⟩⟩
end aux_sym_6671.aux_sym_6390.aux_sym_1902
