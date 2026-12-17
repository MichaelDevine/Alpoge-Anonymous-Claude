module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_9984 : polyPrimeEvalDef_6 := by
  intro p _ a b x f
  have hz : ∀ i : Fin 2, (wittDef_21 p (aux_sym_7328 p) x i).coeff 0 = (x i : aux_sym_7328 p) := fun i =>
    map_intCast (WittVector.constantCoeff (p := p) (R := aux_sym_7328 p)) (x i)
  simp only [aux_decl_613, aux_sym_240, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, lo, ev, aeval_rename]
  rw [show (fun i => (x i : aux_sym_7328 p)) = fun i => (wittDef_21 p (aux_sym_7328 p) x (aux_sym_3836 i 0).1.1).coeff (aux_sym_3836 i 0).1.2 from
    funext fun i => (hz i).symm]
  rfl

end aux_sym_5167.AuxNs191.aux_sym_9507
