module
public import Proofs.MvPolynomial.MvpolyPolyDet

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_33050 : mvpolyPrimeCoeffDef_11 := by
  intro p _ Φ
  have hu : ∀ i : Fin 2, WittVector.constantCoeff (aux_sym_3790 p aux_decl_560 (aux_sym_7328 p) i) = X (aux_sym_3836 i 0) := fun i => by
    show (aux_sym_3790 p aux_decl_560 (aux_sym_7328 p) i).coeff 0 = _
    simp [aux_sym_3790, WittVector.coeff_mk, aux_sym_3836]
  show WittVector.constantCoeff (aeval (aux_sym_3790 p aux_decl_560 (aux_sym_7328 p)) Φ) = lo p (mvpolyDef_159 p Φ)
  induction Φ using MvPolynomial.induction_on with
  | C n => simp [lo, mvpolyDef_159]
  | add f g hf hg => simp only [map_add, mvpolyDef_159] at hf hg ⊢; rw [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, mvpolyDef_159, aeval_X, hu] at hf ⊢
    rw [hf]
    simp [lo]

end aux_sym_5167.AuxNs191.aux_sym_9507
