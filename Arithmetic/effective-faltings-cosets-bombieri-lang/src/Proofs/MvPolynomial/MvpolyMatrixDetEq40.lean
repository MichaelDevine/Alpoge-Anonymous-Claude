module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation28

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
open MvPolynomial

namespace MvpolyMatrixNs10

theorem det_aeval_eq_lem_2 {τ ν L : Type} [Fintype ν] [DecidableEq ν] [CommRing L] (w : τ → L)
    (p : ν → ν → MvPolynomial τ ℤ) :
    aeval w (Matrix.of p).det = (Matrix.of fun i j => aeval w (p i j)).det := by
  rw [AlgHom.map_det]
  rfl

end MvpolyMatrixNs10

theorem aux_lem_20849 : mvpolyMatrixDetDef_23 := by
  intro σ ν K F _ _ _ _ _ ρ x' x hx aux_sym_6395 h0
  apply aux_sym_6395
  rw [← MvpolyMatrixNs10.det_aeval_eq_lem_2] at h0 ⊢
  exact hx _ h0

end aux_sym_5167.AuxNs105.AuxNs2938.Field.AuxNs57
