import Proofs.MvPolynomial.MvpolyMatrixTrace4
import Proofs.MvPolynomial.MvpolyMatrixDet250

set_option autoImplicit false
namespace aux_sym_6671.aux_sym_2962.MvpolyComplexNs13

theorem aux_sym_151 (h : aux_sym_10665.AuxNs317.mvpolyLinIndepComplexDef_2) : aux_sym_2288 := fun D M k M0 aux_sym_7414 aux_sym_5270 => by
  obtain ⟨r, θ, 𝒯, ⟨a, b, _, ⟨j, rfl⟩, c, d⟩, e⟩ := h D M k M0 aux_sym_7414 aux_sym_5270
  exact ⟨j, r, θ, ⟨𝒯, e, a⟩, c, fun i => mul_one (k * j) ▸ (d 1 _).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ =>
    (MvPolynomial.eval_X i).symm⟩, b, fun j f => (d j f).1⟩

end aux_sym_6671.aux_sym_2962.MvpolyComplexNs13
