import Proofs.Convex.ConvexGaloisIntermediateField
import Proofs.Polynomial.PolySubmoduleLinearMapEq3

set_option autoImplicit false
namespace aux_sym_4033

theorem aux_lem_19848 : algHomComplexDef_16 := fun _ _ G _ _ _ _ _ _ _ _ _ h =>
  have := Fintype.ofFinite G
  ⟨fun t ht => aux_sym_5882.aux_decl_367 h.fld_2589 h.fixed t fun φ g e => h.free φ g (e ▸ ht), fun φ ψ _ e => aux_sym_5882.trans h.fixed φ ψ e⟩

end aux_sym_4033
