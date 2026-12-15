import Proofs.ArtinGalois.SmoothHypersurfacesCoreArithmeticLe
import Proofs.MatrixLinear.MatrixLinearNs1518Extend2

set_option autoImplicit false
namespace SmoothHypersurfaces

theorem core_arithmetic_eq_lem_15372 : ArtinGaloisStruct408 := fun _ _ G _ _ _ _ _ _ _ _ _ h =>
  have := Fintype.ofFinite G
  ⟨fun t ht => MatrixLinearNs1518.core_arithmetic_eq_lem_236 h.val_fld_5854 h.fixed t fun φ g e => h.free φ g (e ▸ ht), fun φ ψ _ e => MatrixLinearNs1518.trans h.fixed φ ψ e⟩

end SmoothHypersurfaces
