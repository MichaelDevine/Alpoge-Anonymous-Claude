import Proofs.ArtinGalois.SmoothHypersurfacesDefsPolynomialRingsNs10
import Proofs.MatrixLinear.MatrixLinearNs1464PolynomialRingsNe
set_option autoImplicit false

namespace SmoothHypersurfaces
theorem sum_mem_lem_1122 : CombinatoricsGraphNs10 → AbelianHeightsStruct226 := by
  intro red n r
  choose c hc using red
  refine ⟨(∑ m ∈ Finset.range (n * r + 1), ⌈c m⌉₊) * (r * n), fun K L _ _ _ _ _ g l => ?_⟩
  have := (MatrixLinearNs1464.polynomial_rings_ne_zero_of_matrix_abs_lem K g).1
  obtain ⟨b, hb⟩ := hc _ (MatrixLinearNs1464.M K g) _ ((MatrixLinearNs1464.Q K g).comp (MatrixLinearNs1464.M K g).subtype.toAddMonoidHom) rfl (MatrixLinearNs1464.polynomial_rings_ne_zero_of_matrix_abs_lem K g).2.2
  exact MatrixLinearNs1464.fin K g c l b hb
end SmoothHypersurfaces
