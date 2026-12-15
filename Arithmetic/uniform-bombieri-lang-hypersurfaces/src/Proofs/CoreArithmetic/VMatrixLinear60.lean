import Proofs.PolynomialRings.VArtinGaloisNs2734
import Proofs.MatrixLinear.VArtinGaloisNs2080
set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs1366.V
theorem matrixLinearDef_60 (polynomial_rings_eq_lem_4454 : UniformPoints2.IsMvpolyPolyTotDegExistsPred38) : UniformPoints2.V.IsMvpolyPolyTotDegExistsPred14 := ⟨_, fun _ => IsMvpolyPolyCardExistsPred10 rfl, fun _ _ _ _ _ _ _ _ _ _ _ ⟨n, hz, hs, _, top, _, schemesCurvesDef_408, h⟩ hu ⟨_, polynomial_rings_eq_lem_1186, h'⟩ =>
  let ⟨p, θ, χ, p0, d, t, ⟨g, matrixLinearDef_936, a, b⟩, e⟩ := mvpoly_poly_exists_of_finrank_lem_2 polynomial_rings_eq_lem_4454 n hz hs top schemesCurvesDef_408 (val_iff_lem_124.1 h).1 ((val_iff_lem_124.1 h).2 0) hu polynomial_rings_eq_lem_1186 (val_iff_lem_124.1 h').1 (val_iff_lem_124.1 h').2 rfl
  ⟨p, θ, χ, p0, d.trans (Nat.le_add_right _ _), t, ⟨g, matrixLinearDef_936, val_iff_lem_124.2 ⟨a.mono (Nat.le_add_left _ _), fun i => (b i).mono (Nat.le_add_left _ _)⟩⟩, e⟩⟩
end UniformPoints2.ArtinGaloisNs1366.V
