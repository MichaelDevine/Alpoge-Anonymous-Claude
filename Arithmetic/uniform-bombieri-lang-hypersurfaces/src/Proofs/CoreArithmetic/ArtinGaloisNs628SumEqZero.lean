import Proofs.PolynomialRings.UniformPoints2MvpolyPolySupp
import Proofs.ArtinGalois.ArtinGaloisNs628ModuleUnit
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs628
theorem sum_eq_zero_lem_174 : UniformPoints2.IsAbsSumExistsPred20 := by
  intro k _ _ _ K ι ν _ _ _ _ ξ a y X hy hi x hx
  by_cases h : ∀ i, ∑ j, a i j * x j = 0
  · exact ⟨x, hx, h, .inl rfl⟩
  obtain ⟨i, p0⟩ := not_forall.1 h
  obtain ⟨E, _, _, matrix_linear_eq_lem_2250, α, v, w, s, q, core_arithmetic_eq_lem_15176, hw, hs⟩ := polynomial_rings_mem_of_has_deriv_deriv_lem hy hi (fun P z => hx z) p0
  exact ⟨s, fun P z => val hw P (q P z), hs, .inr ⟨E, _, _, matrix_linear_eq_lem_2250, α, v, w, core_arithmetic_eq_lem_15176, hw, fun _ _ u P z => val u P (q P z)⟩⟩
end UniformPoints2.ArtinGaloisNs628
