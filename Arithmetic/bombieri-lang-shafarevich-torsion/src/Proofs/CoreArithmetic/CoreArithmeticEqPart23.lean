import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

theorem MatrixLinearNs2372.PolynomialRingsNs642.core_arithmetic_eq_lem_10838 : MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.ArtinGaloisStruct8 := by
  intro hA2 g M 𝒯 hL
  obtain ⟨-, -, -, coeff_ne_zero_of_val_lem, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  exact ⟨coeff_ne_zero_of_val_lem, hB.polynomial_rings_prop_of_mvpoly_poly_lem_412, fun x _ hT hP => hB.image x hT hP⟩
