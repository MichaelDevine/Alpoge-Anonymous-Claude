import Proofs.PolynomialRings.FHom
import Proofs.MatrixLinear.MatrixLinearNs2746CoreArithmeticEq

set_option autoImplicit false

theorem ProjectiveVarieties.F.polynomial_rings_eq_lem_1344 : ProjectiveVarieties.F.PolynomialRingsStruct168 → ProjectiveVarieties.F.IsIdealPrimeEqPred2 := by
  intro o N k k₀ k₁ _ _ _ _ φ₀ φ₁ I h
  obtain ⟨L, _, h_eq_hyp_6376, ψ₁, e⟩ := MatrixLinearNs2746.MvpolyPolyStruct6 φ₀ φ₁
  have p := MatrixLinearNs2746.up h_eq_hyp_6376 h
  rw [MatrixLinearNs2746.complexAnalyticDef_6, e, ← MatrixLinearNs2746.complexAnalyticDef_6] at p
  let _ := ψ₁.toAlgebra
  rw [← (o.field N k₁ L (I.map (MvPolynomial.map φ₁))).1]
  exact @Ideal.comap_isPrime _ _ _ _ _ _ _ _ _ p
