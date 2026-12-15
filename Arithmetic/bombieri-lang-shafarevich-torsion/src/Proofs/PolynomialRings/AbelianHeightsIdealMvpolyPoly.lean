module
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceStruct322

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

structure PolynomialRingsNs1592.IdealMvpolyPolyStruct4 {g M : ℕ} (T : PolynomialRingsNs1592 g M) : Prop where
  poly_eq_fld : T.Φ = Polynomial.cyclotomic (8 * M ^ 2) ℤ
  matrix_linear_mem_lem_1000 : ∀ σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M, IsCombinatoricsGraphEqPred32 σ → IsProdIffPred4 M σ ≠ 0 →
    ∃ k, T.ρ (T.ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (IsProdIffPred4 M σ).1
  mvpoly_poly_mem_fld_2 : ∀ f : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, T.ch T.k₂ * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁} →
    ∃ n : ℕ, 0 < n ∧ C (n : ℤ) * f ∈ T.cone.I ⊔ Ideal.span {T.ch T.k₁}

end Arithmetic2.AbelianHeights
