import Proofs.MatrixLinear.MCardStruct150

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 Matrix MvPolynomial

structure MatrixLinearNs814 {T : CombinatoricsGraphNs618} (m : T.MatrixLinearNs1644) (R : ℕ) {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (x : Fin r → T.R) : Prop where
  sz : ∀ b i, |π b i| ≤ R
  eq : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  ind : AlgebraicIndependent AlgebraicNumbers x
  int : ∀ i, IsIntegral (Algebra.adjoin AlgebraicNumbers (Set.range x)) (m.z i)
variable (F : ℕ → ℕ)
def IsMvpolyPolyMatrixExistsPred20 : Prop := MatrixLinearStruct70 fun T m R => ∀ r (π : Matrix (Fin r) m.κ ℤ) x, r ≤ R → MatrixLinearNs814 m R π x → ∀ f ξ, GeneralPosition ξ → ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ f) →
  ∃ Q : Polynomial (MvPolynomial (Fin r) AlgebraicNumbers), Q.Monic ∧ Irreducible Q ∧ Q.natDegree ≤ F R ∧ (∀ i, PolynomialRingsNs8 (F R) (Q.coeff i)) ∧
    Q.eval₂ (aeval x : _ →ₐ[AlgebraicNumbers] T.R) f = 0
def IsMatrixAbsExistsPred4 : Prop := MatrixLinearStruct70 fun T m R => ∃ (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (x : _) (s : m.κ → ℤ), MatrixLinearNs814 m (F R) π x ∧ ∀ i, |s i| ≤ F R ∧
  let A := Algebra.adjoin AlgebraicNumbers (Set.range x)
  Polynomial.aeval (∑ i, s i • m.z i) (minpoly A (∑ i, s i • m.z i)).derivative * m.z i ∈ Algebra.adjoin A {∑ i, s i • m.z i}

end PureShimuraBounds.M
