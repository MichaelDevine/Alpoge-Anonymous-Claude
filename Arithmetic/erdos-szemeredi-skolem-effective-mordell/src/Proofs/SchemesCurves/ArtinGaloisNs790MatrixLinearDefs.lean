import Proofs.SchemesCurves.ArtinGaloisNs790SchemesCurvesNs602

namespace ArtinGaloisNs790

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def MatrixLinearDefsNs2 (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def SchemesCurvesNs602.ArtinGaloisNs1190 (A : SchemesCurvesNs602 F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) : Prop :=
  ∀ ψ ∈ ConvexMeasureConeNs2 (Set.range i), MatrixLinearDefsNs2 e 1 ψ → ∀ P : A.PolynomialRingsNs1702 i, P ^ N = 1 → ConvexMeasureNs1152 ψ P P

end

def IsPrimeCoprimeExistsPred16 : Prop :=
  ∀ (M : AlgClosureLoc10) [NumberField M] (A : SchemesCurvesNs602 M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : AlgebraicNumbers →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p → A.ArtinGaloisNs1190 (algebraMap M AlgebraicNumbers) e N

end ArtinGaloisNs790
