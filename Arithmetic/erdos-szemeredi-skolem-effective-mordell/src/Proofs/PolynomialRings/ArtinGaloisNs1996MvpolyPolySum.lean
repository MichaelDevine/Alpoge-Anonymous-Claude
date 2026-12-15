module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs1996
open MvPolynomial

variable {ι B : Type} [Fintype ι]

def mvpolyPolySumDef_10 [DecidableEq B] (β : ι → B) (b : B) (m : ι →₀ ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => β i = b), m i

def mvpolyPolyMvpolyDef_380 [Fintype B] [DecidableEq B] {R : Type} [CommSemiring R] (β : ι → B) (o : B → ι) (D : B → ℕ)
    (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ m ∈ P.support, MvPolynomial.monomial (m + ∑ b, (D b - mvpolyPolySumDef_10 β b m) • Finsupp.single (o b) 1) (P.coeff m)

def PolynomialRingsNs1120 : Prop :=
  ∀ (ι B R K : Type) [Fintype ι] [Fintype B] [DecidableEq B] [CommRing R] [Field K] [Algebra R K]
    (β : ι → B) (o : B → ι) (D : B → ℕ) (P : MvPolynomial ι R), (∀ b, β (o b) = b) →
    (∀ m ∈ P.support, ∀ b, mvpolyPolySumDef_10 β b m ≤ D b) →
    (∀ y : ι → K, (∀ b, y (o b) ≠ 0) → aeval y (mvpolyPolyMvpolyDef_380 β o D P) =
      (∏ b, y (o b) ^ D b) * aeval (fun i => y i / y (o (β i))) P) ∧
    (∀ (κ : B → K) (y : ι → K), aeval (fun i => κ (β i) * y i) (mvpolyPolyMvpolyDef_380 β o D P) =
      (∏ b, κ b ^ D b) * aeval y (mvpolyPolyMvpolyDef_380 β o D P)) ∧
    (mvpolyPolyMvpolyDef_380 β o D P).IsHomogeneous (∑ b, D b)

end Arithmetic2.AbelianHeights.Dual.ArtinGaloisNs1996
