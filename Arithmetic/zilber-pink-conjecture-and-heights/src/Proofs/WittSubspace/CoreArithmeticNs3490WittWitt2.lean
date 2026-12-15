import Proofs.PolynomialRings.WittSubspaceNs1048CoreArithmetic16Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]

variable (p) in
def wittWittDef_2 {S : Type} [CommRing S] (i : ℕ) (ξ : WittVector p S) : WittVector p S :=
  (⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ

variable (dep : ι → ℕ) (c : ℕ → ℕ) (K : Type) [CommRing K] in
def wittProdDef (y : ArtinGaloisNs1088 p ι K) : CoreArithmeticNs16 K dep :=
  ∏ β : ConvexMeasureNs106 dep, coeffSumProdDef c (dep β.1.1)
    (WittVector.map (C : K →+* CoreArithmeticNs16 K dep) (wittWittDef_2 p (dep β.1.1 - 1 - β.1.2) (y β.1.1))) (X β)

variable {dep : ι → ℕ} (c : ℕ → ℕ) {K A : Type} [CommRing K] [CommRing A] [Algebra K A] in
def wittProdWittDef (D : ℕ) (n : ConvexMeasureNs106 dep → ℕ → A) (β : ConvexMeasureNs106 dep) (ξ : WittVector p K) : A :=
  ∏ i ∈ Finset.range D, coeffSumProdDef c (β.1.2 + 1) (WittVector.map (algebraMap K A) (-wittWittDef_2 p i ξ)) (n β i)

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
