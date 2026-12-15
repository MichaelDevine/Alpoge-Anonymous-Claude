import Proofs.WittSubspace.CurvesWittMvpoly18

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

def wittSubspaceDef_290 : Fin 3 → Fin 5 := ![0, 1, 2]

def wittSubspaceDef_144 (l : Fin 5) (j : Fin 2) : ConvexMeasureNs106 wittPrimeDef_14 := ⟨(l, (j : ℕ)), j.isLt⟩

def wittMvpolyPolyDef_16 (K : Type) [CommRing K] : wittMvpolyDef_18 K →ₐ[K] CoreArithmeticNs16 K wittPrimeDef_14 :=
  MvPolynomial.rename fun v => wittSubspaceDef_144 (wittSubspaceDef_290 v.1) v.2

def wittMvpolyPolyDef_38 {p : ℕ} {K : Type} (ζ : Fin 5 → WittVector p K) : Fin 3 × Fin 2 → K :=
  fun v => (ζ (wittSubspaceDef_290 v.1)).coeff v.2

def wittWittMvpolyDef_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    Fin 2 → WittVector p (CoreArithmeticNs16 K wittPrimeDef_14) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (threeSiteGhzOrWittVar p wittPrimeDef_14 K)
    (mvpolyPolyMvpolyDef_274 G m0 q)

def wittMvpolyDef_42 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K]
    (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (i : ℕ) : wittMvpolyDef_18 K :=
  (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittMvpolyPolyDef_50 p K)
    (mvpolyPolyMvpolyDef_146 G)).coeff i

end ExplicitBounds.Curves
