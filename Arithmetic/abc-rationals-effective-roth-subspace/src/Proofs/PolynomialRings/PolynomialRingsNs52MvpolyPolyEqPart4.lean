import Proofs.WittSubspace.AbelianHeightsNs338Lead

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open Arithmetic2 MvPolynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs1930.AbelianHeightsNs338

def IsMvpolyPolyEqZeroPred32 (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded2 g h → aeval y h = 0 → aeval w h = 0

abbrev ConvexMeasureStruct (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def artinGaloisDef_450 {ι S : Type} {s s' r' : ℕ} (z : WittSubspaceNs788 ι s s' r' S) : ConvexMeasureStruct ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def mvpolyPolyDef_210 (ι : Type) (s s' r' : ℕ) : WittSubspaceNs788 ι s s' r' (MvPolynomial (ConvexMeasureStruct ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def polynomialRingsDef_552 (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def polynomialRingsDef_1238 (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def polynomialRingsDef_74 (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def polynomialRingsDef_462 (N g W D l' : ℕ) : ℕ := 4 * (polynomialRingsDef_1238 N W D l' + polynomialRingsDef_74 N g + N * N + 4)

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
