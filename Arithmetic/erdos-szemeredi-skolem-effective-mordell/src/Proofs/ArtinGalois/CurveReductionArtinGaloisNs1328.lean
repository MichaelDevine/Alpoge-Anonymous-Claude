module
public import Proofs.ArtinGalois.CurveReductionCoeffSum14

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

structure ArtinGaloisNs1328 (κ : Type) (R : Type) [CommRing R] where
  G : R[X][Y]
  π : R[X]
  b : R
  ρ : R
  val_fld_4166 : R
  D : R[X]
  num : κ → R[X][Y]
  wt : κ → ℕ

structure CoreArithmeticNs704 (κ : Type) (N : ℕ) (R : Type) [CommRing R] where
  χ : κ → R[X][Y]
  τ : (κ → Fin N) → R[X]

variable {κ : Type} {N : ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace ArtinGaloisNs1328

variable (L : ArtinGaloisNs1328 κ R)

def schemesCurvesDef_528 (f : R →+* S) : ArtinGaloisNs1328 κ S where
  G := L.G.map (mapRingHom f)
  π := L.π.map f
  b := f L.b
  ρ := f L.ρ
  val_fld_4166 := f L.val_fld_4166
  D := L.D.map f
  num c := (L.num c).map (mapRingHom f)
  wt := L.wt

def mvpolyPolyDef_630 : R[X] := C L.val_fld_4166 * (L.π - C L.b)

def artinGaloisDef_50 {K : Type} [Field K] [Algebra R K] (x : K) : K := aeval x L.mvpolyPolyDef_630

def value_2 {K : Type} [Field K] [Algebra R K] (x y : K) (c : κ) : K :=
  aevalAeval x y (L.num c) / aeval (L.artinGaloisDef_50 x) L.D ^ L.wt c

structure ArtinGaloisNs664 (n m : ℕ) : Prop where
  val_fld_782 : CoreArithmeticNs3424 n L.G
  val_fld_1472 : CoreArithmeticNs3424 m L.π
  unit : L.ρ * L.val_fld_4166 = 1

end ArtinGaloisNs1328

namespace CoreArithmeticNs704

variable (t : CoreArithmeticNs704 κ N R)

def schemesCurvesDef_528 (f : R →+* S) : CoreArithmeticNs704 κ N S where
  χ c := (t.χ c).map (mapRingHom f)
  τ γ := (t.τ γ).map f

def coeffDef_2 : Set R := (⋃ c, coeffDef_48 (t.χ c)) ∪ ⋃ γ, mvpolyPolyDef_422 (t.τ γ)

structure CoreArithmeticNs294 [Fintype κ] (L : ArtinGaloisNs1328 κ R) (n m : ℕ) : Prop where
  monic : ∀ c, CoreArithmeticNs3424 (n * m) (t.χ c)
  eqn : ∀ c, L.G ∣ ∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.mvpolyPolyDef_630) * L.num c ^ j *
    C (L.D.comp L.mvpolyPolyDef_630) ^ (L.wt c * (n * m - j))
  trace : ∀ γ, t.τ γ * L.D ^ (∑ c, L.wt c * γ c) =
    (IsArtinGaloisLtPred10 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)

structure MatrixLinearNs622 [Fintype κ] {k K : Type} [Field k] [Field K] [Algebra k K] (t : CoreArithmeticNs704 κ N k) (T : K)
    (u : κ → K) : Prop where
  eqn : ∀ c, aevalAeval T (u c) (t.χ c) = 0
  trace : ∀ γ : κ → Fin N, Algebra.trace k⟮T⟯ K (∏ c, u c ^ (γ c : ℕ)) = aeval (AdjoinSimple.gen k T) (t.τ γ)

end CoreArithmeticNs704

end Arithmetic2.CurveReduction
