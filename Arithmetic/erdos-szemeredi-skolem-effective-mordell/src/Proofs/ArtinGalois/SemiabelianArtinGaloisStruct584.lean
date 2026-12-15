import Proofs.ArtinGalois.CoreArithmeticNs2408ArtinGaloisPred92
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section
namespace Arithmetic2.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj CartesianMonoidalCategory NumberField IsDedekindDomain
open Neron Arithmetic2.AbelianHeights.Dual Module

abbrev ArtinGaloisStruct584 (R : Type) [CommRing R] : Type 1 := Grp (Over (Spec (.of R)))

abbrev injDef {R S : Type} [CommRing R] [CommRing S] (e : R →+* S) (G : ArtinGaloisStruct584 R) : ArtinGaloisStruct584 S :=
  (Over.pullback (Spec.map (CommRingCat.ofHom e))).mapGrp.obj G

def splitTorus (R : Type) [CommRing R] (r : ℕ) : ArtinGaloisStruct584 R :=
  .mk ((Spec (.of (AddMonoidAlgebra R (Fin r → ℤ)))).asOver (Spec (.of R)))

variable {k : Type} [Field k]

def IsTorus (T : ArtinGaloisStruct584 k) : Prop :=
  ∃ r, Nonempty (injDef (algebraMap k (AlgebraicClosure k)) T ≅ splitTorus _ r)

def IsSemiabelian (G : ArtinGaloisStruct584 k) : Prop := ∃ (T : ArtinGaloisStruct584 k) (B : AbelianVariety k) (i : T ⟶ G)
  (π : G ⟶ .mk B.toOver), IsTorus T ∧ Surjective π.hom.hom.left ∧ IsPullback i.hom.hom (toUnit _) π.hom.hom η

def HasSemiabelianComponent (G : ArtinGaloisStruct584 k) : Prop :=
  ∃ (G₀ : ArtinGaloisStruct584 k) (j : G₀ ⟶ G), IsOpenImmersion j.hom.hom.left ∧ IsSemiabelian G₀

variable {R : Type} [CommRing R] [Algebra R k] {A : AbelianVariety k}

def MatrixLinearNs1238 (𝒩 : SchemesCurvesNs618 A R) (_ : GrpObj (Over.mk 𝒩.hom)) : Prop :=
  ∃ φ : Grp.mk A.toOver ⟶ injDef (algebraMap R k) (.mk (Over.mk 𝒩.hom)),
    φ.hom.hom.left ≫ pullback.fst _ _ = 𝒩.generic

def IsSurjExistsPred8 (𝒩 : SchemesCurvesNs618 A R) : Prop := ∃ law : GrpObj (Over.mk 𝒩.hom), MatrixLinearNs1238 𝒩 law ∧
  ∀ (κ : Type) [Field κ] (e : R →+* κ), Function.Surjective e →
    HasSemiabelianComponent (injDef e (.mk (Over.mk 𝒩.hom)))

def polynomial_rings_prop_of_finrank_lem [NumberField k] (m : AbelianHeightsNs168 k A.SchemesCurvesStruct8 A.dim) : Set ℝ := {H |
  Eventually2 k A.SchemesCurvesStruct8 fun L' K' _ _ _ _ _ => IsSchemesCurvesPropPred32 m (smoothMultipliers L' (𝓞 L') (m.primeSpectrumCoeffDef L' K')) H}

def artinGaloisDef_884 [NumberField k] (m : AbelianHeightsNs168 k A.SchemesCurvesStruct8 A.dim) : ℝ := sInf (polynomial_rings_prop_of_finrank_lem m)

def SchemesCurvesNs366 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AbelianVariety k)
  (𝒩 : SchemesCurvesNs618 A R), 𝒩.IsSchemeExistsPred2 → ∃! law, MatrixLinearNs1238 𝒩 law

def ArtinGaloisStruct4 : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K) (𝒩 : SchemesCurvesNs618 A (𝓞 K)),
  IsSurjExistsPred8 𝒩 → CoreArithmeticNs2408.IsArtinGaloisPropPred92 𝒩

def DegreeIsStable : Prop := ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L]
  (A : AbelianVariety K) (m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim) (b : K →+* L) (A' : AbelianVariety L)
  [Algebra A.SchemesCurvesStruct8 A'.SchemesCurvesStruct8], m.Regular2 →
  IsCompositum b (algebraMap K _) (algebraMap L _) (algebraMap A.SchemesCurvesStruct8 A'.SchemesCurvesStruct8) →
    ∀ 𝒢 𝒩 : SchemesCurvesNs618 A' (𝓞 L), IsSurjExistsPred8 𝒢 → 𝒩.IsSchemeExistsPred2 ∨ 𝒩 = 𝒢 →
      ∀ H, IsSchemesCurvesPropPred32 m (𝒩.convexMeasureDef_76 (m.primeSpectrumCoeffDef L A'.SchemesCurvesStruct8)) H ↔ artinGaloisDef_884 m ≤ H

def StableHeightWith (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  IsArtinGaloisPropPred154 C fun _ _ _ _ m H => IsGLB (polynomial_rings_prop_of_finrank_lem m) (artinGaloisDef_884 m) ∧ artinGaloisDef_884 m ≤ H

def SlopeSharp : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (g : ℕ) (a C : ℝ),
  0 < g → a < g / 2 → ∃ (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (m : AbelianHeightsNs168 K A.SchemesCurvesStruct8 A.dim), A.dim = g ∧ (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) ∧ m.Regular2 ∧
      a * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) + C < artinGaloisDef_884 m

def CMFieldProperties : Prop := ∀ (k : Type) [Field k], (∀ r, IsSemiabelian (splitTorus k r)) ∧
  ∀ B : AbelianVariety k, IsSemiabelian (.mk B.toOver)

def ArtinGaloisNs2320 : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : AbelianVariety K)
  (𝒩 : SchemesCurvesNs618 A (𝓞 K)), A.dim = g ∧ 𝒩.IsSchemeExistsPred2 ∧ IsSurjExistsPred8 𝒩

end Arithmetic2.AbelianHeights.Semiabelian
