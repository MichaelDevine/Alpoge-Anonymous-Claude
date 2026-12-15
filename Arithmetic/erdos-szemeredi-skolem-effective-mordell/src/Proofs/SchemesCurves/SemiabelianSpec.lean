import Proofs.ArtinGalois.SemiabelianArtinGaloisNs8
import Proofs.ArtinGalois.SemiabelianArtinGaloisStruct584

noncomputable section
namespace Arithmetic2.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

abbrev spec (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

def specMap {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (ψ : R →ₐ[k] S) :
    spec k S ⟶ spec k R := Over.homMk (Spec.map (CommRingCat.ofHom (ψ : R →+* S))) (by
  simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

def convexMeasureDef_12 (k R : Type) [Field k] [Fintype k] [CommRing R] [Algebra k R] (m : ℕ) : spec k R ⟶ spec k R :=
  specMap (FiniteField.frobeniusAlgHom k R ^ m)

def MatrixLinearNs902 {k : Type} [CommRing k] (G : ArtinGaloisStruct584 k) (n : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], {P : spec k Ω ⟶ G.X | P ^ n = 1}.Finite

def IsSchemeEqPred {S : Scheme.{0}} (X : Over S) : Prop := LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

def IsSchemesCurvesMemPred10 {k R : Type} [Field k] [CommRing R] [Algebra k R] (f : R →ₐ[k] ArtinGaloisNs8 k) : Prop :=
  Algebra.FiniteType k R ∧ polynomialRingsDef_42 k ∈ f.range ∧ ∀ y, f y ∈ valPrimeDef (polynomialRingsDef_42 k)

def Tangent2 : Prop := ∀ (k K : Type) [CommRing k] [Field K] [Algebra k K] (G : ArtinGaloisStruct584 k) (n : ℕ)
  (v : spec k (DualNumber K) ⟶ G.X), (n : K) ≠ 0 → specMap (TrivSqZeroExt.fstHom k K K) ≫ v = 1 → v ^ n = 1 → v = 1

def TensorLiouvilleLocalNs : Prop := ∀ (k : Type) [Field k] (Z : Over (Spec (.of k))), IsSchemeEqPred Z →
  (∀ (Ω : Type) [Field Ω] [Algebra k Ω], Finite (spec k Ω ⟶ Z)) ∨ ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (j : spec k R ⟶ Z) (f : R →ₐ[k] ArtinGaloisNs8 k), IsOpenImmersion j.left ∧ IsSchemesCurvesMemPred10 f

def SchemesCurvesStruct236 : Prop := ∀ (k : Type) [Field k] (G : ArtinGaloisStruct584 k) (n : ℕ), IsSchemeEqPred G.X → MatrixLinearNs902 G n ∨
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : spec k R ⟶ G.X) (f : R →ₐ[k] ArtinGaloisNs8 k),
    IsImmersion j.left ∧ j ^ n = 1 ∧ IsSchemesCurvesMemPred10 f

def SchemesCurvesStruct150 : Prop := ∀ (k : Type) [Field k] (G : ArtinGaloisStruct584 k) [IsCommMonObj G.X] (n : ℕ), IsSchemeEqPred G.X →
  (n : k) ≠ 0 → MatrixLinearNs902 G n

def Lift : Prop := ∀ (k O K : Type) [CommRing k] [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra k O]
  [Algebra k K] [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K] (X : Over (Spec (.of k))), IsProper X.hom →
    Bijective fun P : spec k O ⟶ X => specMap (IsScalarTower.toAlgHom k O K) ≫ P

def SchemesCurvesNs798 : Prop := ∀ (k Ω : Type) [CommRing k] [Field Ω] [Algebra k Ω] (X : Over (Spec (.of k)))
  (P : spec k Ω ⟶ X), LocallyOfFiniteType X.hom → ∃ s : Set Ω, s.Finite ∧
    ∀ σ τ : Ω →ₐ[k] Ω, specMap σ ≫ P = specMap τ ≫ P ↔ ∀ x ∈ s, σ x = τ x

def SchemesCurvesNs870 : Prop := ∀ (k : Type) [Field k] [Fintype k] (B : AbelianVariety k) (m : ℕ)
  (x : spec k B.SchemesCurvesStruct8 ⟶ B.toOver), 0 < m → x.left = B.toOver.left.fromSpecStalk (genericPoint _) →
    ∃ j : B.SchemesCurvesStruct8 →ₐ[k] B.SchemesCurvesStruct8, convexMeasureDef_12 k _ m ≫ x = (specMap j ≫ x) * x

def Lang : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (B : AbelianVariety k)
  (m : ℕ) (P : spec k Ω ⟶ B.toOver), 0 < m → ∃ Q, convexMeasureDef_12 k Ω m ≫ Q = P * Q

def MatrixLinearNs112 : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (B : AbelianVariety k)
  (O : ValuationSubring Ω), (∀ c, algebraMap k Ω c ∈ O) → ∃ N : Subgroup (spec k Ω ⟶ B.toOver),
    (∀ (σ τ : Ω →ₐ[k] Ω) Q, CoreArithmeticNs22 O σ τ → (specMap σ ≫ Q) / (specMap τ ≫ Q) ∈ N) ∧
    ∀ (m : ℕ) c, 0 < m → convexMeasureDef_12 k Ω m ≫ c = c → (c ∈ N → c = 1) ∧ ∀ (R : Type) [CommRing R] [Algebra k R]
      (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] Ω), IsImmersion j.left → (∀ y, f y ∈ O) → (specMap f ≫ j) / c ∈ N →
        ∃ g : R →ₐ[k] Ω, specMap g ≫ j = c ∧ ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ O.nonunits

def SchemesCurvesNs704 : Prop := ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (B : AbelianVariety k), MatrixLinearNs902 (.mk B.toOver) p

def CombinatoricsGraphNs176 : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (e : R →+* S) (G : ArtinGaloisStruct584 R) (Y : Scheme.{0})
  (y : Y ⟶ Spec (.of S)) (y' : Y ⟶ Spec (.of R)), y ≫ Spec.map (CommRingCat.ofHom e) = y' →
    ∃ φ : (Over.mk y ⟶ (injDef e G).X) ≃* (Over.mk y' ⟶ G.X), ∀ P, (φ P).left = P.left ≫ pullback.fst _ _

def SchemesCurvesNs188 : Prop := ∀ (k : Type) [Field k] (T : ArtinGaloisStruct584 k) (n : ℕ), IsTorus T → n ≠ 0 → MatrixLinearNs902 T n

def SchemesCurvesStruct242 : Prop := ∀ (k : Type) [Field k] (G₀ G : ArtinGaloisStruct584 k) [IsCommMonObj G.X] (j : G₀ ⟶ G) (n : ℕ),
  IsSchemeEqPred G.X → IsOpenImmersion j.hom.hom.left → MatrixLinearNs902 G₀ n → MatrixLinearNs902 G n

def SchemesCurvesStruct54 : Prop := ∀ (k : Type) [Field k] [Finite k] (G : ArtinGaloisStruct584 k) [IsCommMonObj G.X] (n : ℕ),
  IsSchemeEqPred G.X → HasSemiabelianComponent G → n ≠ 0 → MatrixLinearNs902 G n

def SchemesCurvesNs596 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AbelianVariety k)
  (𝒩 : SchemesCurvesNs618 A R) (law : GrpObj (Over.mk 𝒩.hom)), Injective (algebraMap R k) → MatrixLinearNs1238 𝒩 law →
    IsCommMonObj (Over.mk 𝒩.hom) ∧
      ∀ n : ℕ, 𝒩.generic ≫ (𝟙 (Over.mk 𝒩.hom) ^ n).left = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic

def IsAbsSchemeEqPred : Prop := ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), LocallyOfFiniteType f →
  (∀ (Ω : Type) [Field Ω] (Q : Spec (.of Ω) ⟶ Y), {P | P ≫ f = Q}.Finite) → LocallyQuasiFinite f

def IsSchemesCurvesEqPred74 : Prop := TensorLiouvilleLocalNs → SchemesCurvesStruct236
def IsSchemesCurvesEqPred278 : Prop := SchemesCurvesNs250 → Tangent2 → SchemesCurvesStruct236 → SchemesCurvesStruct150
def IsSchemesCurvesEqPred220 : Prop := SchemesCurvesNs250 → InjStruct2 → SchemesCurvesNs870
def AbelianHeightsNs368 : Prop := ArtinGaloisRingNs → Lift → SchemesCurvesNs870 → Lang
def ArtinGaloisNs2312 : Prop := Lift → MatrixLinearNs112
def IsSchemesCurvesEqPred114 : Prop :=
  PrimeNcardStruct → InjCardStruct6 → SchemesCurvesStruct236 → SchemesCurvesNs798 → Lang → MatrixLinearNs112 → SchemesCurvesNs704
def IsSchemesCurvesEqPred144 : Prop := CombinatoricsGraphNs176 → SchemesCurvesNs188
def IsSchemesCurvesEqPred206 : Prop := SchemesCurvesStruct150 → SchemesCurvesNs704 → SchemesCurvesNs188 → SchemesCurvesStruct242 → SchemesCurvesStruct54
def IsSchemesCurvesEqPred160 : Prop := CombinatoricsGraphNs176 → SchemesCurvesNs596
def IsSchemesCurvesEqPred12 : Prop := CombinatoricsGraphNs176 → SchemesCurvesStruct150 → SchemesCurvesStruct54 → SchemesCurvesNs596 → IsAbsSchemeEqPred → ArtinGaloisStruct4
def IsSchemesCurvesEqPred182 : Prop := CombinatoricsGraphNs176 → SchemesCurvesNs366

end Arithmetic2.AbelianHeights.Semiabelian
