import Proofs.Galois.GaloisIntermediateFieldSubmodule2
import Proofs.Scheme.SchemeIntermediateFieldNumberField37

noncomputable section
namespace aux_sym_5167.aux_sym_6953.aux_sym_8254
open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField AuxNs4886

abbrev spec (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

def schemeRingHomDef_27 {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (ψ : R →ₐ[k] S) :
    spec k S ⟶ spec k R := Over.homMk (Spec.map (CommRingCat.ofHom (ψ : R →+* S))) (by
  simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

def aux_decl_111 (k R : Type) [Field k] [Fintype k] [CommRing R] [Algebra k R] (m : ℕ) : spec k R ⟶ spec k R :=
  schemeRingHomDef_27 (FiniteField.frobeniusAlgHom k R ^ m)

def AuxNs2284 {k : Type} [CommRing k] (G : schemeDef_252 k) (n : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], {P : spec k Ω ⟶ G.X | P ^ n = 1}.Finite

def schemeDef_28 {S : Scheme.{0}} (X : Over S) : Prop := LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

def algHomDef_124 {k R : Type} [Field k] [CommRing R] [Algebra k R] (f : R →ₐ[k] AuxNs101 k) : Prop :=
  Algebra.FiniteType k R ∧ aux_sym_353 k ∈ f.range ∧ ∀ y, f y ∈ aux_decl_438 (aux_sym_353 k)

def AuxNs332 : Prop := ∀ (k K : Type) [CommRing k] [Field K] [Algebra k K] (G : schemeDef_252 k) (n : ℕ)
  (v : spec k (DualNumber K) ⟶ G.X), (n : K) ≠ 0 → schemeRingHomDef_27 (TrivSqZeroExt.fstHom k K K) ≫ v = 1 → v ^ n = 1 → v = 1

def AuxNs6074 : Prop := ∀ (k : Type) [Field k] (Z : Over (Spec (.of k))), schemeDef_28 Z →
  (∀ (Ω : Type) [Field Ω] [Algebra k Ω], Finite (spec k Ω ⟶ Z)) ∨ ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (j : spec k R ⟶ Z) (f : R →ₐ[k] AuxNs101 k), IsOpenImmersion j.left ∧ algHomDef_124 f

def algHomDef_217 : Prop := ∀ (k : Type) [Field k] (G : schemeDef_252 k) (n : ℕ), schemeDef_28 G.X → AuxNs2284 G n ∨
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : spec k R ⟶ G.X) (f : R →ₐ[k] AuxNs101 k),
    IsImmersion j.left ∧ j ^ n = 1 ∧ algHomDef_124 f

def auxDef_7421 : Prop := ∀ (k : Type) [Field k] (G : schemeDef_252 k) [IsCommMonObj G.X] (n : ℕ), schemeDef_28 G.X →
  (n : k) ≠ 0 → AuxNs2284 G n

def Lift : Prop := ∀ (k O K : Type) [CommRing k] [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra k O]
  [Algebra k K] [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K] (X : Over (Spec (.of k))), IsProper X.hom →
    Bijective fun P : spec k O ⟶ X => schemeRingHomDef_27 (IsScalarTower.toAlgHom k O K) ≫ P

def AuxNs5668 : Prop := ∀ (k Ω : Type) [CommRing k] [Field Ω] [Algebra k Ω] (X : Over (Spec (.of k)))
  (P : spec k Ω ⟶ X), LocallyOfFiniteType X.hom → ∃ s : Set Ω, s.Finite ∧
    ∀ σ τ : Ω →ₐ[k] Ω, schemeRingHomDef_27 σ ≫ P = schemeRingHomDef_27 τ ≫ P ↔ ∀ x ∈ s, σ x = τ x

def AuxNs6123 : Prop := ∀ (k : Type) [Field k] [Fintype k] (B : AuxNs6036 k) (m : ℕ)
  (x : spec k B.auxDef_212 ⟶ B.toOver), 0 < m → x.left = B.toOver.left.fromSpecStalk (genericPoint _) →
    ∃ j : B.auxDef_212 →ₐ[k] B.auxDef_212, aux_decl_111 k _ m ≫ x = (schemeRingHomDef_27 j ≫ x) * x

def AuxNs5666 : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (B : AuxNs6036 k)
  (m : ℕ) (P : spec k Ω ⟶ B.toOver), 0 < m → ∃ Q, aux_decl_111 k Ω m ≫ Q = P * Q

def AuxNs353 : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (B : AuxNs6036 k)
  (O : ValuationSubring Ω), (∀ c, algebraMap k Ω c ∈ O) → ∃ N : Subgroup (spec k Ω ⟶ B.toOver),
    (∀ (σ τ : Ω →ₐ[k] Ω) Q, AuxNs56 O σ τ → (schemeRingHomDef_27 σ ≫ Q) / (schemeRingHomDef_27 τ ≫ Q) ∈ N) ∧
    ∀ (m : ℕ) c, 0 < m → aux_decl_111 k Ω m ≫ c = c → (c ∈ N → c = 1) ∧ ∀ (R : Type) [CommRing R] [Algebra k R]
      (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] Ω), IsImmersion j.left → (∀ y, f y ∈ O) → (schemeRingHomDef_27 f ≫ j) / c ∈ N →
        ∃ g : R →ₐ[k] Ω, schemeRingHomDef_27 g ≫ j = c ∧ ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ O.nonunits

def AuxNs4977 : Prop := ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (B : AuxNs6036 k), AuxNs2284 (.mk B.toOver) p

def AuxNs1289 : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (e : R →+* S) (G : schemeDef_252 R) (Y : Scheme.{0})
  (y : Y ⟶ Spec (.of S)) (y' : Y ⟶ Spec (.of R)), y ≫ Spec.map (CommRingCat.ofHom e) = y' →
    ∃ φ : (Over.mk y ⟶ (aux_sym_125 e G).X) ≃* (Over.mk y' ⟶ G.X), ∀ P, (φ P).left = P.left ≫ pullback.fst _ _

def AuxNs1415 : Prop := ∀ (k : Type) [Field k] (T : schemeDef_252 k) (n : ℕ), IsTorus2 T → n ≠ 0 → AuxNs2284 T n

def schemeDef_237 : Prop := ∀ (k : Type) [Field k] (G₀ G : schemeDef_252 k) [IsCommMonObj G.X] (j : G₀ ⟶ G) (n : ℕ),
  schemeDef_28 G.X → IsOpenImmersion j.hom.hom.left → AuxNs2284 G₀ n → AuxNs2284 G n

def auxDef_2700 : Prop := ∀ (k : Type) [Field k] [Finite k] (G : schemeDef_252 k) [IsCommMonObj G.X] (n : ℕ),
  schemeDef_28 G.X → schemeDef_65 G → n ≠ 0 → AuxNs2284 G n

def AuxNs4186 : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : AuxNs6036 k)
  (𝒩 : AuxNs4412 A R) (law : GrpObj (Over.mk 𝒩.hom)), Injective (algebraMap R k) → AuxNs3158 𝒩 law →
    IsCommMonObj (Over.mk 𝒩.hom) ∧
      ∀ n : ℕ, 𝒩.aux_sym_7162 ≫ (𝟙 (Over.mk 𝒩.hom) ^ n).left = (𝟙 A.toOver ^ n).left ≫ 𝒩.aux_sym_7162

def schemeDef_95 : Prop := ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), LocallyOfFiniteType f →
  (∀ (Ω : Type) [Field Ω] (Q : Spec (.of Ω) ⟶ Y), {P | P ≫ f = Q}.Finite) → LocallyQuasiFinite f

def auxDef_2682 : Prop := AuxNs6074 → algHomDef_217
def auxDef_9203 : Prop := AuxNs1761 → AuxNs332 → algHomDef_217 → auxDef_7421
def auxDef_7398 : Prop := AuxNs1761 → intermediateFieldAlgHomDef_4 → AuxNs6123
def AuxNs4406 : Prop := AuxNs2185 → Lift → AuxNs6123 → AuxNs5666
def AuxNs5061 : Prop := Lift → AuxNs353
def auxDef_3879 : Prop :=
  primeDef_113 → algHomCardDef_5 → algHomDef_217 → AuxNs5668 → AuxNs5666 → AuxNs353 → AuxNs4977
def auxDef_5035 : Prop := AuxNs1289 → AuxNs1415
def auxDef_6850 : Prop := auxDef_7421 → AuxNs4977 → AuxNs1415 → schemeDef_237 → auxDef_2700
def auxDef_5385 : Prop := AuxNs1289 → AuxNs4186
def auxDef_516 : Prop := AuxNs1289 → auxDef_7421 → auxDef_2700 → AuxNs4186 → schemeDef_95 → numberFieldDef_2
def auxDef_6240 : Prop := AuxNs1289 → AuxNs2576

end aux_sym_5167.aux_sym_6953.aux_sym_8254
