import Proofs.Matrix.MatrixDetTrace5
import Proofs.Scheme.SchemeIntermediateFieldNumberField3

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716
open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev AuxNs4330 (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R

section
variable {F : Type} [Field F] (i : F →+* aux_sym_335) (G H : Grp (Over (Spec (.of F))))

def auxDef_13552 (R : Type) [Ring R] : Prop := ∃ φ : R ≃ (G ⟶ G), ∀ a b,
  φ (a * b) = φ b ≫ φ a ∧ (φ (a + b)).hom.hom = (φ a).hom.hom * (φ b).hom.hom

variable {G H} in
def kernel (f : G ⟶ H) : Set (Over.mk (schemeRingHomDef_27 i) ⟶ G.X) := {P | P ≫ f.hom.hom = 1}

def aux_sym_7087 (X : ℕ) : Prop := (∃ f : G ⟶ H, (kernel i f).Finite) → ∃ f : G ⟶ H, (kernel i f).encard ≤ X
end

variable {K : aux_decl_563} (X : ℕ) (A B : AuxNs6036 K)

abbrev aux_sym_2528 : Grp (Over (Spec (.of aux_sym_335))) := (Over.pullback (schemeRingHomDef_27 (algebraMap K aux_sym_335))).mapGrp.obj A.toGrp

abbrev AuxStruct92 : Type := A.AuxStruct13 (algebraMap K aux_sym_335)

variable {A} in
def aux_sym_47 (s : aux_sym_335 ≃ₐ[K] aux_sym_335) (P : AuxStruct92 A) : AuxStruct92 A :=
  (Over.homMk (schemeRingHomDef_27 (s : aux_sym_335 →+* aux_sym_335)) (by
    simp only [Over.mk_hom, schemeRingHomDef_27, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (schemeRingHomDef_27 (algebraMap K aux_sym_335)) ⟶ Over.mk (schemeRingHomDef_27 (algebraMap K aux_sym_335))) ≫ P

variable {A B} in
def auxDef_3940 (n : ℕ) (φ : AuxStruct92 A → AuxStruct92 B) : Prop := ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def complexDef_637 (x : aux_sym_335) : Prop := ∃ y, ∀ e : aux_sym_335 →+* ℂ, e y = starRingEnd ℂ (e x)

def ringHomAlgHomDef_21 : Prop := aux_sym_7087 (algebraMap K aux_sym_335) A.toGrp B.toGrp X ∧ aux_sym_7087 (RingHom.id _) (aux_sym_2528 A) (aux_sym_2528 B) X

def AuxNs5258 : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n ≠ 0, ∀ φ : AuxStruct92 A → AuxStruct92 B, auxDef_3940 n φ →
  (∀ s P, P ^ n = 1 → φ (aux_sym_47 s P) = aux_sym_47 s (φ P)) →
    ∃ f : A.toGrp ⟶ B.toGrp, ∀ P : AuxStruct92 A, P ^ n = 1 → P ≫ f.hom.hom = φ P ^ N

def subgroupPrimeDef_2 : Prop := ∀ n ≠ 0, ∀ H : Subgroup (AuxStruct92 A), (∀ P ∈ H, P ^ n = 1 ∧ ∀ s, aux_sym_47 s P ∈ H) →
  ∃ (N : ℕ) (u : A.toGrp ⟶ A.toGrp), 0 < N ∧ N ≤ X ∧ (∀ P : AuxStruct92 A, P ^ n = 1 → P ≫ u.hom.hom ∈ H) ∧
    (∀ P ∈ H, ∃ Q : AuxStruct92 A, Q ^ n = 1 ∧ Q ≫ u.hom.hom = P ^ N) ∧ (n.Prime → X < n → ∀ P ∈ H, P ≫ u.hom.hom = P)

def AuxNs309 : Prop := ∀ n ≠ 0, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : AuxStruct92 A → AuxStruct92 A, auxDef_3940 n φ →
  (∀ (u : A.toGrp ⟶ A.toGrp) (P : AuxStruct92 A), P ^ n = 1 → φ (P ≫ u.hom.hom) = φ P ≫ u.hom.hom) →
    ∃ l : List (aux_sym_335 ≃ₐ[K] aux_sym_335), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (aux_sym_47 · P)).prod

def TorsionCMInternal : Prop :=
  {P : AuxStruct92 A | IsOfFinOrder P ∧ ∀ s, (∀ x, complexDef_637 x → s x = x) → aux_sym_47 s P = P}.encard ≤ X ∧
    {P : A.AuxStruct13 (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def algHomPrimeDef_7 : Prop := A.aux_decl_432 ≠ 0 → ∀ l : ℕ, l.Prime →
  (∀ s : aux_sym_335 ≃ₐ[K] aux_sym_335, (∀ ζ, IsOfFinOrder ζ → s ζ = ζ) →
    ∃ k, ∀ P : AuxStruct92 A, P ^ l = 1 → aux_sym_47 (s ^ l ^ k) P = P) → l ≤ X

def numberFieldFinrankSubringDef : Prop := ∀ g d, ∃ S : Finset (Subring (AuxNs4330 g ℤ)), S.card ≤ bound g d ∧ (∀ R ∈ S, Order (bound g d) R) ∧
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), finrank ℚ K ≤ d → A.aux_decl_432 = g →
    (∃ R ∈ S, auxDef_13552 (aux_sym_2528 A) R) ∧ ∃ R ∈ S, auxDef_13552 A.toGrp R

def numberFieldFinrankFinsetDef_10 : Prop := ∀ g d, ∃ S : Finset (LieSubalgebra ℚ (AuxNs4330 g ℚ) × AuxNs4330 g ℤ), S.card ≤ bound g d ∧
  (∀ x ∈ S, aux_sym_2482 (bound g d) x) ∧
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), finrank ℚ K ≤ d → A.aux_decl_432 = g → ∀ σ,
    (∃ Λ, A.ringHomComplexDerivDef σ Λ) ∧ ∀ Λ, A.ringHomComplexDerivDef σ Λ → ∃ P j E, AuxNs146 Λ P j ∧ auxDef_65 j E ∧ (aux_sym_5093 j, E) ∈ S

def AuxNs92 : Prop := ∀ g d (K : aux_decl_563) [NumberField K] (A B : AuxNs6036 K), finrank ℚ K ≤ d → A.aux_decl_432 ≤ g →
  B.aux_decl_432 ≤ g → ringHomAlgHomDef_21 (bound g d) A B ∧ AuxNs5258 (bound g d) A B ∧ subgroupPrimeDef_2 (bound g d) A ∧ AuxNs309 (bound g d) A ∧
    TorsionCMInternal (bound g d) A ∧ algHomPrimeDef_7 (bound g d) A

def aux_sym_8238 : Prop := (∀ ζ, IsOfFinOrder ζ → complexDef_637 ζ) ∧ ∀ (F : aux_decl_563) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, complexDef_637 x

end aux_sym_9716
