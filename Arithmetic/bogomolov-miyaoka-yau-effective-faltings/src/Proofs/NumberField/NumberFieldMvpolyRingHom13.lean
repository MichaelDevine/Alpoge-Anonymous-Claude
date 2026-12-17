import Proofs.Scheme.SchemeNumberFieldMvpolyDefs3
import Proofs.NumberField.NumberFieldMvpolyAlgHom18
import Proofs.MvPolynomial.MvpolyIdealLocalizationDefs

namespace AuxNs4536.AuxNs1624

open CategoryTheory AlgebraicGeometry MonObj NumberField AuxNs3019.AuxNs3294 MvPolynomial

def numberFieldMvpolyRingHomDef_13 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (G : AuxNs1624 K), ∃ (r n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
    (T : AuxNs3260 ρ) (X : AuxNs3328 T G.t) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      X.aux_sym_3628 R ≃+ Additive (Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X)), AuxNs70 ρ ∧ (∀ j, T.AuxStruct170 j) ∧
      ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : X.aux_sym_3628 R),
        (ψ S (X.map f P)).toMul.left = schemeRingHomDef_27 (f : R →+* S) ≫ (ψ R P).toMul.left

def AuxNs6481 : Prop := numberFieldDef_70 → numberFieldMvpolyRingHomDef_13

def AuxNs1436 : Prop :=
  ∀ (K : aux_decl_563) (G : AuxNs1624 K) (r : ℕ) (κ : Type) (ρ : κ → MvPolynomial (Fin (r + 1)) K)
    (T : AuxNs3260 ρ) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      T.aux_sym_3628 R ≃+ Additive (Over.mk (schemeRingHomDef_27 (algebraMap K R)) ⟶ G.X)),
    (∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.aux_sym_3628 R),
      (ψ S (T.map f P)).toMul.left = schemeRingHomDef_27 (f : R →+* S) ≫ (ψ R P).toMul.left) →
    (∃ c : G.AuxNs6103 (r + 1), (∀ o, c.AuxStruct170 o ↔ T.AuxStruct170 o) ∧
      ∀ P y, T.AuxNs346 P y ↔ c.AuxNs5668 (ψ aux_sym_335 P).toMul y) ∧
    ∀ X : Set G.X.left, IsClosed X → ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), AuxNs70 σ ∧
      ∀ P y, T.AuxNs346 P y → (Set.range (ψ aux_sym_335 P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def auxDef_2400 : Prop := numberFieldMvpolyRingHomDef_13 → mvpolyAlgHomDef_29 → mvpolyDef_102 → AuxNs1436 → numberFieldMvpolyDef_12

def AuxNs5806 : Prop := numberFieldMvpolyDef_12 → auxDef_8294 → numberFieldFinrankSubgroupDef

def AuxNs5191 : Prop := numberFieldMvpolyDef_12 → AuxNs3019.AuxNs3294.auxDef_10677 → auxDef_10677

end AuxNs4536.AuxNs1624
