import Proofs.NumberField.NumberFieldFinrankAlgHom3
import Proofs.Derivation.DerivationMvpolyIdealDefs

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField AuxNs3019.AuxNs3294 MvPolynomial

def AuxNs2792 : Prop :=
  ∀ (K : aux_decl_563) (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)),
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (T : AuxNs3260 ρ)
      (e : Additive (A.AuxStruct13 (algebraMap K aux_sym_335)) ≃+ T.aux_sym_3628 aux_sym_335), AuxNs70 ρ ∧ (∀ j, T.AuxStruct170 j) ∧
      ∀ P y, T.AuxNs346 (e (.ofMul P)) y ↔ c.AuxNs5668 P y

def AuxNs4846 : Prop :=
  ∀ (K : aux_decl_563) (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), AuxNs70 σ ∧
      ∀ P y, c.AuxNs5668 P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def numberFieldDef_70 : Prop := ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K), ∃ m, Nonempty (A.AuxNs6103 m)

def AuxNs5191 : Prop :=
  numberFieldDef_70 → AuxNs2792 → AuxNs4846 → AuxNs426 → auxDef_11635 → auxDef_10677

def AuxNs5806 : Prop := AuxNs2792 → AuxNs4846 → AuxNs426 → auxDef_8294 → numberFieldFinrankSubgroupDef

end AuxNs4536
