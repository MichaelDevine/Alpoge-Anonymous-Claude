module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32
public import Proofs.MvPolynomial.Mvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def AuxNs4134 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (D : MvPolynomial (Fin 2) F), D.IsHomogeneous n → ∀ x : Fin (n + 1) → Fin 2 → F,
    auxDef_10038 x → (∀ k, eval (x k) D = 0) → D = 0

def auxDef_9963 : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ), IsRelPrime (f.form 0) (f.form 1)

def mvpolyDef_188 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (P₀ P₁ : MvPolynomial (Fin 2) F), P₀.IsHomogeneous δ →
    P₁.IsHomogeneous δ → P₀ * f.form 1 = P₁ * f.form 0 → ∃ a : F, P₀ = C a * f.form 0 ∧ P₁ = C a * f.form 1

def auxDef_13353 : Prop := auxDef_9963 → mvpolyDef_188

def matrixRingHomSubfieldDef : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (m n : ℕ) (A : Matrix (Fin m) (Fin n) E) (v : Fin n → F), v ≠ 0 →
    (A.map (E.subtype : E →+* F)).mulVec v = 0 → (∀ w, (A.map (E.subtype : E →+* F)).mulVec w = 0 → ∃ a : F, w = a • v) →
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i ∈ E

def subfieldCoeffDef : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (δ : ℕ) (f : AuxNs2124 F δ), (∀ t : F, f.auxDef_7416 ![t, 1] → t ∈ E) →
    ¬ f.auxDef_2468 (2 * δ + 2) → ∃ c : F, c ≠ 0 ∧ ∀ e m, c * (f.form e).coeff m ∈ E

def AuxNs735 : Prop :=
  auxDef_8208 → auxDef_9831 → AuxNs4134 → mvpolyDef_188 → matrixRingHomSubfieldDef → subfieldCoeffDef

end aux_sym_5167.AuxNs1607
