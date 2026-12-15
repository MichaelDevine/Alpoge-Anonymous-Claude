module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def PolynomialRingsNs1416 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (D : MvPolynomial (Fin 2) F), D.IsHomogeneous n → ∀ x : Fin (n + 1) → Fin 2 → F,
    IsAbelianHeightsNeZeroPred70 x → (∀ k, eval (x k) D = 0) → D = 0

def PrimeStruct118 : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ), IsRelPrime (f.form 0) (f.form 1)

def MvpolyPolyStruct208 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (P₀ P₁ : MvPolynomial (Fin 2) F), P₀.IsHomogeneous δ →
    P₁.IsHomogeneous δ → P₀ * f.form 1 = P₁ * f.form 0 → ∃ a : F, P₀ = C a * f.form 0 ∧ P₁ = C a * f.form 1

def IsPolynomialRingsEqPred1588 : Prop := PrimeStruct118 → MvpolyPolyStruct208

def MatrixStruct116 : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (m n : ℕ) (A : Matrix (Fin m) (Fin n) E) (v : Fin n → F), v ≠ 0 →
    (A.map (E.subtype : E →+* F)).mulVec v = 0 → (∀ w, (A.map (E.subtype : E →+* F)).mulVec w = 0 → ∃ a : F, w = a • v) →
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i ∈ E

def CoeffStruct4 : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (δ : ℕ) (f : AbelianHeightsNs180 F δ), (∀ t : F, f.IsAbelianHeightsExistsPred148 ![t, 1] → t ∈ E) →
    ¬ f.IsNcardAbsLePred4 (2 * δ + 2) → ∃ c : F, c ≠ 0 ∧ ∀ e m, c * (f.form e).coeff m ∈ E

def PolynomialRingsNs214 : Prop :=
  PolynomialRingsStruct266 → PolynomialRingsStruct310 → PolynomialRingsNs1416 → MvpolyPolyStruct208 → MatrixStruct116 → CoeffStruct4

end Arithmetic2.PolynomialRingsNs518
