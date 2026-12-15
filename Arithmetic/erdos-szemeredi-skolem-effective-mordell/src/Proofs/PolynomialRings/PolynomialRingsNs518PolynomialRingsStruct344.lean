module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open MvPolynomial

def PolynomialRingsStruct344 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (a : F) (x : Fin 2 → F), f.lift (a • x) = a ^ δ • f.lift x

def PolynomialRingsStruct266 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (x : Fin 2 → F), x ≠ 0 → f.lift x ≠ 0

def PolynomialRingsStruct434 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (a : F) (x : Fin 2 → F), a ≠ 0 →
    (f.IsAbelianHeightsExistsPred148 (a • x) ↔ f.IsAbelianHeightsExistsPred148 x)

def PolynomialRingsStruct310 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (x : Fin 2 → F), f.IsAbelianHeightsExistsPred148 x → f.IsAbelianHeightsExistsPred148 (f.lift x)

def NcardAbsStruct20 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (S : Set F) (B : ℕ),
    {t : F | f.IsAbelianHeightsExistsPred148 ![t, 1]} ⊆ S → S.encard ≤ B → f.IsNcardAbsLePred4 (B + 1)

end Arithmetic2.PolynomialRingsNs518
