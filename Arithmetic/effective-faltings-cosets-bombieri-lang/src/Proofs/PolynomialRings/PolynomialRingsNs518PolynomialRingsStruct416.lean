module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def PolynomialRingsStruct416 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : AbelianHeightsNs180 F δ) (M N : GL (Fin 2) F), f.ArtinGaloisNs4 g M → g.ArtinGaloisNs4 h N → f.ArtinGaloisNs4 h (N * M)

def MatrixLinearNs802 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : AbelianHeightsNs180 F δ) (M : GL (Fin 2) F), f.ArtinGaloisNs4 g M →
    ∀ x, g.IsAbelianHeightsExistsPred148 ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.IsAbelianHeightsExistsPred148 x

def PolynomialRingsStruct302 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : AbelianHeightsNs180 F δ) (M : GL (Fin 2) F) (B : ℕ), f.ArtinGaloisNs4 g M → (g.IsNcardAbsLePred4 B ↔ f.IsNcardAbsLePred4 B)

def CoreArithmeticNs254 : Prop := MatrixLinearNs802 → PolynomialRingsStruct434 → PolynomialRingsStruct302

def PolynomialRingsNs900 : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (M : GL (Fin 2) F), ∃ g : AbelianHeightsNs180 F δ, f.ArtinGaloisNs4 g M

def PolynomialRingsStruct300 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AbelianHeightsNs180 F δ) (a b c : Fin 2 → F), f.IsAbelianHeightsExistsPred148 a → f.IsAbelianHeightsExistsPred148 b →
    f.IsAbelianHeightsExistsPred148 c → abelianHeightsDef_2 a b ≠ 0 → abelianHeightsDef_2 a c ≠ 0 → abelianHeightsDef_2 b c ≠ 0 →
      ∃ (g : AbelianHeightsNs180 F δ) (M : GL (Fin 2) F), f.ArtinGaloisNs4 g M ∧ g.CoreArithmeticNs2054

def MatrixLinearNs1278 : Prop := PolynomialRingsNs900 → MatrixLinearNs802 → PolynomialRingsStruct434 → PolynomialRingsStruct300

end Arithmetic2.PolynomialRingsNs518
