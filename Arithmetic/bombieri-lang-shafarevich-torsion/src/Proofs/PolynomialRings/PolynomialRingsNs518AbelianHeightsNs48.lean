module
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeights2
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct344
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsStruct416
public import Proofs.AbelianHeights.PolynomialRingsNs518AbelianHeightsLe

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def AbelianHeightsNs48 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (X : ℝ), {s : ℝ | s ≤ X ∧ ∃ g : AbelianHeightsNs180 F δ, g.size = s}.Finite

def PolynomialRingsStruct328 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : AbelianHeightsNs180 F δ), ¬ f.IsNcardAbsLePred4 2 →
    ∃ (g : AbelianHeightsNs180 F δ) (M : GL (Fin 2) F), f.ArtinGaloisNs4 g M ∧ IsAbelianHeightsLePred78 g

def IsPolynomialRingsEqPred1060 : Prop := AbelianHeightsNs48 → PolynomialRingsStruct300 → PolynomialRingsStruct416 → PolynomialRingsStruct328

def CoreArithmeticNs2510 : Prop := PolynomialRingsStruct302 → PolynomialRingsStruct328 → AbelianHeightsStruct162

end Arithmetic2.PolynomialRingsNs518
