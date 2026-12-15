module
public import Proofs.MatrixLinear.PolynomialRingsNs86MatrixLinear144

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs86
open MvPolynomial AbcStatement Arithmetic2.V.EffectiveForm
open Fintype (card)

def IsAbsPropPred26 {γ ι : Type} : γ ⊕ Option ι → (γ ⊕ Unit) ⊕ ι
  | .inl j => .inl (.inl j)
  | .inr none => .inl (.inr ())
  | .inr (some i) => .inr i

def WittSubspaceNs638 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F]
  (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ Option ι) ℤ) (c : γ → F), card (Option ι) ≤ M → (∀ i, Bounded2 g (Y i)) →
  (∃ t : ℕ, t ≤ Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g ∧ Arithmetic2.PolynomialRingsNs86.IsMvpolyPolyExistsPred234 (fun i => rename IsAbsPropPred26 (Y i))
      (algebraMap F (AlgebraicClosure F) ∘ Sum.elim c fun _ => (t : F))) ∨
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g ∧
      (∀ k, Bounded2 (Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g) (P.coeff k)) ∧ P.map (aeval c).toRingHom ≠ 0 ∧
      ∀ y : Option ι → AlgebraicClosure F, (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) →
        Polynomial.aeval (y none) (P.map (aeval c).toRingHom) = 0

def PolynomialRingsNs1466 : Prop := Arithmetic2.PolynomialRingsNs86.MatrixLinearLinearNs2 → WittSubspaceNs638

def IsMvpolyPolyNatDegExistsPred4 : Prop := ∀ (γ ι κ F : Type) [Fintype γ] [Fintype ι] [Fintype κ] [Field F] [CharZero F] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → F), card ι ≤ M → (∀ i, Bounded2 g (Y i)) →
  Arithmetic2.PolynomialRingsNs86.IsMvpolyPolyExistsPred234 Y (algebraMap F (AlgebraicClosure F) ∘ c) →
  ∃ (y : ι → AlgebraicClosure F) (n : ι → ℕ) (P : ι → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
    (∀ i, aeval (Sum.elim (algebraMap F _ ∘ c) y) (Y i) = 0) ∧ ∀ l, n l ≤ Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g ∧
      (y l = n l ∨ ((P l).natDegree ≤ Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g ∧
        (∀ k, Bounded2 (Arithmetic2.PolynomialRingsNs86.matrixLinearDef_702 M g) ((P l).coeff k)) ∧
        (P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom ≠ 0 ∧
        Polynomial.aeval (y l) ((P l).map (aeval (Sum.elim c fun i => (n i : F))).toRingHom) = 0))

def PolynomialRingsNs122 : Prop := WittSubspaceNs638 → IsMvpolyPolyNatDegExistsPred4

def AbelianHeightsNs234 : Prop := ∀ (γ F : Type) [Fintype γ] [Field F] [NumberField F] (B : ℕ)
  (P : Polynomial (MvPolynomial γ ℤ)) (c : γ → F) (α : F), (∀ k, Bounded2 B (P.coeff k)) → P.map (aeval c).toRingHom ≠ 0 →
  (P.map (aeval c).toRingHom).eval α = 0 → ht α ≤ (B + 1) * (1 + ∑ j, ht (c j))

def ArtinGaloisNs2812 : Prop := IsMvpolyPolyNatDegExistsPred4 → AbelianHeightsNs234 → Arithmetic2.PolynomialRingsNs86.IsSumExistsPred72

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs86
