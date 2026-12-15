import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsNs1506Part2
import Proofs.WittSubspace.OneSymbolsIdealNormIdeal

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial AbcStatement Arithmetic2.V.EffectiveForm Arithmetic2.One
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.V.MatrixLinearNs1664 (padicNormAbsPrimeDef)
open Fintype (card)

structure PolynomialRingsNs116 (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] PolynomialRingsNs116.fintype

namespace PolynomialRingsNs116
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r)

def PolynomialRingsNs10 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, Bounded2 g (𝓛.R i)) ∧ ∀ i, Bounded2 g (𝓛.ρ i)

def height_2 : ℝ := 1 + ∑ k, ht (𝓛.c k)

end PolynomialRingsNs116

variable (a : ℕ) (G : ℕ → ℕ)

end Arithmetic2.V.WittSubspaceNs66

end

end

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs1664 (padicNormAbsPrimeDef)
open Fintype (card)

structure MatrixLinearNs598 (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace MatrixLinearNs598
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ}
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def MatrixLinearNs108 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * mvpolyPolyDef_1352 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative f) * d 𝒮.W / mvpolyPolyDef_1352 c t ϑ
      (Polynomial.derivative 𝒮.W)

def polynomialRingsDef_630 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.MatrixLinearNs108 c t ϑ z (𝒮.A l) / mvpolyPolyDef_1352 c t ϑ (𝒮.A l) - 𝒮.MatrixLinearNs108 c t ϑ z 𝒮.B / mvpolyPolyDef_1352 c t ϑ 𝒮.B

def mvpolyPolyMvpolyDef (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

end MatrixLinearNs598

variable (a : ℕ) (G : ℕ → ℕ)

end Arithmetic2.V.WittSubspaceNs66

end

end
