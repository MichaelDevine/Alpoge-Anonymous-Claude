import Proofs.NumberField.NumberFieldMvpolyPoly123
import Proofs.NumberField.NumberFieldMvpolyPoly130

section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.One
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_5167.V.aux_sym_6479 (aux_sym_5179)
open Fintype (card)

structure AuxNs455 (σ : Type) (r : ℕ) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  c : γ → ℚ
  s : ℕ
  e : Fin s ↪ σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ
  ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ

attribute [instance] AuxNs455.fintype

namespace AuxNs455
variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : AuxNs455 σ r)

def AuxNs32 (g : ℕ) : Prop := card 𝓛.γ ≤ g ∧ (∀ i, aux_sym_388 g (𝓛.R i)) ∧ ∀ i, aux_sym_388 g (𝓛.ρ i)

def aux_decl_136 : ℝ := 1 + ∑ k, ht (𝓛.c k)

end AuxNs455

variable (a : ℕ) (G : ℕ → ℕ)

end aux_sym_5167.V.AuxNs391

end

end

section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.aux_sym_6479 (aux_sym_5179)
open Fintype (card)

structure AuxNs1544 (γ : Type) (s : ℕ) (ι : Type) where
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  monic : W.Monic

namespace AuxNs1544
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r r' : ℕ}
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r))
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → S)

def AuxNs336 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S)
    (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  let d := fun h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) =>
    ∑ k, z k * mvpolyPolyEvalDef_14 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))
  d f - mvpolyPolyEvalDef_14 c t ϑ (Polynomial.derivative f) * d 𝒮.W / mvpolyPolyEvalDef_14 c t ϑ
      (Polynomial.derivative 𝒮.W)

def auxDef_7086 (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) : S :=
  𝒮.AuxNs336 c t ϑ z (𝒮.A l) / mvpolyPolyEvalDef_14 c t ϑ (𝒮.A l) - 𝒮.AuxNs336 c t ϑ z 𝒮.B / mvpolyPolyEvalDef_14 c t ϑ 𝒮.B

def aux_sym_14 (t : Fin s → S) (ϑ : S) (I : Fin s → σ ⊕ Fin r) : S :=
  (Matrix.of fun j i => 𝒮.auxDef_7086 c t ϑ (Sum.elim 0 (Pi.single j 1)) (I i)).det

end AuxNs1544

variable (a : ℕ) (G : ℕ → ℕ)

end aux_sym_5167.V.AuxNs391

end

end
