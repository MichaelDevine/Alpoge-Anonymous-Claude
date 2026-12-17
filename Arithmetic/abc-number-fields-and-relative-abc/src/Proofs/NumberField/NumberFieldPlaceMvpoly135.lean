import Proofs.MvPolynomial.MvpolyEval8
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs14
import Proofs.WittVector.WittNumberFieldPlace25

section

noncomputable section
namespace aux_sym_5167.AuxNs3002
open Module MvPolynomial Filter Height Real
open aux_sym_5167.V (AuxStruct13)
open aux_sym_5167.V.aux_sym_6479 (AuxNs6563 aux_sym_5179 numberFieldTendstoFilterDef)

abbrev aux_sym_9762 : Type := Option Nat.Primes

structure AuxStruct286 : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : AuxNs6563 U J fun _ => ℚ

def AuxStruct286.auxDef_76 (𝒮 : AuxStruct286) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ))
    (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def AuxStruct286.aux_decl_382 (𝒮 : AuxStruct286) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ)
    (w : aux_sym_9762) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (aux_sym_5179 w (𝒮.𝔸.val i (g a)))

structure System extends AuxStruct286 where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  aux_sym_940 : ∀ j x, toAuxStruct286.auxDef_76 (P (j + 1)) x → toAuxStruct286.auxDef_76 (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toAuxStruct286.auxDef_76 (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  aux_sym_2770 : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  aux_sym_9916 : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
end System

end aux_sym_5167.AuxNs3002

end

end

section

noncomputable section
namespace aux_sym_5167.AuxNs3002
open Module Real NumberField Matrix aux_sym_4157
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ :=
  v.elim (fun v => v a ^ v.mult) fun w => w a

structure AuxStruct2 (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  aux_sym_8781 : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace AuxStruct2
variable (g : AuxStruct2 K n)
end AuxStruct2

end aux_sym_5167.AuxNs3002

end

end
