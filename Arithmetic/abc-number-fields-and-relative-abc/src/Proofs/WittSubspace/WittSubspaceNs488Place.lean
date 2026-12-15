import Proofs.PolynomialRings.WittSubspaceNs488LiftPart2
import Proofs.ArtinGalois.MatrixLinearNs1664MatrixLinearNs2800
import Proofs.WittSubspace.VAbelianHeights36Part2

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs488
open Module MvPolynomial Filter Height Real
open Arithmetic2.V (CoreArithmeticNs62)
open Arithmetic2.V.MatrixLinearNs1664 (MatrixLinearNs2800 padicNormAbsPrimeDef IsTendstoEqPred8)

abbrev Place : Type := Option Nat.Primes

structure CoreArithmeticNs3364 : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : MatrixLinearNs2800 U J fun _ => ℚ

def CoreArithmeticNs3364.IsSumExistsPred2 (𝒮 : CoreArithmeticNs3364) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ))
    (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def CoreArithmeticNs3364.supp_eventually_lem (𝒮 : CoreArithmeticNs3364) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ)
    (w : Place) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (padicNormAbsPrimeDef w (𝒮.𝔸.val i (g a)))

structure System extends CoreArithmeticNs3364 where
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
  schemes_curves_eq_lem_248 : ∀ j x, toCoreArithmeticNs3364.IsSumExistsPred2 (P (j + 1)) x → toCoreArithmeticNs3364.IsSumExistsPred2 (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toCoreArithmeticNs3364.IsSumExistsPred2 (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  matrix_linear_eq_zero_of_matrix_sum_lem : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  schemes_curves_ne_zero_lem_170 : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
end System

end Arithmetic2.WittSubspaceNs488

end

end

section

noncomputable section
namespace Arithmetic2.WittSubspaceNs488
open Module Real NumberField Matrix AbcStatement
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

def size (v : InfinitePlace K ⊕ FinitePlace K) (a : K) : ℝ :=
  v.elim (fun v => v a ^ v.mult) fun w => w a

structure IsSubadditiveTensorNorm (K : Type) [Field K] [NumberField K] (n : ℕ) where
  A : InfinitePlace K ⊕ FinitePlace K → Matrix (Fin n) (Fin n) K
  y : InfinitePlace K ⊕ FinitePlace K → Fin n → ℝ
  lin_indep_det_exists_of_matrix_lem : ∀ v, (A v).det ≠ 0
  finite : {v | A v ≠ 1 ∨ y v ≠ 0}.Finite

namespace IsSubadditiveTensorNorm
variable (g : IsSubadditiveTensorNorm K n)
end IsSubadditiveTensorNorm

end Arithmetic2.WittSubspaceNs488

end

end
