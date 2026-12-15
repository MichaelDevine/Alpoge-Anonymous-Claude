import Proofs.PolynomialRings.EffectiveFormPolynomialRingsNs1628
import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrimePart3
import Proofs.WittSubspace.ArtinGaloisNs60Frames2Part2

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.ArtinGaloisNs3096
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

structure Sized2 (g : ℕ) (X : PolynomialRingsNs44) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι]
    (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, AlgOfSize g y (c j)) ∧ (∀ l, AlgOfSize g y (w l)) ∧ ∀ i, AlgOfSize g y (X.T i)

variable (G : ℕ → ℕ)

end Arithmetic2.V.EffectiveForm.Field
