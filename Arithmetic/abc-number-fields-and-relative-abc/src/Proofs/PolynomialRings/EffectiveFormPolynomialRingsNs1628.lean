import Proofs.WittSubspace.WittSubspaceNs424ConvexMeasurePermPart3
import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186Part2
import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758Part3
import Proofs.WittSubspace.VAbelianHeights36Part2
import Proofs.PolynomialRings.Arithmetic2MvpolyPolyCard

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def PolynomialRingsNs1628 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : ArtinGaloisNs80 γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ Bounded2 g 𝓜.dl ∧ PolynomialRingsNs1488 g 𝓜.W ∧
    (∀ f, PolynomialRingsNs1488 g (𝓜.el f)) ∧ ∀ β, Bounded2 g (𝓜.P β)

structure MatrixLinearStateNs (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] MatrixLinearStateNs.fintype

def MatrixLinearStateNs.PolynomialRingsNs10 {σ : Type} (S : MatrixLinearStateNs σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, Bounded2 g (S.H j)) ∧ ∀ i, Bounded2 g (S.R i)

def MatrixLinearStateNs.ncard_supp_eq_zero_of_lin_indep_lem {σ F : Type} (S : MatrixLinearStateNs σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def IsSumLePred28 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι]
    (w : ι → F) (x : F),
  QuotOfSize g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

end Arithmetic2.V.EffectiveForm
