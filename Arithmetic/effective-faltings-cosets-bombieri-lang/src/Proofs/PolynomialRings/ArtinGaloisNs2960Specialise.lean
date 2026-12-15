module
public import Proofs.LinearRecurrence.ArtinGaloisNs2960SymbolsMvpolyPolySupp
public import Proofs.WittSubspace.WittSubspaceNs38Bounded2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs38 MvPolynomial

def specialise {γ ι : Type} (c : γ → ℤ) : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial (Empty ⊕ ι) ℤ :=
  eval₂Hom C (Sum.elim (fun g => C (c g)) fun i => X (.inr i))
structure Specialises {γ Φ B : Type} {s : ℕ} (𝓖 : ArtinGaloisNs80 γ s Φ B) (c : γ → ℤ) (𝓜 : ArtinGaloisNs80 Empty s Φ B) : Prop where
  tree : 𝓖.inv = 𝓜.inv ∧ 𝓖.fr = 𝓜.fr ∧ 𝓖.root = 𝓜.root ∧ 𝓖.par = 𝓜.par ∧ 𝓖.pos = 𝓜.pos ∧ 𝓖.u = 𝓜.u ∧ 𝓖.u' = 𝓜.u' ∧ 𝓖.absDef_232 = 𝓜.absDef_232
  poly : specialise c 𝓖.dl = 𝓜.dl ∧ 𝓖.W.map (specialise c) = 𝓜.W ∧ (∀ f, (𝓖.el f).map (specialise c) = 𝓜.el f ∧
    (𝓖.mp f).map (specialise c) = 𝓜.mp f) ∧ ∀ β, specialise c (𝓖.P β) = 𝓜.P β
def PolynomialRingsStruct96 : Prop := ∀ {γ Φ B : Type} {s : ℕ} (𝓖 : ArtinGaloisNs80 γ s Φ B) (c : γ → ℤ) (𝓜 : ArtinGaloisNs80 Empty s Φ B), Specialises 𝓖 c 𝓜 →
  (𝓜.MatrixLinearNs622 Empty.elim → 𝓖.MatrixLinearNs622 c) ∧ (∀ (S : Type) [CommRing S] (t : Fin s → S), mvpolyPolyDef_454 c t 𝓖.dl = mvpolyPolyDef_454 Empty.elim t 𝓜.dl ∧
    𝓖.W.map (mvpolyPolyDef_454 c t) = 𝓜.W.map (mvpolyPolyDef_454 Empty.elim t) ∧ ∀ f, (𝓖.mp f).map (mvpolyPolyDef_454 c t) = (𝓜.mp f).map (mvpolyPolyDef_454 Empty.elim t)) ∧
  ∀ (L : Type) [Field L] [NumberField L] (t : Fin s → ℚ) (ϑ : L), 𝓖.val c t ϑ = 𝓜.val Empty.elim t ϑ
abbrev ConvexMeasureStruct (Φ B : Type) (s b : ℕ) := ((Bool ⊕ Φ × Bool) × Fin (b + 1) × (Fin s → Fin (b + 1))) ⊕ B × (Option (Fin s) → Fin (b + 1))
def PolynomialRingsStruct464 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s b : ℕ), ∃ 𝒢 : Set (ArtinGaloisNs80 (ConvexMeasureStruct Φ B s b) s Φ B), 𝒢.Finite ∧
  (∀ 𝓖 ∈ 𝒢, PolynomialRingsNs1628 ((s + 1) * b + 1) 𝓖) ∧ ∀ (X : ℕ) (𝓜 : ArtinGaloisNs80 Empty s Φ B), IsLinearRecurrenceEqPred38 X b 𝓜 →
    ∃ 𝓖 ∈ 𝒢, ∃ c, Specialises 𝓖 c 𝓜 ∧ ∀ g, (c g).natAbs ≤ X ^ b

def IsPolynomialRingsEqPred408 : Prop := PolynomialRingsStruct96 → PolynomialRingsStruct464 → IsLinearRecurrenceExistsPred48

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
