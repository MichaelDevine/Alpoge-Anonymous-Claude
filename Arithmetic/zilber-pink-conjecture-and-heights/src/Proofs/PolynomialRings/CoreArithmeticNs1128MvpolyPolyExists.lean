module
public import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsNs1506

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs48 Arithmetic2.V.ArtinGaloisNs3096
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst IsMvpolyPolyExistsPred24)
open Arithmetic2.V.MatrixLinearNs768 (MatrixLinearNs82)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Fintype (card)

def IsMvpolyPolyExistsPred240 : Prop := IsMvpolyPolyExistsPred24 → ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  IsMvpolyPolyPropPred238 (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : CoreArithmeticNs62 K F), MatrixLinearNs82 z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧ (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      IsMvpolyPolyPropPred238 (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧ AlgebraicIndependent F (x' ∘ e)

def IsMvpolyPolySumNeZeroPred4 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ] (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded2 g q → subst c q ≠ 0 → aeval t (subst c q) = 0 →
    IsMvpolyPolyExistsPred246 g ((g + 1) * (1 + ∑ k, ht (c k))) t

def PolynomialRingsMultivariateNs (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K) (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded2 g θ → PolynomialRingsNs1488 g W →
  PolynomialRingsNs1488 g B → (∀ l, PolynomialRingsNs1488 g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) → (∀ l, x l ≠ 0) →
  (∀ f, Bounded2 g (num f) ∧ Bounded2 g (den f) ∧ abelianHeightsDef_36 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    abelianHeightsDef_36 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  mvpolyPolyDef_1352 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) W = 0 →
  IsMvpolyPolyPropPred4 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) W →
  mvpolyPolyDef_1352 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, mvpolyPolyDef_1352 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) B * x l =
    mvpolyPolyDef_1352 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : ArtinGaloisNs80 γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      CoreArithmeticModelNs (G^[4] g) 𝓜 (primePrimeDef c) ∧ 𝓜.W = W ∧
      IsWittSubspacePropPred52 𝓜 (algebraMap F K ∘ c) (x ∘ e) (abelianHeightsDef_36 (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), MatrixLinearNs402 (primePrimeDef c) c'' →
        IsWittSubspacePropPred52 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (abelianHeightsDef_36 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * abelianHeightsDef_36 c'' (v' ∘ co) (den f) = abelianHeightsDef_36 c'' (v' ∘ co) (num f)) ∧
          ∀ h, abelianHeightsDef_36 (algebraMap F K ∘ c) x h = 0 → abelianHeightsDef_36 c'' (v' ∘ co) h = 0

def IsPolynomialRingsEqPred378 : Prop := ArtinGaloisStruct378 → IsMvpolyPolyEqZeroPred8 → ∀ a G, WittSubspaceNs1180 a G → PolynomialRingsNs1234 G → PolynomialRingsMultivariateNs G

end Arithmetic2.Variants.PolynomialRingsNs2322.CoreArithmeticNs1128
