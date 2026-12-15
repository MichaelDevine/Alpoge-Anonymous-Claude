import Proofs.WittSubspace.PointBoundsMvpolyPolyInf
import Proofs.PolynomialRings.WittSubspaceNs66MvpolyPoly368

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2)
open Fintype (card)

def PolynomialRingsNs1424 : Prop := ∀ (F γ ι K S : Type) [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
  (c : γ → F) (T : ι → K) (Θ : K) (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), AlgebraicIndependent F T →
  W.Monic → ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap F K ∘ c) T Θ W → mvpolyPolyDef_1352 (algebraMap F K ∘ c) T Θ W = 0 →
  mvpolyPolyDef_1352 (algebraMap F K ∘ c) T Θ P = 0 → ∀ (t : ι → S) (θ : S), mvpolyPolyDef_1352 (algebraMap F S ∘ c) t θ W = 0 →
    mvpolyPolyDef_1352 (algebraMap F S ∘ c) t θ P = 0

def PolynomialRingsNs1634 : Prop := ∀ (F γ ι K : Type) [Field F] [Fintype ι] [DecidableEq ι] [Field K] [Algebra F K]
  (A : Subring K) (φ : A →+* F) (c : γ → F) (coreArithmeticDef_2748 : γ → A), (∀ k, (coreArithmeticDef_2748 k : K) = algebraMap F K (c k)) →
  (∀ k, φ (coreArithmeticDef_2748 k) = c k) → ∀ (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → F),
  (∀ l, φ (xA l) = x l) → (∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0) →
  IsMvpolyPolyPropPred238 T (fun i => subst c (ρ i)) x → IsMvpolyPolyPropPred238 T (fun i => subst c (ρ i)) fun l => (xA l : K)

def PolynomialRingsNs2076 (G : ℕ → ℕ) : Prop := ∀ (F γ K : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s N : ℕ) (c : γ → F) (T : Fin s → K) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F),
  Bounded2 N q → abelianHeightsDef_36 (algebraMap F K ∘ c) T q ≠ 0 → abelianHeightsDef_36 c t q = 0 →
    IsMvpolyPolyExistsPred246 N (G N * (1 + ∑ k, ht (c k))) t

def IsMvpolyPolyEqZeroPred42 : Prop := ∀ (F γ σ K : Type) [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  [Field K] [Algebra F K] (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F)
  (e : Fin s ↪ σ) (x' : σ ⊕ Fin r → K) (h_step_hyp_49074 : K), AlgebraicIndependent F (fun j => x' (.inl (e j))) →
  ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_hyp_49074 𝒮.W →
  mvpolyPolyDef_1352 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_hyp_49074 𝒮.W = 0 →
  mvpolyPolyDef_1352 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_hyp_49074 𝒮.B ≠ 0 →
  (∀ l, mvpolyPolyDef_1352 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_hyp_49074 𝒮.B * x' l =
    mvpolyPolyDef_1352 (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) h_step_hyp_49074 (𝒮.A l)) →
  (∀ i, aeval x' (ρ i) = 0) → 𝒮.CoreArithmeticModelNs ρ c e

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
