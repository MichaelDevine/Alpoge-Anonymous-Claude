import Proofs.WittSubspace.PointBoundsMvpolyPolyInf
import Proofs.PolynomialRings.WittSubspaceNs66MvpolyPoly368
import Proofs.PolynomialRings.PolynomialRingsNs2264MvpolyPolyStruct164

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2)
open Fintype (card)

def PolynomialRingsStruct142 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, ArtinGaloisNs1958 𝓛 c₀ x V A →
    IsMvpolyPolyPropPred238 (Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛)) (fun i => subst c₀ (mvpolyPolyDef_368 𝓛 i)) x

def PolynomialRingsNs374 : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : PolynomialRingsNs116 σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (γ : Type) [Fintype γ] (𝒮 : MatrixLinearNs598 γ 𝓛.s (σ ⊕ Fin r))
  (c : γ → F) (j : 𝓛.γ → γ) (ϑ : F), c ∘ j = c₀ → ArtinGaloisNs1958 𝓛 c₀ x V A →
  𝒮.Regular2 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.artinGaloisDef_50 c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra F S] (t : Fin 𝓛.s → S) (θ : S), mvpolyPolyDef_1352 (algebraMap F S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (mvpolyPolyDef_1352 (algebraMap F S ∘ c) t θ 𝒮.B) →
    let y := fun l => mvpolyPolyDef_1352 (algebraMap F S ∘ c) t θ (𝒮.A l) * Ring.inverse (mvpolyPolyDef_1352 (algebraMap F S ∘ c) t θ 𝒮.B)
    (∀ i, abelianHeightsDef_36 (algebraMap F S ∘ c) y (rename (Sum.map j id) (mvpolyPolyDef_368 𝓛 i)) = 0 ∨ i ∈ Set.range (ncard_supp_eq_zero_of_lin_indep_lem 𝓛)) ∧
      ∀ i, y (ncard_supp_eq_zero_of_lin_indep_lem 𝓛 i) = t i) →
  ∀ i l, 𝒮.polynomialRingsDef_630 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def IsPolynomialRingsEqPred348 : Prop := PolynomialRingsStruct142 → PolynomialRingsNs374
end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
