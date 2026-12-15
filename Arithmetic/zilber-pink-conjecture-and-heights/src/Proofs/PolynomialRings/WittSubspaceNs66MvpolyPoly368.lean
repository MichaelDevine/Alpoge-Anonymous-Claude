module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
public import Proofs.AbelianHeights.PolynomialRingsNs14MvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66
open MvPolynomial NumberField AbcStatement Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst IsMvpolyPolyExistsPred24)
open Fintype (card)

namespace PolynomialRingsNs1376

def mvpolyPolyDef_368 {σ : Type} {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ

def ncard_supp_eq_zero_of_lin_indep_lem {σ : Type} {r : ℕ} (𝓛 : PolynomialRingsNs116 σ r) : Fin 𝓛.s ↪ σ ⊕ Fin r :=
  𝓛.e.trans ⟨Sum.inl, Sum.inl_injective⟩

def PolynomialRingsStruct142 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  𝓛.ArtinGaloisNs1958 x V A → IsMvpolyPolyPropPred238 (Finset.univ.map (ncard_supp_eq_zero_of_lin_indep_lem 𝓛)) (fun i => subst 𝓛.c (mvpolyPolyDef_368 𝓛 i)) x

def PolynomialRingsNs374 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : PolynomialRingsNs116 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (γ : Type) [Fintype γ] (𝒮 : MatrixLinearNs598 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (j : 𝓛.γ → γ) (ϑ : ℚ), c ∘ j = 𝓛.c →
  𝓛.ArtinGaloisNs1958 x V A → 𝒮.Regular2 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.artinGaloisDef_50 c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra ℚ S] (t : Fin 𝓛.s → S) (θ : S), mvpolyPolyDef_1352 (algebraMap ℚ S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (mvpolyPolyDef_1352 (algebraMap ℚ S ∘ c) t θ 𝒮.B) →
    let y := fun l => mvpolyPolyDef_1352 (algebraMap ℚ S ∘ c) t θ (𝒮.A l) * Ring.inverse (mvpolyPolyDef_1352 (algebraMap ℚ S ∘ c) t θ 𝒮.B)
    (∀ i, abelianHeightsDef_36 (algebraMap ℚ S ∘ c) y (rename (Sum.map j id) (mvpolyPolyDef_368 𝓛 i)) = 0 ∨ i ∈ Set.range (ncard_supp_eq_zero_of_lin_indep_lem 𝓛)) ∧
      ∀ i, y (ncard_supp_eq_zero_of_lin_indep_lem 𝓛 i) = t i) →
  ∀ i l, 𝒮.polynomialRingsDef_630 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def IsMvpolyPolyEqZeroPred2 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), CoreArithmeticNs24 a G G' → IsSumLePred28 G → PolynomialRingsNs1234 G →
  ∀ (γ σ K : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K] (s r g : ℕ)
    (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (T : Fin s → K) (h_step_hyp_49074 : K)
    (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ), card σ + r ≤ a → 𝒮.PolynomialRingsNs10 ρ (G g) → 1 ≤ H → (∀ k, ht (c k) ≤ G g * H) →
    AlgebraicIndependent ℚ T → mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T h_step_hyp_49074 𝒮.W = 0 →
    Arithmetic2.V.ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap ℚ K ∘ c) T h_step_hyp_49074 𝒮.W → 𝒮.Regular2 c t ϑ →
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin s → E) (h_step_hyp_47282 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular2 (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 →
      𝒮.IsMvpolyPolySumExistsPred (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 (fun b k => (z b k : E)) →
        IsMvpolyPolyExistsPred246 (G' g) (G' g * (H + |h|)) t ∨ 𝒮.IsMvpolyPolySumExistsPred c t ϑ fun b k => (z b k : ℚ)

end PolynomialRingsNs1376
end Arithmetic2.V.WittSubspaceNs66
