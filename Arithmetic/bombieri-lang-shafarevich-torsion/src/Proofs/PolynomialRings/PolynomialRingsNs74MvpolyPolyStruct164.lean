module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
open MvPolynomial AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def MvpolyPolyStruct164 : Prop := ∀ (γ : Type) [Fintype γ] (s g : ℕ) (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (c : γ → ℚ) (H : ℝ) (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K) (t : Fin s → ℚ) (ϑ : ℚ),
  card γ ≤ g → W.Monic → PolynomialRingsNs1488 g W → PolynomialRingsNs1488 g f → 1 ≤ H → (∀ k, ht (c k) ≤ H) →
  AlgebraicIndependent ℚ T → mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T Θ W = 0 → ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap ℚ K ∘ c) T Θ W →
  mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T Θ f ≠ 0 → mvpolyPolyDef_1352 c t ϑ W = 0 →
    IsMvpolyPolyExistsPred246 (G g) (G g * H) t ∨ mvpolyPolyDef_1352 c t ϑ f ≠ 0

def MatrixLinearNs1430 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ)
  (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ)
  (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K), card σ + r ≤ a → 𝒮.PolynomialRingsNs10 ρ g → 1 ≤ H →
  (∀ k, ht (c k) ≤ H) → 𝒮.Regular2 c t ϑ → AlgebraicIndependent ℚ T → mvpolyPolyDef_1352 (algebraMap ℚ K ∘ c) T Θ 𝒮.W = 0 →
  ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap ℚ K ∘ c) T Θ 𝒮.W → ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ)
    (t₀ : Fin s → E) (h_step_hyp_47282 : E) (h : ℝ), (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular2 (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 →
    𝒮.IsMvpolyPolySumExistsPred (algebraMap ℚ E ∘ c) t₀ h_step_hyp_47282 (fun b k => (z b k : E)) →
      IsMvpolyPolyExistsPred246 (G g) (G g * (H + |h|)) t ∨ 𝒮.IsMvpolyPolySumExistsPred c t ϑ fun b k => (z b k : ℚ)

def IsPolynomialRingsEqPred46 : Prop := ∀ a G, WittSubspaceNs1180 a G → PolynomialRingsNs1234 G → IsSumLePred28 G → MvpolyPolyStruct164 G^[3]
def IsPolynomialRingsEqPred426 : Prop := ∀ a G, WittSubspaceNs1180 a G → MvpolyPolyStruct164 G^[3] → MatrixLinearNs1430 a G^[6]

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74
