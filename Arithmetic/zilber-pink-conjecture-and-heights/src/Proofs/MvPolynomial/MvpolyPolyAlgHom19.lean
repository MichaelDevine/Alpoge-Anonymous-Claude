module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
open MvPolynomial aux_sym_4157 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs391
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def mvpolyPolyAlgHomDef_18 : Prop := ∀ (γ : Type) [Fintype γ] (s g : ℕ) (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (c : γ → ℚ) (H : ℝ) (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K) (t : Fin s → ℚ) (ϑ : ℚ),
  card γ ≤ g → W.Monic → AuxNs4315 g W → AuxNs4315 g f → 1 ≤ H → (∀ k, ht (c k) ≤ H) →
  AlgebraicIndependent ℚ T → mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T Θ W = 0 → AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ K ∘ c) T Θ W →
  mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T Θ f ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ W = 0 →
    mvpolyDef_257 (G g) (G g * H) t ∨ mvpolyPolyEvalDef_14 c t ϑ f ≠ 0

def AuxNs3566 : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ)
  (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ)
  (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K), card σ + r ≤ a → 𝒮.AuxNs32 ρ g → 1 ≤ H →
  (∀ k, ht (c k) ≤ H) → 𝒮.AuxNs315 c t ϑ → AlgebraicIndependent ℚ T → mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T Θ 𝒮.W = 0 →
  AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ K ∘ c) T Θ 𝒮.W → ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ)
    (t₀ : Fin s → E) (h_step_41793 : E) (h : ℝ), (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.AuxNs315 (algebraMap ℚ E ∘ c) t₀ h_step_41793 →
    𝒮.aux_decl_392 (algebraMap ℚ E ∘ c) t₀ h_step_41793 (fun b k => (z b k : E)) →
      mvpolyDef_257 (G g) (G g * (H + |h|)) t ∨ 𝒮.aux_decl_392 c t ϑ fun b k => (z b k : ℚ)

def auxDef_831 : Prop := ∀ a G, AuxNs6762 a G → AuxNs3634 G → numberFieldSumDef_3 G → mvpolyPolyAlgHomDef_18 G^[3]
def auxDef_4094 : Prop := ∀ a G, AuxNs6762 a G → mvpolyPolyAlgHomDef_18 G^[3] → AuxNs3566 a G^[6]

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285
