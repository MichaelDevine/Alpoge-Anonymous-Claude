module
public import Proofs.NumberField.NumberFieldMvpolyPolyDefs
public import Proofs.NumberField.NumberFieldDerivationMvpoly3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial NumberField aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst intermediateFieldMvpolyAlgHomDef)
open Fintype (card)

namespace AuxNs4013

def aux_sym_2690 {σ : Type} {r : ℕ} (𝓛 : AuxNs455 σ r) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ

def aux_decl_202 {σ : Type} {r : ℕ} (𝓛 : AuxNs455 σ r) : Fin 𝓛.s ↪ σ ⊕ Fin r :=
  𝓛.e.trans ⟨Sum.inl, Sum.inl_injective⟩

def finsetDef_142 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : AuxNs455 σ r) (x : σ ⊕ Fin r → ℚ) V A,
  𝓛.aux_sym_6738 x V A → mvpolyFinsetAevalDef_14 (Finset.univ.map (aux_decl_202 𝓛)) (fun i => subst 𝓛.c (aux_sym_2690 𝓛 i)) x

def AuxNs1196 : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ) (𝓛 : AuxNs455 σ r) (x : σ ⊕ Fin r → ℚ) V A
  (γ : Type) [Fintype γ] (𝒮 : AuxNs1544 γ 𝓛.s (σ ⊕ Fin r)) (c : γ → ℚ) (j : 𝓛.γ → γ) (ϑ : ℚ), c ∘ j = 𝓛.c →
  𝓛.aux_sym_6738 x V A → 𝒮.AuxNs315 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.aux_sym_271 c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra ℚ S] (t : Fin 𝓛.s → S) (θ : S), mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c) t θ 𝒮.B) →
    let y := fun l => mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c) t θ (𝒮.A l) * Ring.inverse (mvpolyPolyEvalDef_14 (algebraMap ℚ S ∘ c) t θ 𝒮.B)
    (∀ i, aux_sym_636 (algebraMap ℚ S ∘ c) y (rename (Sum.map j id) (aux_sym_2690 𝓛 i)) = 0 ∨ i ∈ Set.range (aux_decl_202 𝓛)) ∧
      ∀ i, y (aux_decl_202 𝓛 i) = t i) →
  ∀ i l, 𝒮.auxDef_7086 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def mvpolyAlgHomCardDef : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), AuxNs57 a G G' → numberFieldSumDef_3 G → AuxNs3634 G →
  ∀ (γ σ K : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] [Field K] [Algebra ℚ K] (s r g : ℕ)
    (𝒮 : AuxNs1544 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (T : Fin s → K) (h_step_43419 : K)
    (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ), card σ + r ≤ a → 𝒮.AuxNs32 ρ (G g) → 1 ≤ H → (∀ k, ht (c k) ≤ G g * H) →
    AlgebraicIndependent ℚ T → mvpolyPolyEvalDef_14 (algebraMap ℚ K ∘ c) T h_step_43419 𝒮.W = 0 →
    aux_sym_5167.V.AuxNs6735.mvpolyPolyCoeffDef (algebraMap ℚ K ∘ c) T h_step_43419 𝒮.W → 𝒮.AuxNs315 c t ϑ →
    ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ) (t₀ : Fin s → E) (h_step_41793 : E) (h : ℝ),
      (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.AuxNs315 (algebraMap ℚ E ∘ c) t₀ h_step_41793 →
      𝒮.aux_decl_392 (algebraMap ℚ E ∘ c) t₀ h_step_41793 (fun b k => (z b k : E)) →
        mvpolyDef_257 (G' g) (G' g * (H + |h|)) t ∨ 𝒮.aux_decl_392 c t ϑ fun b k => (z b k : ℚ)

end AuxNs4013
end aux_sym_5167.V.AuxNs391
