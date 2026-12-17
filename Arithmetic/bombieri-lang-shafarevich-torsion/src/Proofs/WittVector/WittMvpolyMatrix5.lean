import Proofs.WittVector.WittNumberFieldPlaceDefs3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef aux_sym_8070)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

def submoduleIUnionDef_2 : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → AuxNs232 𝒪 𝓡 𝓕 len

def AuxNs3842 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ) (Q : AuxNs536 K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → wittMvpolyCoeffDef_2 p m ρ θ k Q → wittMvpolyCoeffDef_2 p m ρ θ' k' Q

def primeDef_171 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S] [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : aux_sym_3628 p ι S) (Q : AuxNs536 K (m + 1) ι), aux_sym_6637 p m x 1 Q = shift p m x Q

def AuxNs1417 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs6284 → ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : AuxNs536 K (m + 1) ι) (x : aux_sym_3628 p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ) (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, AuxNs1362 p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : aux_sym_87 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, aux_sym_8248 p I i < d →
    (aux_sym_6637 p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : aux_sym_87 fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, aux_sym_8248 p I i < d →
    (aux_sym_6637 p m x (ν * a) Q).coeff I ∈ 𝔅 * submoduleDef_114 p K (m + 1) w (c * θ : ℕ)

end aux_sym_5167.AuxNs1036
