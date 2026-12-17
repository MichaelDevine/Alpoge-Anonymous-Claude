import Proofs.IntermediateField.IntermediateFieldMvpolyPoly169
import Proofs.MvPolynomial.MvpolyPolyMatrix209

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs693
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000

structure aux_sym_11009 {G ι : Type} [Group G] (Γ Δ 𝒦 : Subgroup G) (𝒥 : ℕ → Subgroup G) (δ : ι → G) : Prop where
  inf : Δ ⊓ 𝒦 = Γ
  mem : ∀ i, δ i ∈ 𝒦
  aux_sym_9307 : Antitone 𝒥 ∧ ∀ j, 𝒥 j ≤ 𝒦 ∧ ∀ k ∈ 𝒦, ∀ a ∈ 𝒥 j, k * a * k⁻¹ ∈ 𝒥 j
  aux_sym_1032 : ∀ i, ∀ η ∈ Δ, (∀ j, ∃ a ∈ Γ ⊓ 𝒥 j, δ i * (a * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ
  aux_sym_6009 : ∀ η ∈ Δ, ∀ j, ∃ j', ∀ a ∈ 𝒥 j', η * a * η⁻¹ ∈ 𝒥 j
  fin : ∀ j, ∃ N, 0 < N ∧ ∀ i, δ i ^ N ∈ 𝒥 j
  int : ∀ η ∈ Δ, ∀ η' ∈ Δ, ∀ N, 0 < N → ∃ j, ∀ γ ∈ Γ, ∀ s, s = η' * γ * η → (∀ i, δ i ^ N * s * (δ i ^ N)⁻¹ * s⁻¹ ∈ 𝒥 j) →
    ∀ i (l : ℕ), η * ((δ i ^ l)⁻¹ * s) * η⁻¹ ∈ 𝒦 → s ∈ 𝒦
  aux_sym_7269 : ∀ i N, 0 < N → ∃ η ∈ Δ, η * δ i ^ N * η⁻¹ ∉ 𝒦
def auxDef_10466 : Prop := auxDef_13107 fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ Δ, AuxStruct302 p r x s δ Φ φ → m.AuxNs243 aux_sym_4014 x → aux_sym_7328 m V Δ → m.Γ ≤ Δ →
  (∀ i, ∀ η ∈ Δ, (∃ γ ∈ m.Γ, δ i * (γ * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ m.Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ) → aux_sym_10647 m V Δ x ∨ ∃ i N, 0 < N ∧
    ∀ η a : ℕ → T.G, (∀ k, η k ∈ Δ ∧ a k ∈ m.Γ ∧ η (k + 1) = δ i * (a k * η k) * (δ i)⁻¹) → m.aux_sym_2711 V m.Γ (η N • x) (η 0 • x)
def aux_sym_3200 : Prop := auxDef_13107 fun _ m _ V p _ _ _ _ r _ => m.auxDef_5809 V → ∀ s g Φ φ A y y', aux_sym_8188 p s g Φ r r φ → aux_sym_9982 m m g⁻¹ ≤ p + 1 → AuxNs34 m A → m.aux_sym_9612 V A →
  (∀ a ∈ A, g * a * g⁻¹ ∈ m.Γ → g * a * g⁻¹ ∈ A) → m.AuxNs243 aux_sym_4014 y → m.AuxNs243 aux_sym_4014 y' → m.aux_sym_2711 V A y y' → m.aux_sym_3628 V (s • g • y) →
    m.aux_sym_3628 V (s • g • y') → m.aux_sym_2711 V A (s • g • y) (s • g • y')
def auxDef_4243 : Prop := auxDef_13107 fun _ m _ V p _ _ _ _ r _ => m.auxDef_5809 V → ∀ x s δ Φ φ Δ 𝒦 𝒥, AuxStruct302 p r x s δ Φ φ → m.AuxNs243 aux_sym_4014 x → aux_sym_7328 m V Δ →
  aux_sym_11009 m.Γ Δ 𝒦 𝒥 δ → (∀ i, aux_sym_9982 m m (δ i)⁻¹ ≤ p + 1) → (∀ j, AuxNs34 m (m.Γ ⊓ 𝒥 j) ∧ m.aux_sym_9612 V (m.Γ ⊓ 𝒥 j)) → aux_sym_10647 m V Δ x
def auxDef_144 : Prop := AuxNs1431 fun _ 𝔱 ρ M T o m => aux_sym_298 fun r _ => aux_sym_1633 fun p v => ∀ (δ : Fin T.n → T.G) Δ, AuxStruct114 o (aux_sym_9512 _ r M) Δ →
  (∀ j, AuxNs6498.AuxNs104 v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, aux_sym_11009 m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, AuxNs34 m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ

end aux_sym_6671.AuxNs693
