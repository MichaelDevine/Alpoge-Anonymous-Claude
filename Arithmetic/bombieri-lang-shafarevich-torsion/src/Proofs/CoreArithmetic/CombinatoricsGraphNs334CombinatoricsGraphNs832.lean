import Proofs.AbelianHeights.CombinatoricsGraphNs334Sum510

namespace CombinatoricsGraphNs334

inductive CombinatoricsGraphNs832 {α β : Type} (k : ℕ) : ℕ → ((α → ℂ) → (β → ℂ) → ℂ) → Prop
  | one : CombinatoricsGraphNs832 k 0 fun _ _ => 1
  | left (a : α) : CombinatoricsGraphNs832 k 1 fun x _ => x a
  | right (b : β) : CombinatoricsGraphNs832 k k fun _ z => z b
  | mul {m n : ℕ} {F G : (α → ℂ) → (β → ℂ) → ℂ} :
      CombinatoricsGraphNs832 k m F → CombinatoricsGraphNs832 k n G → CombinatoricsGraphNs832 k (m + n) fun x z => F x z * G x z

structure AbelianHeightsNs104 (σ α β S : Type) [Fintype σ] [Fintype α] [Fintype β] (k : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  null : S → (σ → ℂ) → α → ℂ
  form : S → (σ → ℂ) → β → ℂ
  size : (σ → ℂ) → ℝ
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  val_fld_4358 : reduced ⊆ domain
  abelian_heights_mem_lem_42 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  abs_exists_lem_484 : ∀ s a, ∃ B, CombinatoricsGraphNs868 domain B fun ξ => null s ξ a
  card_abs_exists_lem_10 : ∀ s b, ∃ B, CombinatoricsGraphNs868 domain B fun ξ => form s ξ b
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ val_fld_48 ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' val_fld_48 ∧
    form s ξ = c ^ k • form s' val_fld_48
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ val_fld_48 ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' val_fld_48 ∧
    form s ξ = c ^ k • form s' val_fld_48
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖null s ξ a‖ ≤ C) ∧ ∀ b, ‖form s ξ b‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, ∃ a, 1 / 2 ≤ ‖null s ξ a‖
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ K ⊆ domain ∧ ∀ ξ ∈ reduced, size ξ ≤ r → ξ ∈ K
  prop_fld_526 : ∀ s, ∀ ξ ∈ reduced, ∀ (c : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => null s (ξ + t • v) a) (c * null s ξ a) 0) → v = 0

namespace AbelianHeightsNs104

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] {k : ℕ} (X : AbelianHeightsNs104 σ α β S k)

def IsExpNormExistsPred4 {γ : Type} (χ : γ → α) (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s, ∀ ξ ∈ X.reduced, ∃ c, ‖X.null s ξ (χ c)‖ ≤ C * Real.exp (-(t * X.size ξ))

def ConvexMeasureConeNs24 {κ : Type} (G : κ → (α → ℂ) → (β → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced, ∃ j, c * Real.exp (-(r * X.size ξ)) ≤ ‖G j (X.null s ξ) (X.form s ξ)‖

end AbelianHeightsNs104

end CombinatoricsGraphNs334
