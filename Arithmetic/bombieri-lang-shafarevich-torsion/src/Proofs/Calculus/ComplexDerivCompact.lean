import Proofs.NumberField.NumberFieldMvpolyFinrank17

namespace AuxNs2315

inductive AuxNs5304 {α β : Type} (k : ℕ) : ℕ → ((α → ℂ) → (β → ℂ) → ℂ) → Prop
  | one : AuxNs5304 k 0 fun _ _ => 1
  | left (a : α) : AuxNs5304 k 1 fun x _ => x a
  | right (b : β) : AuxNs5304 k k fun _ z => z b
  | mul {m n : ℕ} {F G : (α → ℂ) → (β → ℂ) → ℂ} :
      AuxNs5304 k m F → AuxNs5304 k n G → AuxNs5304 k (m + n) fun x z => F x z * G x z

structure AuxNs1350 (σ α β S : Type) [Fintype σ] [Fintype α] [Fintype β] (k : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  null : S → (σ → ℂ) → α → ℂ
  form : S → (σ → ℂ) → β → ℂ
  size : (σ → ℂ) → ℝ
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  fld_1919 : reduced ⊆ domain
  aux_sym_3319 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  aux_sym_9383 : ∀ s a, ∃ B, AuxNs5558 domain B fun ξ => null s ξ a
  aux_sym_4736 : ∀ s b, ∃ B, AuxNs5558 domain B fun ξ => form s ξ b
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ aux_sym_444 ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' aux_sym_444 ∧
    form s ξ = c ^ k • form s' aux_sym_444
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ aux_sym_444 ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' aux_sym_444 ∧
    form s ξ = c ^ k • form s' aux_sym_444
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖null s ξ a‖ ≤ C) ∧ ∀ b, ‖form s ξ b‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, ∃ a, 1 / 2 ≤ ‖null s ξ a‖
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ K ⊆ domain ∧ ∀ ξ ∈ reduced, size ξ ≤ r → ξ ∈ K
  complex_fld_3 : ∀ s, ∀ ξ ∈ reduced, ∀ (c : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => null s (ξ + t • v) a) (c * null s ξ a) 0) → v = 0

namespace AuxNs1350

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] {k : ℕ} (X : AuxNs1350 σ α β S k)

def auxDef_2499 {γ : Type} (χ : γ → α) (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s, ∀ ξ ∈ X.reduced, ∃ c, ‖X.null s ξ (χ c)‖ ≤ C * Real.exp (-(t * X.size ξ))

def AuxNs6177 {κ : Type} (G : κ → (α → ℂ) → (β → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced, ∃ j, c * Real.exp (-(r * X.size ξ)) ≤ ‖G j (X.null s ξ) (X.form s ξ)‖

end AuxNs1350

end AuxNs2315
