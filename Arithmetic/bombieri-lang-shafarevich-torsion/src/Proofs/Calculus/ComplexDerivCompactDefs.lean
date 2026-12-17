import Proofs.NumberField.NumberFieldMvpolyFinrank17

namespace AuxNs2315

structure AuxNs4684 (σ α β γ S : Type) [Fintype σ] [Fintype α] [Fintype β] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → ℂ
  denominator : σ →₀ ℕ
  aux_sym_554 : γ → α
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  fld_1919 : reduced ⊆ domain
  aux_sym_3319 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  fld_326 : ∀ s a, ∃ B, AuxNs5558 domain B fun ξ => base s ξ a
  fld_516 : ∀ s b, ∃ B, AuxNs5558 domain B fun ξ => auxDef_10911 denominator ξ * fibre s ξ b
  aux_sym_4736 : ∀ s, ∃ B, AuxNs5558 domain B fun ξ => auxDef_10911 denominator ξ ^ m * form s ξ
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ aux_sym_444 ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' aux_sym_444 ∧
    fibre s ξ = d • fibre s' aux_sym_444 ∧ form s ξ = c ^ k * d ^ m * form s' aux_sym_444
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ aux_sym_444 ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' aux_sym_444 ∧
    fibre s ξ = d • fibre s' aux_sym_444 ∧ form s ξ = c ^ k * d ^ m * form s' aux_sym_444
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ‖form s ξ‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ domain ∧
    ∀ s, ∀ ξ ∈ reduced, (∀ c, δ ≤ ‖base s ξ (aux_sym_554 c)‖) → ξ ∈ K
  aux_sym_6719 : ∃ s, ∃ ξ ∈ domain, ∀ c, base s ξ (aux_sym_554 c) ≠ 0
  complex_fld_3 : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

noncomputable def AuxNs4684.aux_sym_10970 {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] {k m : ℕ}
    (X : AuxNs4684 σ α β γ S k m) (K L e : ℕ) (s : S) (ξ : σ → ℂ) (o : Option ((Fin K → α) × (Fin L → β))) : ℂ :=
  auxDef_10911 X.denominator ξ ^ L *
    o.elim (X.form s ξ ^ e) fun u => (∏ i, X.base s ξ (u.1 i)) * ∏ i, X.fibre s ξ (u.2 i)

end AuxNs2315
