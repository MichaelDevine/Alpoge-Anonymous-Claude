import Proofs.AbelianHeights.CombinatoricsGraphNs334Sum510

namespace CombinatoricsGraphNs334

structure CombinatoricsGraphNs742 (σ α β γ S : Type) [Fintype σ] [Fintype α] [Fintype β] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → ℂ
  denominator : σ →₀ ℕ
  matrix_linear_le_of_mvpoly_poly_lem_2 : γ → α
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  val_fld_4358 : reduced ⊆ domain
  abelian_heights_mem_lem_42 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  prop_fld_250 : ∀ s a, ∃ B, CombinatoricsGraphNs868 domain B fun ξ => base s ξ a
  prop_fld_386 : ∀ s b, ∃ B, CombinatoricsGraphNs868 domain B fun ξ => sumDef_510 denominator ξ * fibre s ξ b
  card_abs_exists_lem_10 : ∀ s, ∃ B, CombinatoricsGraphNs868 domain B fun ξ => sumDef_510 denominator ξ ^ m * form s ξ
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ val_fld_48 ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' val_fld_48 ∧
    fibre s ξ = d • fibre s' val_fld_48 ∧ form s ξ = c ^ k * d ^ m * form s' val_fld_48
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ val_fld_48 ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' val_fld_48 ∧
    fibre s ξ = d • fibre s' val_fld_48 ∧ form s ξ = c ^ k * d ^ m * form s' val_fld_48
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ‖form s ξ‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ domain ∧
    ∀ s, ∀ ξ ∈ reduced, (∀ c, δ ≤ ‖base s ξ (matrix_linear_le_of_mvpoly_poly_lem_2 c)‖) → ξ ∈ K
  matrix_linear_ne_zero_lem_518 : ∃ s, ∃ ξ ∈ domain, ∀ c, base s ξ (matrix_linear_le_of_mvpoly_poly_lem_2 c) ≠ 0
  prop_fld_526 : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

noncomputable def CombinatoricsGraphNs742.coreArithmeticDef_2934 {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] {k m : ℕ}
    (X : CombinatoricsGraphNs742 σ α β γ S k m) (K L e : ℕ) (s : S) (ξ : σ → ℂ) (o : Option ((Fin K → α) × (Fin L → β))) : ℂ :=
  sumDef_510 X.denominator ξ ^ L *
    o.elim (X.form s ξ ^ e) fun u => (∏ i, X.base s ξ (u.1 i)) * ∏ i, X.fibre s ξ (u.2 i)

end CombinatoricsGraphNs334
