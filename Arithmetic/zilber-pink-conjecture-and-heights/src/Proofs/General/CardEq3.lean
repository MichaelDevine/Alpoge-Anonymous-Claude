import Mathlib
import Proofs.Finset.FinsetCardSum87

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

variable {A : Type*} [AddCommGroup A]

private lemma card_eq_lem_64 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

private lemma aux_eq_lem_3658 {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    g.ker = f.range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, h y, Set.mem_range]

theorem card_eq_lem_65 {G₀ G₁ G₂ G₃ h_step_51571 h_step_39182 : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃] [AddCommGroup h_step_51571] [AddCommGroup h_step_39182]
    [Finite G₀] [Finite G₁] [Finite G₂] [Finite G₃] [Finite h_step_51571] [Finite h_step_39182]
    (f₀ : G₀ →+ G₁) (f₁ : G₁ →+ G₂) (f₂ : G₂ →+ G₃) (f₃ : G₃ →+ h_step_51571) (f₄ : h_step_51571 →+ h_step_39182)
    (f₅ : h_step_39182 →+ G₀) (h₀ : Function.Exact f₀ f₁) (h₁ : Function.Exact f₁ f₂)
    (h₂ : Function.Exact f₂ f₃) (h₃ : Function.Exact f₃ f₄) (h₄ : Function.Exact f₄ f₅)
    (h₅ : Function.Exact f₅ f₀) :
    Nat.card G₀ * Nat.card G₂ * Nat.card h_step_51571 = Nat.card G₁ * Nat.card G₃ * Nat.card h_step_39182 := by
  rw [card_eq_lem_64 f₀, card_eq_lem_64 f₁,
    card_eq_lem_64 f₂, card_eq_lem_64 f₃,
    card_eq_lem_64 f₄, card_eq_lem_64 f₅,
    aux_eq_lem_3658 f₅ f₀ h₅, aux_eq_lem_3658 f₀ f₁ h₀,
    aux_eq_lem_3658 f₁ f₂ h₁, aux_eq_lem_3658 f₂ f₃ h₂,
    aux_eq_lem_3658 f₃ f₄ h₃, aux_eq_lem_3658 f₄ f₅ h₄]
  ring

theorem aux_lem_30263 {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₀] [Finite G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    Finite G₁ := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have h1 : Nat.card g.ker ≠ 0 := by
    rw [aux_eq_lem_3658 f g h]
    exact Nat.card_pos.ne'
  have h2 : Nat.card g.range ≠ 0 := Nat.card_pos.ne'
  apply Nat.finite_of_card_ne_zero
  rw [card_eq_lem_64 g]
  exact mul_ne_zero h1 h2

end AuxNs3193

end AuxNs3766

end AuxNs288
