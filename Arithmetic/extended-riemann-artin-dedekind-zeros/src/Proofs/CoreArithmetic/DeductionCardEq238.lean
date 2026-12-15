import Mathlib
import Proofs.CoreArithmetic.DeductionSum608

namespace Deduction

namespace ArtinGaloisNs1706

namespace CoreArithmeticNs1882

variable {A : Type*} [AddCommGroup A]

private lemma card_eq_lem_238 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

private lemma core_arithmetic_eq_lem_5506 {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    g.ker = f.range := by
  ext y
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range, h y, Set.mem_range]

theorem core_arithmetic_prop_lem_1318 {G₀ G₁ G₂ G₃ h_step_hyp_58272 h_step_hyp_44346 : Type*} [AddCommGroup G₀] [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup G₃] [AddCommGroup h_step_hyp_58272] [AddCommGroup h_step_hyp_44346]
    [Finite G₀] [Finite G₁] [Finite G₂] [Finite G₃] [Finite h_step_hyp_58272] [Finite h_step_hyp_44346]
    (f₀ : G₀ →+ G₁) (f₁ : G₁ →+ G₂) (f₂ : G₂ →+ G₃) (f₃ : G₃ →+ h_step_hyp_58272) (f₄ : h_step_hyp_58272 →+ h_step_hyp_44346)
    (f₅ : h_step_hyp_44346 →+ G₀) (h₀ : Function.Exact f₀ f₁) (h₁ : Function.Exact f₁ f₂)
    (h₂ : Function.Exact f₂ f₃) (h₃ : Function.Exact f₃ f₄) (h₄ : Function.Exact f₄ f₅)
    (h₅ : Function.Exact f₅ f₀) :
    Nat.card G₀ * Nat.card G₂ * Nat.card h_step_hyp_58272 = Nat.card G₁ * Nat.card G₃ * Nat.card h_step_hyp_44346 := by
  rw [card_eq_lem_238 f₀, card_eq_lem_238 f₁,
    card_eq_lem_238 f₂, card_eq_lem_238 f₃,
    card_eq_lem_238 f₄, card_eq_lem_238 f₅,
    core_arithmetic_eq_lem_5506 f₅ f₀ h₅, core_arithmetic_eq_lem_5506 f₀ f₁ h₀,
    core_arithmetic_eq_lem_5506 f₁ f₂ h₁, core_arithmetic_eq_lem_5506 f₂ f₃ h₂,
    core_arithmetic_eq_lem_5506 f₃ f₄ h₃, core_arithmetic_eq_lem_5506 f₄ f₅ h₄]
  ring

theorem core_arithmetic_finite_lem_12 {G₀ G₁ G₂ : Type*} [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₀] [Finite G₂] (f : G₀ →+ G₁) (g : G₁ →+ G₂) (h : Function.Exact f g) :
    Finite G₁ := by
  have : Finite f.range := Finite.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have h1 : Nat.card g.ker ≠ 0 := by
    rw [core_arithmetic_eq_lem_5506 f g h]
    exact Nat.card_pos.ne'
  have h2 : Nat.card g.range ≠ 0 := Nat.card_pos.ne'
  apply Nat.finite_of_card_ne_zero
  rw [card_eq_lem_238 g]
  exact mul_ne_zero h1 h2

end CoreArithmeticNs1882

end ArtinGaloisNs1706

end Deduction
