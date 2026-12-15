import Mathlib
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.CoreArithmetic.DeductionCoreArithmeticNs104
import Proofs.CoreArithmetic.DeductionCardEq238

namespace Deduction

namespace ArtinGaloisNs1706

namespace CoreArithmeticNs1882

variable {A : Type*} [AddCommGroup A]

private lemma core_arithmetic_prop_lem_1248 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (h_step_hyp_53762 : AddMonoid.End B) (h_step_hyp_42540 : AddMonoid.End C) (n : ℕ)
    (hA : IsCoreArithmeticEqPred2728 σA n) (hB : IsCoreArithmeticEqPred2728 h_step_hyp_53762 n) (hC : IsCoreArithmeticEqPred2728 h_step_hyp_42540 n)
    (f₀ : CardStruct σA n →+ CardStruct h_step_hyp_53762 n) (f₁ : CardStruct h_step_hyp_53762 n →+ CardStruct h_step_hyp_42540 n) (f₂ : CardStruct h_step_hyp_42540 n →+ CoreArithmeticStruct458 σA n)
    (f₃ : CoreArithmeticStruct458 σA n →+ CoreArithmeticStruct458 h_step_hyp_53762 n) (f₄ : CoreArithmeticStruct458 h_step_hyp_53762 n →+ CoreArithmeticStruct458 h_step_hyp_42540 n) (f₅ : CoreArithmeticStruct458 h_step_hyp_42540 n →+ CardStruct σA n)
    (e₀ : Function.Exact f₀ f₁) (e₁ : Function.Exact f₁ f₂) (e₂ : Function.Exact f₂ f₃)
    (e₃ : Function.Exact f₃ f₄) (e₄ : Function.Exact f₄ f₅) (e₅ : Function.Exact f₅ f₀) :
    cardDef_8 h_step_hyp_53762 n = cardDef_8 σA n * cardDef_8 h_step_hyp_42540 n := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2; have := hC.1; have := hC.2
  have key := core_arithmetic_prop_lem_1318 f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅
  have p1 : (0 : ℚ) < Nat.card (CoreArithmeticStruct458 σA n) := by exact_mod_cast Nat.card_pos
  have p2 : (0 : ℚ) < Nat.card (CoreArithmeticStruct458 h_step_hyp_53762 n) := by exact_mod_cast Nat.card_pos
  have core_arithmetic_ne_zero_lem_70 : (0 : ℚ) < Nat.card (CoreArithmeticStruct458 h_step_hyp_42540 n) := by exact_mod_cast Nat.card_pos
  have h_card_hyp_44 : (Nat.card (CardStruct σA n) : ℚ) * Nat.card (CardStruct h_step_hyp_42540 n) * Nat.card (CoreArithmeticStruct458 h_step_hyp_53762 n) =
      (Nat.card (CardStruct h_step_hyp_53762 n) : ℚ) * Nat.card (CoreArithmeticStruct458 σA n) * Nat.card (CoreArithmeticStruct458 h_step_hyp_42540 n) := by
    exact_mod_cast key
  unfold cardDef_8
  rw [div_mul_div_comm, div_eq_div_iff p2.ne' (mul_pos p1 core_arithmetic_ne_zero_lem_70).ne']
  linear_combination -h_card_hyp_44

theorem core_arithmetic_prop_of_inj_surj_lem {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (h_step_hyp_53762 : AddMonoid.End B) (h_step_hyp_42540 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = h_step_hyp_53762 (f a)) (h_step_hyp_31686 : ∀ b, g (h_step_hyp_53762 b) = h_step_hyp_42540 (g b))
    (hA : σA ^ n = 1) (hB : h_step_hyp_53762 ^ n = 1) (hC : h_step_hyp_42540 ^ n = 1) :
    (IsCoreArithmeticEqPred2728 σA n → IsCoreArithmeticEqPred2728 h_step_hyp_42540 n → IsCoreArithmeticEqPred2728 h_step_hyp_53762 n ∧ cardDef_8 h_step_hyp_53762 n = cardDef_8 σA n * cardDef_8 h_step_hyp_42540 n) ∧
    (IsCoreArithmeticEqPred2728 σA n → IsCoreArithmeticEqPred2728 h_step_hyp_53762 n → IsCoreArithmeticEqPred2728 h_step_hyp_42540 n ∧ cardDef_8 h_step_hyp_53762 n = cardDef_8 σA n * cardDef_8 h_step_hyp_42540 n) ∧
    (IsCoreArithmeticEqPred2728 h_step_hyp_53762 n → IsCoreArithmeticEqPred2728 h_step_hyp_42540 n → IsCoreArithmeticEqPred2728 σA n ∧ cardDef_8 h_step_hyp_53762 n = cardDef_8 σA n * cardDef_8 h_step_hyp_42540 n) := by
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    core_arithmetic_exists_of_inj_surj_lem σA h_step_hyp_53762 h_step_hyp_42540 n f g hf hg hfg hfσ h_step_hyp_31686 hA hB hC
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have := a.1; have := a.2; have := c.1; have := c.2
    have hb : IsCoreArithmeticEqPred2728 h_step_hyp_53762 n := ⟨core_arithmetic_finite_lem_12 f₀ f₁ e₀, core_arithmetic_finite_lem_12 f₃ f₄ e₃⟩
    exact ⟨hb, core_arithmetic_prop_lem_1248 σA h_step_hyp_53762 h_step_hyp_42540 n a hb c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := a.1; have := a.2; have := b.1; have := b.2
    have hc : IsCoreArithmeticEqPred2728 h_step_hyp_42540 n := ⟨core_arithmetic_finite_lem_12 f₁ f₂ e₁, core_arithmetic_finite_lem_12 f₄ f₅ e₄⟩
    exact ⟨hc, core_arithmetic_prop_lem_1248 σA h_step_hyp_53762 h_step_hyp_42540 n a b hc f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := b.1; have := b.2; have := c.1; have := c.2
    have ha : IsCoreArithmeticEqPred2728 σA n := ⟨core_arithmetic_finite_lem_12 f₅ f₀ e₅, core_arithmetic_finite_lem_12 f₂ f₃ e₂⟩
    exact ⟨ha, core_arithmetic_prop_lem_1248 σA h_step_hyp_53762 h_step_hyp_42540 n ha b c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩

end CoreArithmeticNs1882

end ArtinGaloisNs1706

end Deduction
