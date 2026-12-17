import Mathlib
import Proofs.Finset.FinsetCardSum87
import Proofs.Finset.FinsetSumDefs3
import Proofs.General.CardEq3

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

variable {A : Type*} [AddCommGroup A]

private lemma aux_eq_lem_5289 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (h_step_47585 : AddMonoid.End B) (h_step_37554 : AddMonoid.End C) (n : ℕ)
    (hA : auxDef_12612 σA n) (hB : auxDef_12612 h_step_47585 n) (hC : auxDef_12612 h_step_37554 n)
    (f₀ : auxDef_6 σA n →+ auxDef_6 h_step_47585 n) (f₁ : auxDef_6 h_step_47585 n →+ auxDef_6 h_step_37554 n) (f₂ : auxDef_6 h_step_37554 n →+ auxDef_12638 σA n)
    (f₃ : auxDef_12638 σA n →+ auxDef_12638 h_step_47585 n) (f₄ : auxDef_12638 h_step_47585 n →+ auxDef_12638 h_step_37554 n) (f₅ : auxDef_12638 h_step_37554 n →+ auxDef_6 σA n)
    (e₀ : Function.Exact f₀ f₁) (e₁ : Function.Exact f₁ f₂) (e₂ : Function.Exact f₂ f₃)
    (e₃ : Function.Exact f₃ f₄) (e₄ : Function.Exact f₄ f₅) (e₅ : Function.Exact f₅ f₀) :
    cardDef_7 h_step_47585 n = cardDef_7 σA n * cardDef_7 h_step_37554 n := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2; have := hC.1; have := hC.2
  have key := card_eq_lem_65 f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅
  have p1 : (0 : ℚ) < Nat.card (auxDef_12638 σA n) := by exact_mod_cast Nat.card_pos
  have p2 : (0 : ℚ) < Nat.card (auxDef_12638 h_step_47585 n) := by exact_mod_cast Nat.card_pos
  have aux_sym_838 : (0 : ℚ) < Nat.card (auxDef_12638 h_step_37554 n) := by exact_mod_cast Nat.card_pos
  have h_step_16174 : (Nat.card (auxDef_6 σA n) : ℚ) * Nat.card (auxDef_6 h_step_37554 n) * Nat.card (auxDef_12638 h_step_47585 n) =
      (Nat.card (auxDef_6 h_step_47585 n) : ℚ) * Nat.card (auxDef_12638 σA n) * Nat.card (auxDef_12638 h_step_37554 n) := by
    exact_mod_cast key
  unfold cardDef_7
  rw [div_mul_div_comm, div_eq_div_iff p2.ne' (mul_pos p1 aux_sym_838).ne']
  linear_combination -h_step_16174

theorem aux_eq_lem_7582 {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (h_step_47585 : AddMonoid.End B) (h_step_37554 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = h_step_47585 (f a)) (h_step_27942 : ∀ b, g (h_step_47585 b) = h_step_37554 (g b))
    (hA : σA ^ n = 1) (hB : h_step_47585 ^ n = 1) (hC : h_step_37554 ^ n = 1) :
    (auxDef_12612 σA n → auxDef_12612 h_step_37554 n → auxDef_12612 h_step_47585 n ∧ cardDef_7 h_step_47585 n = cardDef_7 σA n * cardDef_7 h_step_37554 n) ∧
    (auxDef_12612 σA n → auxDef_12612 h_step_47585 n → auxDef_12612 h_step_37554 n ∧ cardDef_7 h_step_47585 n = cardDef_7 σA n * cardDef_7 h_step_37554 n) ∧
    (auxDef_12612 h_step_47585 n → auxDef_12612 h_step_37554 n → auxDef_12612 σA n ∧ cardDef_7 h_step_47585 n = cardDef_7 σA n * cardDef_7 h_step_37554 n) := by
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    aux_exists_lem_140 σA h_step_47585 h_step_37554 n f g hf hg hfg hfσ h_step_27942 hA hB hC
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have := a.1; have := a.2; have := c.1; have := c.2
    have hb : auxDef_12612 h_step_47585 n := ⟨aux_lem_30263 f₀ f₁ e₀, aux_lem_30263 f₃ f₄ e₃⟩
    exact ⟨hb, aux_eq_lem_5289 σA h_step_47585 h_step_37554 n a hb c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := a.1; have := a.2; have := b.1; have := b.2
    have hc : auxDef_12612 h_step_37554 n := ⟨aux_lem_30263 f₁ f₂ e₁, aux_lem_30263 f₄ f₅ e₄⟩
    exact ⟨hc, aux_eq_lem_5289 σA h_step_47585 h_step_37554 n a b hc f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := b.1; have := b.2; have := c.1; have := c.2
    have ha : auxDef_12612 σA n := ⟨aux_lem_30263 f₅ f₀ e₅, aux_lem_30263 f₂ f₃ e₂⟩
    exact ⟨ha, aux_eq_lem_5289 σA h_step_47585 h_step_37554 n ha b c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩

end AuxNs3193

end AuxNs3766

end AuxNs288
