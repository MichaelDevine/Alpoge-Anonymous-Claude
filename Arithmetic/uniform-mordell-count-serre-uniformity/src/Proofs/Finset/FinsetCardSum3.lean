module

public import Proofs.Finset.FinsetCardOptionLe

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1185

def auxDef_234 {T : ℕ} {Q : Type} [Fintype Q] (S : zmodDef T × Q → F) (g : zmodDef T) : ℕ := wt fun q => S (g, q)

lemma sum_eq_lem_447 {T : ℕ} {Q : Type} [Fintype Q] (S : zmodDef T × Q → F) : ∑ g, auxDef_234 S g = wt S := by
  simp only [auxDef_234, wt, card_filter, Fintype.sum_prod_type]

lemma aux_sym_1709 (T : ℕ) : ∃ (T₁ T₂ : ℕ) (ι₁ : zmodDef T₁ → zmodDef T) (ι₂ : zmodDef T₂ → zmodDef T), T₁ ≤ T / 2 + 1 ∧
    T₂ ≤ T / 2 + 1 ∧ T₁ + T₂ = T ∧ ∀ (n : zmodDef T → ℕ) (g : zmodDef T), ∑ e, ∑ d, n (g - ι₂ e - ι₁ d) = ∑ g, n g := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ : ∃ T₁ T₂, T₁ ≤ T / 2 + 1 ∧ T₂ ≤ T / 2 + 1 ∧ T = T₁ + T₂ :=
    ⟨T / 2, T - T / 2, by omega, by omega, by omega⟩
  refine ⟨T₁, T₂, (Fin.append · 0), Fin.append 0, h₁, h₂, rfl, fun n g => ?_⟩
  rw [sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Fin.appendEquiv T₁ T₂).trans (Equiv.subLeft g)) _ _ fun p =>
    congrArg n (funext fun i => ?_)
  induction i using Fin.addCases <;> simp [Fin.appendEquiv]

variable [Val]

theorem aux_sym_8607 : ∃ c, 0 < c ∧ ∀ (T : ℕ) (Q Kv : Type) [Fintype Q] [Fintype Kv] (t : ℕ) (ι : zmodDef t → zmodDef T)
    (j a k : ℕ), card Q ≤ 2 ^ j * a → 2 ^ j * a ≤ 2 ^ k → 2 ^ t ≤ a →
    ∃ (Q' : Type) (_ : Fintype Q') (G : (zmodDef T × Q → F) → Prop) (ν : (zmodDef T × Q → F) → zmodDef T × Q → zmodDef T × Q'),
      card Q' ≤ c * (j + 1) * (2 ^ j * a) ∧ (∀ S, G S) ∧
      AuxNs2296 (c * (j + 1) ^ 2 * (2 ^ j * a) * (card Kv + k + j + 1)) Kv G ν ∧
      ∀ S g, 2 ^ t * auxDef_234 (aux_sym_864 S (ν S) S) g ≤ c * (j + 1) * (2 * ∑ d, auxDef_234 S (g - ι d) + 2 ^ t * a) := by
  obtain ⟨c, c0, hc⟩ := aux_sym_10485
  refine ⟨c, c0, fun T Q Kv _ _ t ι j a k hQ hk ht => ?_⟩
  have aux_sym_1771 : card (zmodDef t) = 2 ^ t := by simp
  obtain ⟨P, _, ν, col, hP, mv, aux_sym_4293⟩ := hc Q Kv (zmodDef t) j a k hQ hk (aux_sym_1771 ▸ ht)
  have cm := mv.shift fun p => ι (col p)
  refine ⟨P, inferInstance, _, _, hP, fun _ _ => trivial, cm, fun S g => ?_⟩
  refine (Nat.mul_le_mul_left _ (aux_lem_17546 col ι (cm.1 S fun _ => trivial) g)).trans ?_
  rw [mul_sum, ← aux_sym_1771]
  refine (sum_le_sum fun d _ => aux_sym_4293 (fun q => S (g - ι d, q)) d).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
  rfl

omit [Val] in
lemma le_of_sum_lem_37 {T T₁ T₂ b a a' w : ℕ} {ι₁ : zmodDef T₁ → zmodDef T} {ι₂ : zmodDef T₂ → zmodDef T} (hT : T₁ + T₂ = T)
    {n₀ n₁ n₂ : zmodDef T → ℕ} (g : zmodDef T) (hs : ∑ e, ∑ d, n₀ (g - ι₂ e - ι₁ d) = w) (hw : w ≤ 2 * a' * 2 ^ T)
    (ha : a ≤ a') (h₁ : ∀ g, 2 ^ T₁ * n₁ g ≤ b * (2 * ∑ d, n₀ (g - ι₁ d) + 2 ^ T₁ * a))
    (h₂ : 2 ^ T₂ * n₂ g ≤ b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) : n₂ g ≤ 11 * b ^ 2 * a' := by
  have e : 2 ^ T = 2 ^ T₁ * 2 ^ T₂ := by rw [← pow_add, hT]
  have h : 2 ^ T₁ * ∑ e, n₁ (g - ι₂ e) ≤ b * (5 * a' * 2 ^ T) := by
    rw [mul_sum]
    refine (sum_le_sum fun e _ => h₁ (g - ι₂ e)).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hs, sum_const, card_univ, smul_eq_mul]
    have : card (zmodDef T₂) * (2 ^ T₁ * a) ≤ a' * 2 ^ T := by
      rw [e, show card (zmodDef T₂) = 2 ^ T₂ by simp]
      exact (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ ha)
    exact Nat.mul_le_mul_left _ (by linarith)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos T)
  calc 2 ^ T * n₂ g = 2 ^ T₁ * (2 ^ T₂ * n₂ g) := by rw [e, mul_assoc]
    _ ≤ 2 ^ T₁ * (b * (2 * ∑ e, n₁ (g - ι₂ e) + 2 ^ T₂ * (b * a))) := Nat.mul_le_mul_left _ h₂
    _ = b * (2 * (2 ^ T₁ * ∑ e, n₁ (g - ι₂ e)) + 2 ^ T * (b * a)) := by rw [e]; ring
    _ ≤ b * (2 * (b * (5 * a' * 2 ^ T)) + 2 ^ T * (b * a')) := by gcongr
    _ = _ := by ring

end AuxNs1185
end
end aux_sym_4249.AuxNs385
