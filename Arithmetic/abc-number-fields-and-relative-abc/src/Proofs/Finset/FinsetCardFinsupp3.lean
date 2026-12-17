module

public import Proofs.Finset.FinsetCardSumLe7
import Proofs.Finset.FinsetCardProd3
import Proofs.Finset.FinsetCardFinsuppLe2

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

@[reducible] def Val.aux_sym_7837 (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (aux_sym_8261 (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem of_card_lem_16 {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (zmodDef T → ι → F) → aux_sym_7418} (hV : V.AuxNs149 D 0 r)
    (h1 : card V.aux_sym_2849 * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @aux_sym_4497 V _ _ _ s α Φ) :
    @aux_sym_4497 (Val.aux_sym_7837 r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  have aux_sym_724 : (Val.aux_sym_7837 r b D).AuxNs1591 V ((Val.aux_sym_7837 (r + 1) b D).φ (0 : Fin (r + 1))) (aux_sym_8868 b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩ : Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => aux_eq_zero_lem_1942 h2 ((hV t).2.2 v)⟩
  exact aux_sym_4497.of_card_lem_15 aux_sym_724 h1 (Fintype.card_fin _) h

private lemma finsupp_le_lem_18 {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @aux_sym_1505 (Val.aux_sym_7837 (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      auxDef_9346 1 (fun x => (sg x : aux_sym_7418)) ∧
      (∀ k, auxDef_9346 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => aux_sym_294 (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, aux_sym_8261 (nb x) ≤ 2 ^ b) ∧ ∀ x, @aux_sym_1505.ev (Val.aux_sym_7837 (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((aux_sym_8261 (nb x) : ℤ) - D)) (sg x : ℤ) := by
  let _ := Val.aux_sym_209
  let R := Fin 3 ⊕ Fin (b + 2)
  have hD : aux_sym_8261 (aux_sym_7789 (b + 1) D) = D := aux_sym_845 (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => aux_sym_7789 (b + 1) D, ?_,
      fun k => aux_sym_8141 (ι := R ⊕ Unit) (aux_sym_9419.aux_sym_353 (.inr ())) (aux_sym_9419.const 0) (aux_sym_9419.const 0)
        fun o _ _ => o = aux_sym_7789 (b + 1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine aux_lem_33111 (aux_sym_5976.val (aux_sym_9419.aux_sym_353 (.inl 0)) (aux_sym_9419.aux_sym_353 (.inl 1)) (aux_sym_9419.aux_sym_353 (.inl 2))
        fun p q o => (s ![p, q, o] : aux_sym_7418)) fun x => ?_
      exact congrArg (fun v => (s v : aux_sym_7418)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [aux_sym_1505.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg : F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num : (R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then aux_sym_287 (b + 1) (num x) k else aux_sym_7789 (b + 1) D k,
      aux_sym_5976.val (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _) (aux_sym_9419.aux_sym_353 _) fun g p q => (sg g p q : aux_sym_7418),
      fun k => aux_sym_8141 (ι := R ⊕ Unit) (aux_sym_9419.aux_sym_353 (.inr ())) (aux_sym_9419.aux_sym_353 (.inl (.inl 0)))
        (aux_lem_3365 (a := fun x => num fun t => x (.inl t)) (fun i => (aux_sym_9419.aux_sym_353 _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else aux_sym_7789 (b + 1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(aux_eq_lem_14809 b.le_succ _).trans_le (aux_lt_lem_699 _).le, hD.trans_le h4]
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [aux_sym_1505.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => aux_sym_287 (b + 1) (num x) k) = aux_sym_287 (b + 1) (num x) from rfl, aux_eq_lem_14809 b.le_succ]; rfl
      · rw [show (fun k => aux_sym_7789 (b + 1) D k) = aux_sym_7789 (b + 1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl

theorem finsupp_eq_lem_21 {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (zmodDef T → ι → F) → aux_sym_7418} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @aux_sym_4497 (Val.aux_sym_7837 r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (zmodDef T → ι → F) → ℤ, @aux_sym_4497 Val.aux_sym_209 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : aux_sym_7418)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * aux_sym_4773 H r (aux_sym_6377 (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.aux_sym_209
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  choose j sg nb c1 c2 aux_sym_10146 aux_sym_10046 using finsupp_le_lem_18 (r := r) h4
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2 ^ b * 2 ^ T)]
  obtain ⟨Ψ, aux_sym_5336, aux_sym_5555⟩ := AuxNs5826.finsupp_eq_lem_167 (r := r) (V := Val.aux_sym_7837 (r + 1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2, aux_sym_10146⟩ aux_sym_10046 h
  refine ⟨Ψ, aux_sym_5336.mono ?_ le_rfl fun _ _ => rfl, aux_sym_5555⟩
  have a1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega

end
end aux_sym_4249.AuxNs385
