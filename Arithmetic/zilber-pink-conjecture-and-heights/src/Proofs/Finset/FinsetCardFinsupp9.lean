module
public import Proofs.ZMod.ZmodFinsetCardLe13
import Proofs.Finset.FinsetCardOption80
import Proofs.Finset.FinsetCardFinsuppLe4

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
    @aux_sym_4497 (Val.aux_sym_7837 r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ :=
  aux_sym_4497.of_card_lem_15 (W := Val.aux_sym_7837 r b D) (V := V) (K := Fin (b + 2))
    (dec := @Val.φ (Val.aux_sym_7837 (r + 1) b D) (0 : Fin (r + 1))) (enc := aux_sym_8868 b D)
    ⟨fun t => ⟨⟨V.var t, (hV t).2.1⟩, Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => aux_eq_zero_lem_1942 h2 ((hV t).2.2 v)⟩ h1 (by simp) h

private lemma finsupp_le_lem_18 {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @aux_sym_1505 (Val.aux_sym_7837 (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      auxDef_9346 1 (fun x => (sg x : aux_sym_7418)) ∧
      (∀ k, auxDef_9346 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => aux_sym_294 (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, aux_sym_8261 (nb x) ≤ 2 ^ b) ∧ ∀ x, @aux_sym_1505.ev (Val.aux_sym_7837 (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((aux_sym_8261 (nb x) : ℤ) - D)) (sg x : ℤ) := by
  have aux_sym_6589 : aux_sym_8261 (aux_sym_7789 (b + 1) D) = D := aux_sym_845 (by have := Nat.one_le_two_pow (n := b); rw [pow_succ]; omega)
  have hc : ∀ c : SignType, (c : aux_sym_7418) = AddMonoidAlgebra.single 0 (c : ℤ) := by
    intro c; cases c <;> simp [AddMonoidAlgebra.one_def]
  rcases f with s | ⟨t, gt, lits⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => aux_sym_7789 (b + 1) D, ?_, fun k => ?_,
      fun _ => (le_of_eq aux_sym_6589).trans h4, fun x => ?_⟩
    · exact aux_lem_33111 (V₀ := Val.aux_sym_209) (aux_sym_5976.val (V₀ := Val.aux_sym_209) (ι := Fin 3 ⊕ Fin (b + 2)) (aux_sym_9419.aux_sym_353 (.inl 0))
        (aux_sym_9419.aux_sym_353 (.inl 1)) (aux_sym_9419.aux_sym_353 (.inl 2)) fun a b c => ((s ![a, b, c] : SignType) : aux_sym_7418)) fun x =>
          congrArg (fun v => ((s v : SignType) : aux_sym_7418)) (funext fun i => by fin_cases i <;> rfl)
    · exact aux_sym_8141 (V₀ := Val.aux_sym_209) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (aux_sym_9419.aux_sym_353 (.inr ()))
        (aux_sym_9419.aux_sym_353 (.inr ())) (aux_sym_9419.aux_sym_353 (.inr ())) fun a _ _ => a = aux_sym_7789 (b + 1) D k
    · show ((s _ : SignType) : aux_sym_7418) = _
      rw [aux_sym_6589, sub_self, Finsupp.single_zero, hc]
  · let aux_sym_5463 : F → F → F → SignType := fun a c d =>
      if gt a = 1 then (if lits 0 c = 0 then 0 else if lits 1 d = 0 then 1 else -1) else 1
    let bits : (Fin 3 ⊕ Fin (b + 2) → F) → Fin b → F := fun y i => lits i.succ.succ (y (.inr i.succ.succ))
    refine ⟨t, fun y => aux_sym_5463 (y (.inl 0)) (y (.inr 0)) (y (.inr 1)),
      fun y k => if gt (y (.inl 0)) = 1 then aux_sym_287 (b + 1) (bits y) k else aux_sym_7789 (b + 1) D k, ?_, fun k => ?_,
      fun y => ?_, fun y => ?_⟩
    · exact aux_sym_5976.val (V₀ := Val.aux_sym_209) (ι := Fin 3 ⊕ Fin (b + 2)) (aux_sym_9419.aux_sym_353 (.inl 0)) (aux_sym_9419.aux_sym_353 (.inr 0))
        (aux_sym_9419.aux_sym_353 (.inr 1)) fun a c d => ((aux_sym_5463 a c d : SignType) : aux_sym_7418)
    · exact aux_sym_8141 (V₀ := Val.aux_sym_209) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (aux_sym_9419.aux_sym_353 (.inr ()))
        (aux_sym_9419.aux_sym_353 (.inl (.inl 0)))
        (@aux_lem_3365 Val.aux_sym_209 _ _ _ _ (fun x i => bits (fun t => x (.inl t)) i)
          (fun i => (aux_sym_9419.aux_sym_353 (Sum.inl (Sum.inr i.succ.succ))).map (lits i.succ.succ)) k)
        fun a g c => a = if gt g = 1 then c else aux_sym_7789 (b + 1) D k
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@aux_eq_lem_14809 Val.aux_sym_209 _ _ (by omega)]
        exact (aux_lt_lem_699 _).le
      · simp only [hg, ite_false]
        exact (le_of_eq aux_sym_6589).trans h4
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@aux_eq_lem_14809 Val.aux_sym_209 _ _ (by omega)]
        simp only [aux_sym_1505.ev, Sum.elim_inr, hg, ite_true, mono, aux_sym_5463]
        rfl
      · simp only [hg, ite_false]
        rw [aux_sym_6589, sub_self, Finsupp.single_zero]
        simp only [aux_sym_1505.ev, Sum.elim_inr, hg, ite_false, aux_sym_5463]
        simp [AddMonoidAlgebra.one_def]

theorem finsupp_eq_lem_21 {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (zmodDef T → ι → F) → aux_sym_7418} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @aux_sym_4497 (Val.aux_sym_7837 r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (zmodDef T → ι → F) → ℤ, @aux_sym_4497 Val.aux_sym_209 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : aux_sym_7418)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * aux_sym_4773 H r (aux_sym_6377 (Finsupp.single 0 (H 0)) * Φ i x) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  choose j sg nb hsg hnb hle aux_sym_398 using fun f => finsupp_le_lem_18 (r := r) h4 f
  let K : AuxNs5826.AuxNs2673 (@aux_sym_1505 (Val.aux_sym_7837 (r + 1) b D)) (@aux_sym_6599 (Val.aux_sym_7837 (r + 1) b D)) (r + 1) (b + 1) (2 ^ b) :=
    ⟨j, sg, nb, hsg, hnb, hle⟩
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := h2 0; simp at this; omega
    · exact hw
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    have : 2 ^ T * (s * 2 ^ b) = s * 2 ^ (b + T) := by rw [pow_add]; ring
    rw [this]; nlinarith [Nat.one_le_two_pow (n := b + T)]
  obtain ⟨Ψ, hΨ, e⟩ := AuxNs5826.finsupp_eq_lem_167 (V := Val.aux_sym_7837 (r + 1) b D) (w := w) h1 h0 hw hm h4 K aux_sym_398 h
  refine ⟨Ψ, aux_sym_4497.mono (V := Val.aux_sym_209) hΨ ?_ le_rfl fun _ _ => rfl, e⟩
  have e1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by nlinarith
  have e2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    have : T + r + 5 ≤ 3 * (T + (r + 1) + 1) := by omega
    calc (r + 1) * (T + r + 5) * (w + 1) ≤ (r + 1) * (3 * (T + (r + 1) + 1)) * (w + (r + 1) + 1) := by gcongr; omega
      _ = _ := by ring
  omega

end
end aux_sym_4249.AuxNs385
