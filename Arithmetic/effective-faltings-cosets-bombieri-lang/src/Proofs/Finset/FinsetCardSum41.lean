module

public import Proofs.Finset.LogFinsetCardDefs2
public import Proofs.Finset.FinsetCardOption26

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs821
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {H G aux_sym_9652 AuxStruct196 N : Type} [Fintype H] [Fintype G] [Fintype aux_sym_9652] [Fintype AuxStruct196] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : AuxNs6024 H G AuxStruct196 ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : aux_sym_9652 × N ≃ zmodDef l) (v₀ : H) (i₀ : G)
  (e : aux_sym_4874 κ H aux_sym_9652 AuxStruct196 ((Bool × Fin β) × N) (zmodDef l)) (e' : H × Bool × Fin β ≃ Fin r)

def aux_decl_1013 (x : H → Bool × Fin β → aux_sym_7815 l) (b : aux_sym_9652) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def aux_sym_10761 (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → aux_sym_7815 l) : aux_sym_7418 :=
  aux_sym_294 (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.aux_sym_196 e (a (.inr ((false, i₀), 0))) else 1) * T.aux_sym_118 e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def aux_sym_8943 (κ : ℕ) (s : optionDef_97) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → aux_sym_7815 l) : aux_sym_7418 :=
  aux_sym_294 (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (aux_sym_294 (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.aux_sym_10171 fl κ s (aux_decl_1013 ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def auxDef_13777 : ((aux_sym_9652 → (H × G) × Fin ld × N → F) × (H × G → aux_sym_7815 l)) ≃ (H × G → Fin (ld + 1) → aux_sym_7815 l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma sum_prod_lem_2 (h : AuxNs4271 fl) (x : H → Bool × Fin β → aux_sym_7815 l) :
    ∑ θ : H × G → Fin (ld + 1) → aux_sym_7815 l, ∏ v, aux_sym_10761 T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (aux_decl_62 fl v q.1) q.2) =
      T.aux_sym_10171 fl κ none (aux_decl_1013 ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (auxDef_13777 ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine sum_congr rfl fun u _ => ?_
  simp only [aux_sym_10761, auxDef_13777, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [sum_prod_eq_lem_42 h i₀ fun v Θ => (if v = v₀ then T.aux_sym_196 e Θ else 1) * T.aux_sym_118 e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (aux_decl_62 fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl

variable {fl} in
lemma sum_prod_lem_22 (h : AuxNs4271 fl) (s : optionDef_97) (x : H → Bool × Fin β → aux_sym_7815 l) :
    ∑ θ : H × G → Fin r → aux_sym_7815 l, ∏ v, aux_sym_8943 T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (aux_decl_62 fl v q.1) q.2) =
      T.aux_sym_10171 fl κ s (aux_decl_1013 ε x) := by
  have : Nonempty H := ⟨v₀⟩
  simp only [aux_sym_8943, Sum.elim_inl, Sum.elim_inr]
  rw [sum_prod_eq_lem_42 h i₀ fun v (Θ : Fin r → aux_sym_7815 l) => aux_sym_294 (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.aux_sym_10171 fl κ s (aux_decl_1013 ε fun u t => Θ (e' (u, t))) else 1]
  have key : ∀ Θ : Fin r → aux_sym_7815 l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, prod_eq_lem_128, prod_ite_eq', mem_univ, ite_true, key, sum_eq_lem_921, Equiv.symm_apply_apply]

variable [Val] {T} (hd : aux_sym_5976 1 T.aux_sym_9411) (aux_sym_6589 : ∀ v, aux_sym_5976 1 (T.aux_sym_10369 v))
  (hF : AuxNs2627 H G aux_sym_9652 AuxStruct196 ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma aux_lem_24780 {ι : Type} {s : ℕ} {Φ : (ι → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) (p : Prop) [Decidable p] :
    aux_sym_5976 s fun x => if p then Φ x else 1 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false]
  exacts [h, aux_lem_2250]

include hd aux_sym_6589 hF
lemma card_lem_27 (v : H) :
    aux_sym_1448 ((2 * card G + 1) * 2 ^ l + 400404 * aux_sym_303 (card aux_sym_9652) R σ) (aux_sym_10761 T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × zmodDef l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine aux_lem_18852 ((card_lem_107 fun p : Bool × G => card_eq_lem_35 (K := zmodDef l) (fun _ => aux_sym_9419.aux_sym_353 _) fun _ => aux_sym_9419.aux_sym_353 _).mul
    ((aux_lem_24780 (card_lem_71 hd hF e fun _ => aux_sym_9419.aux_sym_353 _) _).mul
      (card_lem_130 aux_sym_6589 hF e v (fun _ => aux_sym_9419.aux_sym_353 _) (fun _ _ => aux_sym_9419.aux_sym_353 _) fun _ _ => aux_sym_9419.aux_sym_353 _))) (le_of_eq ?_)
  simp
  ring

lemma card_lem_164 (t₀ : Fin β) (s : optionDef_97) (v : H) :
    aux_sym_1448 ((2 * card G * r + 2 * β) * 2 ^ l + 402 * aux_sym_303 (card aux_sym_9652) R σ) (aux_sym_8943 T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × zmodDef l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((card_lem_107 fun p : Bool × G => card_lem_107 fun t : Fin r => card_eq_lem_35 (K := zmodDef l)
      (fun k => aux_sym_9419.aux_sym_353 (Sum.inr (p, t), k)) fun k => aux_sym_9419.aux_sym_353 (Sum.inr ((false, i₀), t), k)).mul
    ((card_lem_107 fun t : Bool × Fin β => card_eq_lem_35 (K := zmodDef l) (fun k => aux_sym_9419.aux_sym_353 (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => aux_sym_9419.aux_sym_353 (Sum.inl t, k)).mul (aux_lem_24780 (card_lem_105 hd aux_sym_6589 hF fl s (X := fun a => aux_decl_1013 ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => aux_sym_9419.aux_sym_353 _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [aux_sym_8943, funext_iff (β := fun _ : Fin r => aux_sym_7815 l)]

include ε v₀ i₀ e in
lemma aux_sym_6913 {fl} (h : AuxNs4271 fl) (hβ : 0 < β) : ∃ A : AuxNs429.aux_sym_8605 (aux_sym_7815 l) H G β ld,
    (∀ (x : H → Bool × Fin β → aux_sym_7815 l) s, ∑ θ : H × G → Fin (AuxNs429.auxDef_6900 (card H) β ld s) → aux_sym_7815 l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (aux_decl_62 fl v q.1) q.2) = T.aux_sym_10171 fl κ s (aux_decl_1013 ε x)) ∧
    ∀ s v, aux_sym_1448 ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * aux_sym_303 (card aux_sym_9652) R σ) (A s v) := by
  let e' : H × Bool × Fin β ≃ Fin (2 * β * card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => aux_sym_10761 T ε v₀ i₀ e
    | some c => aux_sym_8943 T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [sum_prod_lem_2 T ε v₀ i₀ e h x, sum_prod_lem_22 T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact aux_lem_18852 (card_lem_27 ε v₀ i₀ e hd aux_sym_6589 hF v) (by gcongr; nlinarith [Nat.zero_le (card G * (2 * β * card H))])
    · exact aux_lem_18852 (card_lem_164 fl ε v₀ i₀ e' hd aux_sym_6589 hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))

end
end aux_sym_4249.AuxNs385.AuxNs821
