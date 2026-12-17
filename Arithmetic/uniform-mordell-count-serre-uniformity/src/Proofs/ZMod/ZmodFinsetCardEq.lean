module

public import Proofs.Finset.FinsetCardSum36
import Proofs.Finset.FinsetMod6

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
variable [V₀ : Val]
lemma aux_eq_lem_15625 (p q : Prop) : (aux_sym_294 (p ∧ q) : aux_sym_7418) = aux_sym_294 p * aux_sym_294 q := (aux_eq_lem_2442 ..).symm
lemma prod_eq_lem_133 {J : Type} [Fintype J] (p : J → Prop) : (aux_sym_294 (∀ j, p j) : aux_sym_7418) = ∏ j, aux_sym_294 (p j) := (prod_eq_lem_128 ..).symm
lemma ZmodFinsetNs5.sum_eq_lem_914 {A} [Fintype A] {p : A → Prop} {q : Prop} (a : A) (h : ∀ b, p b ↔ b = a ∧ q) :
    ∑ b, (aux_sym_294 (p b) : aux_sym_7418) = aux_sym_294 q := by
  simp only [h, aux_eq_lem_15625]
  rw [sum_eq_single a (fun b _ hb => by simp [aux_sym_294, hb]) (by simp)]; simp [aux_sym_294]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → aux_sym_7418}
lemma ZmodFinsetNs5.sum_eq_lem_331 {A B : Type} [Fintype A] [Fintype B] (f : (A ⊕ B → F) → aux_sym_7418) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun u => by
    congr 1; funext i; cases i <;> rfl

namespace aux_sym_5976
lemma mono (h : aux_sym_5976 s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : aux_sym_5976 s' Ψ :=
  let ⟨A, C, a, c, d, f, g, i, j⟩ := h
  ⟨A, C, a, c, d, f, g.trans hs, i.trans hs, fun x => e x ▸ j x⟩
lemma comp (h : aux_sym_5976 s Φ) {g : (κ → F) → ι → F} (hg : ∀ i, aux_sym_9419 fun x => g x i) : aux_sym_5976 s fun x => Φ (g x) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  choose r φ e using hg
  refine ⟨A, C, _, _, fun c t => (arg c t).map r id,
    fun c => (rel c).aux_sym_60 fun t => Sum.elim φ (fun _ => id) (arg c t), h1, h2, fun x => (h3 _).trans ?_⟩
  simp only [aux_sym_1505.aux_lem_20678]
  refine sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg c t
  exacts [e _ _, rfl]
lemma val {f g k : (ι → F) → F} (hf : aux_sym_9419 f) (hg : aux_sym_9419 g) (hk : aux_sym_9419 k) (p : F → F → F → aux_sym_7418)
    (hp : ∀ a b c, AuxNs5954 (p a b c) := by h_step_20072) : aux_sym_5976 1 fun x => p (f x) (g x) (k x) := by
  choose q hq using hp
  refine comp (Φ := fun v : Fin 3 → F => p (v 0) (v 1) (v 2)) (g := fun x => ![f x, g x, k x])
    ⟨Empty, Unit, inferInstance, inferInstance, fun _ => Sum.elim .inl fun _ => .inl 0,
      fun _ => .inl fun v => q (v 0) (v 1) (v 2), by simp, by simp, fun x => ?_⟩
    fun i => by fin_cases i <;> assumption
  simp [aux_sym_1505.ev, hq]
lemma aux_sym_10417 [Nonempty ι] {i : ℕ} {ψ : (κ → F) → SignType × ℤ} (h : V₀.AuxNs346 i ψ) {g : (ι → F) → κ → F}
    (hg : ∀ k, aux_sym_9419 (g · k)) : aux_sym_5976 1 fun x => AuxNs385.mono i (ψ (g x)) := by
  obtain ⟨t, e, h_step_18435, hφ⟩ := h
  choose r φ hr using hg
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Empty, Unit, inferInstance, inferInstance,
    fun _ => Sum.elim (fun _ => .inl i₀) fun k => .inl (Function.extend e r (fun _ => i₀) k),
    fun _ => .inr (t, fun _ => 1, Function.extend e φ fun _ => id), by simp, by simp, fun x => ?_⟩
  simp [aux_sym_1505.ev, h_step_18435, hφ, e.injective.extend_apply, ← hr]
omit V₀ in
lemma lift' {V V' : Val} (h : V.Le V') (H : @aux_sym_5976 V _ s Φ) : @aux_sym_5976 V' _ s Φ := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := H
  choose aux_sym_7245 r e using fun c => aux_sym_1505.aux_lem_477 h (rel c)
  refine ⟨A, C, _, _, fun c t => arg c (r c t), aux_sym_7245, h1, h2, fun x => (h3 x).trans ?_⟩
  exact sum_congr rfl fun a _ => prod_congr rfl fun c _ => (e c _).symm
lemma lift (H : auxDef_9346 s Φ) : aux_sym_5976 s Φ := lift' (Val.aux_lem_8733 V₀) H
lemma aux_sym_62 {f g k : (ι → F) → F} (hf : aux_sym_9419 f) (hg : aux_sym_9419 g) (hk : aux_sym_9419 k) (p : F → F → F → Prop) :
    aux_sym_5976 1 fun x => aux_sym_294 (p (f x) (g x) (k x)) := val hf hg hk fun a b c => aux_sym_294 (p a b c)
lemma aux_sym_5300 {J : Type} [Fintype J] {s : J → ℕ} {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_5976 (s j) (Φ j)) :
    aux_sym_5976 (∑ j, s j) fun x => ∏ j, Φ j x := by
  choose A C aux_sym_7635 aux_sym_5959 arg rel h1 h2 h3 using h
  refine ⟨Σ j, A j, Σ j, C j, inferInstance, inferInstance,
    fun c t => (arg c.1 c.2 t).map id (Sigma.mk c.1), fun c => rel c.1 c.2,
    by simpa using sum_le_sum fun j _ => h1 j, by simpa using sum_le_sum fun j _ => h2 j, fun x => ?_⟩
  simp only [h3, Fintype.prod_sum, Fintype.prod_sigma]
  refine Fintype.sum_equiv (Equiv.piCurry fun j (_ : A j) => F).symm _ _ fun a =>
    prod_congr rfl fun j _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  cases arg j c t <;> rfl
lemma mul (h : aux_sym_5976 s Φ) (h' : aux_sym_5976 s' Ψ) : aux_sym_5976 (s + s') fun x => Φ x * Ψ x :=
  (aux_sym_5300 (J := Bool) (s := fun b => cond b s s') (Φ := fun b => cond b Φ Ψ) fun b => by cases b <;> assumption).mono
    (by simp) fun x => by simp
lemma aux_decl_400 {p q : (ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) (h' : aux_sym_5976 s' fun x => aux_sym_294 (q x)) :
    aux_sym_5976 (s + s') fun x => aux_sym_294 (p x ∧ q x) := (h.mul h').mono le_rfl fun _ => (aux_eq_lem_15625 _ _).symm
lemma all {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, aux_sym_5976 s fun x => aux_sym_294 (p j x)) :
    aux_sym_5976 (Fintype.card J * s) fun x => aux_sym_294 (∀ j, p j x) := (aux_sym_5300 h).mono (by simp) fun _ => (prod_eq_lem_133 _).symm
lemma aux_sym_39 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) :
    aux_sym_5976 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  obtain ⟨A, C, _, _, arg, rel, h1, h2, h3⟩ := h
  refine ⟨B ⊕ A, C, inferInstance, _, fun c t => Equiv.sumAssoc _ _ _ (arg c t), rel,
    by simpa using h1, by omega, fun x => ?_⟩
  simp only [h3, ZmodFinsetNs5.sum_eq_lem_331]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => prod_congr rfl fun c _ => congrArg _ (funext fun t => ?_)
  rcases arg c t with (_ | _) | _ <;> rfl
lemma elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) (f : (ι → F) → B → F) (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) :
    aux_sym_5976 (Fintype.card B + s) fun x => aux_sym_294 (q x) := h.aux_sym_39.mono le_rfl fun x => ZmodFinsetNs5.sum_eq_lem_914 _ (e x)
end aux_sym_5976

lemma ZmodFinsetNs5.aux_iff_lem_1013 (n : ℕ) : ∀ {ι : Type} {a b : (ι → F) → Fin n → F} {ci co : (ι → F) → F}, (∀ i, aux_sym_9419 fun x => a x i) →
    (∀ i, aux_sym_9419 fun x => b x i) → aux_sym_9419 ci → aux_sym_9419 co →
    aux_sym_5976 (5 * n + 1) fun x => aux_sym_294 (co x = 1 ↔ aux_sym_8261 (a x) < aux_sym_8261 (b x) ∨ aux_sym_8261 (a x) = aux_sym_8261 (b x) ∧ ci x = 1) := by
  induction n with
  | zero => exact fun _ _ hi ho => (aux_sym_5976.aux_sym_62 ho hi hi fun o i _ => o = 1 ↔ i = 1).mono le_rfl fun x => by simp [aux_sym_4844]
  | succ n ih =>
    intro ι a b ci co ha hb hi ho
    have v : ∀ t, aux_sym_9419 fun x : ι ⊕ Bool → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
    refine (((aux_sym_5976.aux_sym_62 (v false) ((ha 0).aux_sym_9758 Sum.inl) ((hb 0).aux_sym_9758 Sum.inl) fun e p q => e = p + q).aux_decl_400
      (((aux_sym_5976.aux_sym_62 (v false) (v true) (hi.aux_sym_9758 Sum.inl) fun e c i => e = 0 → c = i).aux_decl_400
        (aux_sym_5976.aux_sym_62 (v false) (v true) ((hb 0).aux_sym_9758 Sum.inl) fun e c q => e = 1 → c = q)).aux_decl_400
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (fun i => (ha _).aux_sym_9758 Sum.inl) (fun i => (hb _).aux_sym_9758 Sum.inl) (v true) (ho.aux_sym_9758 Sum.inl)))).elim
      (fun x t => cond t (if a x 0 = b x 0 then ci x else b x 0) (a x 0 + b x 0)) fun x u => ?_).mono
      (by simp; omega) fun _ => rfl
    have e : ∀ c : Fin (n + 1) → F, aux_sym_8261 c = (c 0).val + 2 * aux_sym_8261 fun i => c i.succ := fun c => by
      simp only [aux_sym_4844, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
      congr 1; exact sum_congr rfl fun i _ => by ring
    simp only [Sum.elim_inl, Sum.elim_inr, e (a x), e (b x), funext_iff, Bool.forall_bool, cond]
    generalize (aux_sym_8261 fun i => a x i.succ) = A, (aux_sym_8261 fun i => b x i.succ) = B, a x 0 = p, b x 0 = q, ci x = i,
      u false = y, u true = z
    have k : ∀ p q i y z : F, y = p + q ∧ (y = 0 → z = i) ∧ (y = 1 → z = q) ↔
      y = p + q ∧ z = if p = q then i else q := by decide
    have aux_sym_5555 : ∀ p q i : F, (if p = q then i else q) = 1 ↔ p.val < q.val ∨ p.val = q.val ∧ i = 1 := by decide
    rw [← and_assoc, k]
    refine and_congr_right fun h => iff_congr Iff.rfl ?_
    have := ZMod.val_lt p; have := ZMod.val_lt q
    rw [h.2, aux_sym_5555]
    by_cases hi : i = 1 <;> simp only [hi, and_true, and_false, or_false] <;> omega

lemma aux_sym_5976.aux_lem_453 [Nonempty ι] {n n'} {a b : (ι → F) → Fin n → F} {a' b' : (ι → F) → Fin n' → F}
    (ha : ∀ i, aux_sym_9419 fun x => a x i) (hb : ∀ i, aux_sym_9419 fun x => b x i) (ha' : ∀ i, aux_sym_9419 fun x => a' x i)
    (hb' : ∀ i, aux_sym_9419 fun x => b' x i) : aux_sym_5976 (5 * (n + n') + 3) fun x =>
      aux_sym_294 (aux_sym_8261 (a x) * 2 ^ n' + aux_sym_8261 (a' x) < aux_sym_8261 (b x) * 2 ^ n' + aux_sym_8261 (b' x)) := by
  refine (((ZmodFinsetNs5.aux_iff_lem_1013 n' (fun i => (ha' i).aux_sym_9758 Sum.inl) (fun i => (hb' i).aux_sym_9758 Sum.inl) (aux_sym_9419.const 0)
    (aux_sym_9419.aux_sym_353 (.inr ()))).aux_decl_400 (ZmodFinsetNs5.aux_iff_lem_1013 n (fun i => (ha i).aux_sym_9758 Sum.inl) (fun i => (hb i).aux_sym_9758 Sum.inl)
    (aux_sym_9419.aux_sym_353 (.inr ())) (aux_sym_9419.const 1))).elim (fun x _ => Comp.aux_sym_294 (aux_sym_8261 (a' x) < aux_sym_8261 (b' x))) fun x u => ?_).mono
    (by simp; omega) fun _ => rfl
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, funext_iff, Unique.forall_iff]
  have k : (u () = 1 ↔ aux_sym_8261 (a' x) < aux_sym_8261 (b' x)) ↔ u () = Comp.aux_sym_294 (aux_sym_8261 (a' x) < aux_sym_8261 (b' x)) :=
    ⟨fun h => by rw [← h, Comp.aux_sym_1225], fun h => by rw [h]; simp [Comp.aux_sym_294]⟩
  rw [← k]
  refine and_congr_right fun h => ?_
  have := aux_lt_lem_699 (a' x); have := aux_lt_lem_699 (b' x)
  rw [h]
  show aux_sym_8261 (a x) < aux_sym_8261 (b x) ∨ aux_sym_8261 (a x) = aux_sym_8261 (b x) ∧ aux_sym_8261 (a' x) < aux_sym_8261 (b' x) ↔ _
  rcases lt_trichotomy (aux_sym_8261 (a x)) (aux_sym_8261 (b x)) with l | l | l
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · rw [l]; omega
  · have := Nat.mul_le_mul_right (2 ^ n') (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

lemma aux_eq_lem_3674 (a : F) : aux_sym_294 (a = 1) = a := Comp.aux_sym_1225 a
lemma card_sum_iff_lem_2 : aux_sym_5976 s Φ ↔ ∃ (A aux_sym_10149 : Type) (_ : Fintype A) (_ : Fintype aux_sym_10149) (arg : aux_sym_10149 → aux_sym_6599 → ι ⊕ A)
    (rel : aux_sym_10149 → aux_sym_1505), card A ≤ s ∧ card aux_sym_10149 ≤ s ∧
    ∀ x, Φ x = ∑ a : A → F, ∏ c, (rel c).ev fun t => Sum.elim x a (arg c t) := Iff.rfl
lemma aux_lem_18852 (h : aux_sym_5976 s Φ) (hs : s ≤ s') : aux_sym_5976 s' Φ := h.mono hs fun _ => rfl
lemma aux_lem_33111 (h : aux_sym_5976 s Φ) (e : ∀ x, Ψ x = Φ x) : aux_sym_5976 s Ψ := h.mono le_rfl fun x => (e x).symm
lemma aux_lem_20789 (h : aux_sym_5976 s Φ) (r : ι → κ) : aux_sym_5976 s fun x => Φ fun i => x (r i) := h.comp fun _ => aux_sym_9419.aux_sym_353 _
lemma aux_sym_8141 {f g k : (ι → F) → F} (hf : aux_sym_9419 f) (hg : aux_sym_9419 g) (hk : aux_sym_9419 k) (p : F → F → F → Prop) :
    aux_sym_5976 1 fun x => aux_sym_294 (p (f x) (g x) (k x)) := aux_sym_5976.aux_sym_62 hf hg hk p
lemma card_prod_lem_3 {J : Type} [Fintype J] {Φ : J → (ι → F) → aux_sym_7418} (h : ∀ j, aux_sym_5976 s (Φ j)) :
    aux_sym_5976 (Fintype.card J * s) fun x => ∏ j, Φ j x := aux_lem_18852 (aux_sym_5976.aux_sym_5300 h) (by simp)
lemma aux_lem_26413 {p q : (ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) (h' : aux_sym_5976 s' fun x => aux_sym_294 (q x)) :
    aux_sym_5976 (s + s') fun x => aux_sym_294 (p x ∧ q x) := aux_sym_5976.aux_decl_400 h h'
lemma card_lem_107 {J : Type} [Fintype J] {p : J → (ι → F) → Prop} (h : ∀ j, aux_sym_5976 s fun x => aux_sym_294 (p j x)) :
    aux_sym_5976 (Fintype.card J * s) fun x => aux_sym_294 (∀ j, p j x) := aux_sym_5976.all h
lemma card_sum_lem_7 {B : Type} [Fintype B] {Φ : (ι ⊕ B → F) → aux_sym_7418} (h : aux_sym_5976 s Φ) :
    aux_sym_5976 (Fintype.card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := h.aux_sym_39
lemma card_lem_40 {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} {q : (ι → F) → Prop}
    (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) (f : (ι → F) → B → F)
    (e : ∀ x b, p (Sum.elim x b) ↔ b = f x ∧ q x) : aux_sym_5976 (Fintype.card B + s) fun x => aux_sym_294 (q x) :=
  aux_sym_5976.elim h f e

lemma aux_sym_6047.use [Fintype κ] {g : (ι → F) → κ → F} (h : aux_sym_6047 s g) {Φ : (ι ⊕ κ → F) → aux_sym_7418} (h' : aux_sym_5976 s' Φ) :
    aux_sym_5976 (Fintype.card κ + (s + s')) fun x => Φ (Sum.elim x (g x)) :=
  aux_lem_33111 (card_sum_lem_7 ((aux_sym_5976.lift h).mul h')) fun x => (sum_eq_lem_921 (g x) fun b => Φ (Sum.elim x b)).symm

def aux_sym_332 {J : Type} [Fintype J] (S : J → Prop) (j : J) : ℕ :=
  #{i | S i ∧ Fintype.equivFin J i < Fintype.equivFin J j}
def aux_decl_384 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i : ℕ) : V :=
  if h : ∃ j, S j ∧ aux_sym_332 S j = i then v h.choose else 0
section
variable {J V : Type} [Fintype J] [Zero V] {S : J → Prop} {v : J → V} {i j : J}
lemma aux_lt_lem_1161 (h : S j) : aux_sym_332 S j < #{j | S j} :=
  card_lt_card ⟨fun i hi => by simp at hi ⊢; exact hi.1, fun hh => by simpa [h] using @hh j⟩
lemma aux_sym_2180 (h : S i) (h' : S j) (e : aux_sym_332 S i = aux_sym_332 S j) : i = j := by
  have k : ∀ i j, S i → Fintype.equivFin J i < Fintype.equivFin J j → aux_sym_332 S i < aux_sym_332 S j := fun i j h l =>
    card_lt_card ⟨fun a ha => by simp at ha ⊢; exact ⟨ha.1, ha.2.trans l⟩,
      fun hh => by simpa [h, l] using @hh i⟩
  rcases lt_trichotomy (Fintype.equivFin J i) (Fintype.equivFin J j) with l | l | l
  exacts [absurd e (k _ _ h l).ne, (Equiv.injective _) l, absurd e (k _ _ h' l).ne']
lemma aux_eq_lem_9502 {n : ℕ} (h : n < #{j | S j}) : ∃ j, S j ∧ aux_sym_332 S j = n := by
  have := surj_on_of_inj_on_of_card_le (s := {j | S j}) (t := range #{j | S j}) (fun j _ => aux_sym_332 S j)
    (fun a ha => mem_range.2 (aux_lt_lem_1161 (by simpa using ha)))
    (fun a b ha hb => aux_sym_2180 (by simpa using ha) (by simpa using hb)) (by simp) n (mem_range.2 h)
  simpa [eq_comm] using this
lemma aux_eq_lem_5703 (h : S j) : aux_decl_384 S v (aux_sym_332 S j) = v j := by
  have : ∃ i, S i ∧ aux_sym_332 S i = aux_sym_332 S j := ⟨j, h, rfl⟩
  rw [aux_decl_384, dif_pos this, aux_sym_2180 this.choose_spec.1 h this.choose_spec.2]
lemma aux_eq_zero_lem_2060 {n : ℕ} (h : #{j | S j} ≤ n) : aux_decl_384 S v n = 0 :=
  dif_neg fun ⟨_, a, b⟩ => by have := aux_lt_lem_1161 a; omega
end

end
end aux_sym_4249.AuxNs385
