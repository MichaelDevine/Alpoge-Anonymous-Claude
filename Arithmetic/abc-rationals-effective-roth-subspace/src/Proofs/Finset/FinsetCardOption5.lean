module

public import Proofs.Topology.ZmodFilterLog

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs135
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def AuxStruct26 (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → aux_sym_7418, auxDef_9346 s Φ ∧ ∀ x, P x → Φ x = aux_sym_294 (q x)

lemma AuxStruct26.aux_decl_157 (h : auxDef_9346 s fun x => aux_sym_294 (p x)) (e : ∀ x, P x → (p x ↔ q x)) : AuxStruct26 P s q :=
  ⟨_, h, fun x hx => aux_eq_lem_4920 (e x hx)⟩

lemma AuxStruct26.mono (h : AuxStruct26 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : AuxStruct26 P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, aux_lem_18852 h1 hs, fun x hx => (h2 x (hP x hx)).trans (aux_eq_lem_4920 (e x hx))⟩

lemma AuxStruct26.aux_decl_400 (h : AuxStruct26 P s p) (h' : AuxStruct26 (fun x => P x ∧ p x) s' q) : AuxStruct26 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, aux_sym_5336, aux_sym_5555⟩ := h'
  refine ⟨_, h1.mul aux_sym_5336, fun x hx => ?_⟩
  rw [h2 x hx, aux_eq_lem_15625]
  by_cases hp : p x
  · rw [aux_sym_5555 x ⟨hx, hp⟩]
  · simp [hp]

lemma AuxStruct26.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : AuxStruct26 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : AuxStruct26 P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, card_sum_lem_7 h1, fun x hx => ?_⟩
  rw [← AuxNs385.ZmodFinsetNs5.sum_eq_lem_914 (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma aux_eq_lem_15671 (h : auxDef_9346 s fun x => aux_sym_294 (P x)) {o : (ι → F) → F} (ho : aux_sym_9419 o) :
    auxDef_9346 (10 * s + 2) fun x => aux_sym_294 (o x = aux_sym_294 (P x)) := by
  have v : aux_sym_9419 fun z : ι ⊕ Unit → F => z (.inr ()) := .aux_sym_353 _
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 ((aux_sym_5976.val (ho.aux_sym_9758 Sum.inl) v v fun a b _ =>
    if a = 1 then aux_sym_294 (b = 1) else if b = 1 then -1 else 1).mul (aux_lem_18076 _ _ _ _ v (aux_lem_20789 h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases aux_sym_5877 (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma aux_lem_17531 {g : (ι → F) → κ → F} (h : aux_sym_6047 s g) (hs : s ≤ s') : aux_sym_6047 s' g := aux_lem_18852 h hs

lemma AuxStruct26.aux_sym_134 [Fintype κ] {g : (ι → F) → κ → F} (hP : auxDef_9346 s fun x => aux_sym_294 (P x))
    (h : AuxStruct26 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    aux_sym_6047 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : aux_sym_9419 fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .aux_sym_353 _
  refine aux_lem_33111 (aux_lem_18852 (card_sum_lem_7 ((aux_eq_lem_15671 (aux_lem_20789 hP fun i => Sum.inl (Sum.inl i)) v).mul
    (aux_eq_lem_4352 v (aux_lem_20789 h1 Sum.inl) (card_eq_lem_35 (fun k => aux_sym_9419.aux_sym_353 (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sum_eq_lem_921]
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X AuxStruct224 Kv : Type}

def aux_sym_5046 (T : X → AuxStruct224 → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace aux_sym_5046
variable {T : X → AuxStruct224 → F} {r : X → F} {φ : X → X} (h : aux_sym_5046 T r φ)
include h
lemma aux_sym_2919 (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma aux_sym_82 (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma aux_sym_1626 {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.aux_sym_2919 y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.aux_sym_2919]
end aux_sym_5046

lemma card_eq_lem_90 [Fintype X] [Fintype AuxStruct224] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → AuxStruct224 → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, aux_sym_9419 (T · z k)) (hr : ∀ z, aux_sym_9419 (r · z))
    (aux_sym_6589 : ∀ z k, aux_sym_9419 (v · z k)) (ho : ∀ z k, aux_sym_9419 (o · z k)) (φ : (ι → F) → X → X) :
    AuxStruct26 (fun x => aux_sym_5046 (T x) (r x) (φ x)) (2000 * card X * (card AuxStruct224 + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine AuxStruct26.aux_decl_157 (aux_lem_18852 (aux_lem_30474 ι (X × Bool) (Option AuxStruct224) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [aux_sym_6589 _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : AuxStruct224 → F),
      ((fun k : Option AuxStruct224 => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.aux_sym_1626 e.1 e.2]
  · rw [H, e, h.aux_sym_2919]
  · rw [H, e]
  · rw [h.aux_sym_1626 e.1 e.2]

end
end aux_sym_4249.AuxNs385.AuxNs135
