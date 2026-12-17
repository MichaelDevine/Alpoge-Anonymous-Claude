module
public import Proofs.Topology.ZmodFilterLog5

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

lemma AuxStruct26.aux_decl_157 (h : auxDef_9346 s fun x => aux_sym_294 (p x)) (e : ∀ x, P x → (p x ↔ q x)) : AuxStruct26 P s q := by
  exact ⟨_, h, fun x hx => aux_eq_lem_4920 (e x hx)⟩

lemma AuxStruct26.mono (h : AuxStruct26 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : AuxStruct26 P' s' q' := by
  obtain ⟨Φ, hΦ, hq⟩ := h
  exact ⟨Φ, aux_lem_18852 hΦ hs, fun x hx => (hq x (hP x hx)).trans (aux_eq_lem_4920 (e x hx))⟩

lemma AuxStruct26.aux_decl_400 (h : AuxStruct26 P s p) (h' : AuxStruct26 (fun x => P x ∧ p x) s' q) : AuxStruct26 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  obtain ⟨Ψ, hΨ, hq⟩ := h'
  refine ⟨fun x => Φ x * Ψ x, hΦ.mul hΨ, fun x hx => ?_⟩
  show Φ x * Ψ x = aux_sym_294 (p x ∧ q x)
  rw [hp x hx, aux_eq_lem_15625]
  by_cases h : p x
  · rw [hq x ⟨hx, h⟩]
  · simp [aux_sym_294, h]

lemma AuxStruct26.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : AuxStruct26 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : AuxStruct26 P (card B + s) q := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  refine ⟨_, card_sum_lem_7 hΦ, fun x hx => ?_⟩
  rw [Finset.sum_congr rfl fun b _ => hp (Sum.elim x b) hx]
  exact ZmodFinsetNs5.sum_eq_lem_914 (f x) fun b => e x b hx

lemma aux_eq_lem_15671 (h : auxDef_9346 s fun x => aux_sym_294 (P x)) {o : (ι → F) → F} (ho : aux_sym_9419 o) :
    auxDef_9346 (10 * s + 2) fun x => aux_sym_294 (o x = aux_sym_294 (P x)) := by
  have hb : aux_sym_9419 fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  obtain ⟨i, ψ, hψ⟩ := ho
  have h_step_43680 : aux_sym_9419 fun z : ι ⊕ Unit → F => o fun i => z (.inl i) := ⟨.inl i, ψ, fun z => hψ _⟩
  have H := card_sum_lem_7 (B := Unit) ((aux_sym_5976.val h_step_43680 hb hb fun a c _ =>
    if a = 1 then (aux_sym_294 (c = 1) : aux_sym_7418) else if c = 1 then -1 else 1).mul
      (aux_lem_18076 _ _ _ _ hb (aux_lem_20789 h Sum.inl)))
  refine aux_lem_33111 (aux_lem_18852 H (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (Finset.univ : Finset F) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  have aux_sym_3145 : (0 : F) ≠ 1 := by decide
  rcases aux_sym_5877 (o x) with h0 | h0 <;> by_cases hP : P x <;> simp [h0, hP, aux_sym_294, aux_sym_3145, aux_sym_3145.symm]

lemma aux_lem_17531 {g : (ι → F) → κ → F} (h : aux_sym_6047 s g) (hs : s ≤ s') : aux_sym_6047 s' g := by
  exact aux_lem_18852 h hs

lemma AuxStruct26.aux_sym_134 [Fintype κ] {g : (ι → F) → κ → F} (hP : auxDef_9346 s fun x => aux_sym_294 (P x))
    (h : AuxStruct26 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    aux_sym_6047 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Ψ, hΨ, hq⟩ := h
  have hc : aux_sym_9419 fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  have h1 := aux_eq_lem_15671 (aux_lem_20789 hP fun i => (Sum.inl (Sum.inl i) : (ι ⊕ κ) ⊕ Unit)) hc
  have h0 : auxDef_9346 (card κ) fun z : (ι ⊕ κ) ⊕ Unit → F => aux_sym_294 ((fun k => z (.inl (.inr k))) = fun _ => 0) :=
    card_eq_lem_35 (fun k => ⟨.inl (.inr k), id, fun _ => rfl⟩) fun _ => ⟨.inr (), fun _ => 0, fun _ => rfl⟩
  have H := card_sum_lem_7 (B := Unit) (h1.mul (aux_eq_lem_4352 hc (aux_lem_20789 hΨ Sum.inl) h0))
  unfold aux_sym_6047
  refine aux_lem_33111 (aux_lem_18852 H (by simp; omega)) fun z => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  rw [show (Finset.univ : Finset F) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have aux_sym_3145 : (0 : F) ≠ 1 := by decide
  by_cases hp : P fun i => z (Sum.inl i)
  · have := hq z hp
    simp_all [aux_sym_294]
  · simp [hp, aux_sym_294, aux_sym_3145]
    rfl

variable {X AuxStruct224 Kv : Type}

def aux_sym_5046 (T : X → AuxStruct224 → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace aux_sym_5046
variable {T : X → AuxStruct224 → F} {r : X → F} {φ : X → X} (h : aux_sym_5046 T r φ)
include h
lemma aux_sym_2919 (x : X) : φ (φ x) = x := by
  exact ((h (φ x) x).1 ⟨((h x _).2 rfl).1.symm, fun e => ((h x _).2 rfl).2 e.symm⟩).symm
lemma aux_sym_82 (x : X) : φ x ≠ x := by
  intro e
  exact ((h x _).2 rfl).2 (by rw [e])
lemma aux_sym_1626 {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have hx := (h x _).2 rfl
  rw [← h.aux_sym_2919 x]
  exact ((h (φ x) y).1 ⟨hx.1.symm.trans a, fun e => hx.2 (b.trans e.symm)⟩).symm
end aux_sym_5046

lemma card_eq_lem_90 [Fintype X] [Fintype AuxStruct224] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → AuxStruct224 → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, aux_sym_9419 (T · z k)) (hr : ∀ z, aux_sym_9419 (r · z))
    (aux_sym_6589 : ∀ z k, aux_sym_9419 (v · z k)) (ho : ∀ z k, aux_sym_9419 (o · z k)) (φ : (ι → F) → X → X) :
    AuxStruct26 (fun x => aux_sym_5046 (T x) (r x) (φ x)) (2000 * card X * (card AuxStruct224 + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  have hct : card (X × Bool) ≤ 2 ^ (w + 1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, pow_succ]; omega
  let tag : (ι → F) → X × Bool → Option AuxStruct224 → F := fun x j k =>
    k.elim (r x j.1 + bif j.2 then 1 else 0) (T x j.1)
  let val : (ι → F) → X × Bool → Kv → F := fun x j => bif j.2 then o x j.1 else v x j.1
  have h_step_2330 : ∀ j k, aux_sym_9419 (tag · j k) := by
    rintro ⟨z, c⟩ (_ | k)
    · obtain ⟨i, ψ, hψ⟩ := hr z
      exact ⟨i, fun a => ψ a + bif c then 1 else 0, fun x => by simp [tag, hψ]⟩
    · exact hT z k
  have aux_sym_1515 : ∀ j k, aux_sym_9419 (val · j k) := by
    rintro ⟨z, (_ | _)⟩ k
    · exact aux_sym_6589 z k
    · exact ho z k
  have H := aux_lem_30474 ι (X × Bool) (Option AuxStruct224) Kv (w + 1) tag val hct h_step_2330 aux_sym_1515
  refine ⟨_, aux_lem_18852 H (le_of_eq (by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; ring)), fun x hM => aux_eq_lem_4920 ?_⟩
  have key : ∀ z c z' c', tag x (z, c) = tag x (z', c') ↔
      T x z = T x z' ∧ r x z + (bif c then 1 else 0) = r x z' + (bif c' then 1 else 0) := by
    intro z c z' c'
    constructor
    · intro e
      exact ⟨funext fun k => congrFun e (some k), congrFun e none⟩
    · rintro ⟨e1, e2⟩
      funext k
      cases k
      exacts [e2, congrFun e1 _]
  have a1 : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  constructor
  · intro H z
    have hz := (hM z _).2 rfl
    simpa [val] using H (z, true) (φ x z, false) ((key ..).2 ⟨hz.1, by simpa using (a1 _ _).2 hz.2⟩)
  · rintro H ⟨z, c⟩ ⟨z', c'⟩ e
    obtain ⟨e1, e2⟩ := (key ..).1 e
    cases c <;> cases c' <;> simp only [Bool.cond_false, Bool.cond_true, add_zero] at e2
    · rw [hM.aux_sym_1626 e1 e2]
    · have : z = φ x z' := (hM z' z).1 ⟨e1.symm, (a1 _ _).1 e2.symm⟩
      simp [val, H z', ← this]
    · have : z' = φ x z := (hM z z').1 ⟨e1, (a1 _ _).1 e2⟩
      simp [val, H z, ← this]
    · rw [hM.aux_sym_1626 e1 (add_right_cancel e2)]

end
end aux_sym_4249.AuxNs385.AuxNs135
