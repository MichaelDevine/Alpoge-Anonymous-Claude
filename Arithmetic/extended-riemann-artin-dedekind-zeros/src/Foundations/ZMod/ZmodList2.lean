module
public import Foundations.Finset.FinsetList
public import Mathlib.Algebra.CharP.Two

@[expose] public section

namespace aux_sym_6343.AuxNs1204
open aux_sym_10366
set_option linter.unusedSectionVars false

abbrev aux_sym_4262 (u : ℕ) := List (zmodDef u × Fin u)
def aux_sym_13 {u} (b : ZMod 2) (p : zmodDef u) : zmodDef (u + 1) := Fin.cons b p
def lift {u} (L : aux_sym_4262 u) : aux_sym_4262 (u + 1) := L.map fun l => (aux_sym_13 0 l.1, l.2.succ)
def aux_decl_418 : ∀ u, aux_sym_4262 u
  | 0 => []
  | u + 1 => (aux_sym_13 1 0, 0) :: lift (aux_decl_418 u)
def aux_decl_249 : ∀ u, aux_sym_4262 u
  | 0 => []
  | u + 1 => lift (aux_decl_249 u) ++ (aux_sym_13 1 1, 0) :: lift (aux_decl_418 u)
def auxDef_8249 : ∀ u, aux_sym_4262 u
  | 0 => []
  | u + 1 => (aux_sym_13 1 1, 0) :: lift (auxDef_8249 u)
def val : ∀ {u}, zmodDef u → ℕ
  | 0, _ => 0
  | u + 1, p => (p 0).val * 2 ^ u + val (Fin.tail p)

variable {u : ℕ} {α β : Type} [LinearOrder α] [LinearOrder β] {key : α → β}

private lemma aux_sym_7884 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide

lemma aux_eq_lem_828 (a b) (p q : zmodDef u) : aux_sym_13 a p + aux_sym_13 b q = aux_sym_13 (a + b) (p + q) := by
  funext i; induction i using Fin.cases <;> simp [aux_sym_13]
lemma aux_lem_26691 {P : zmodDef (u + 1) → Prop} (h0 : ∀ p, P (aux_sym_13 0 p)) (h1 : ∀ p, P (aux_sym_13 1 p)) (p) : P p := by
  rw [← Fin.cons_self_tail p]
  rcases aux_sym_7884 (p 0) with h | h <;> rw [h]
  exacts [h0 _, h1 _]
lemma aux_sym_3942 (p : zmodDef u) : val (aux_sym_13 0 p) = val p := by
  simp [val, aux_sym_13]
lemma aux_sym_1604 (p : zmodDef u) : val (aux_sym_13 1 p) = 2 ^ u + val p := by
  simp [val, aux_sym_13, show (1 : ZMod 2).val = 1 from rfl]
lemma zmod_eq_zero_lem_6 : (1 + 1 : ZMod 2) = 0 := by
  decide
lemma aux_lem_319 (p : zmodDef u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => simp [val]
  | succ u ih =>
    rw [show (1 : zmodDef (u + 1)) = aux_sym_13 1 1 from (Fin.cons_self_tail 1).symm]
    induction p using aux_lem_26691 with
    | h0 p => rw [aux_eq_lem_828, zero_add, aux_sym_3942, aux_sym_1604, pow_succ]; have := ih p; omega
    | h1 p => rw [aux_eq_lem_828, zmod_eq_zero_lem_6, aux_sym_3942, aux_sym_1604, pow_succ]; have := ih p; omega
lemma aux_sym_290 : val (0 : zmodDef u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => rw [show (0 : zmodDef (u + 1)) = aux_sym_13 0 0 from (Fin.cons_self_tail 0).symm, aux_sym_3942, ih]

noncomputable def aux_sym_338 : aux_sym_4262 u → (zmodDef u → α) → zmodDef u → α
  | [], it => it
  | l :: L, it => aux_sym_338 L (auxDef_1534 l it)
lemma aux_eq_lem_14342 (L L' : aux_sym_4262 u) (it : zmodDef u → α) : aux_sym_338 (L ++ L') it = aux_sym_338 L' (aux_sym_338 L it) := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => exact ih _
lemma aux_lem_13407 (L L' : aux_sym_4262 u) (it : zmodDef u → α) (h : AuxNs184 key (L ++ L') it) :
    AuxNs184 key L' (aux_sym_338 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma aux_eq_lem_16325 (l : zmodDef u × Fin u) (it : zmodDef (u + 1) → α) (b) :
    (fun p => auxDef_1534 (aux_sym_13 0 l.1, l.2.succ) it (aux_sym_13 b p)) = auxDef_1534 l fun p => it (aux_sym_13 b p) := by
  funext p
  simp only [auxDef_1534, aux_eq_lem_828, add_zero, show aux_sym_13 b p l.2.succ = p l.2 from Fin.cons_succ _ _ _]
lemma aux_eq_lem_6999 (L : aux_sym_4262 u) (it : zmodDef (u + 1) → α) (b p) :
    aux_sym_338 (lift L) it (aux_sym_13 b p) = aux_sym_338 L (fun p => it (aux_sym_13 b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih =>
    simp only [lift, List.map_cons, aux_sym_338] at ih ⊢
    rw [ih, aux_eq_lem_16325]
lemma aux_lem_4850 (L : aux_sym_4262 u) (it : zmodDef (u + 1) → α) (b) (h : AuxNs184 key (lift L) it) :
    AuxNs184 key L fun p => it (aux_sym_13 b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    refine And.intro (fun p hp => ?_) (by rw [← aux_eq_lem_16325]; exact ih _ h.2)
    have := h.1 (aux_sym_13 b p); simp only [aux_eq_lem_828, add_zero] at this; exact this hp
lemma aux_sym_10407 (x p : zmodDef u) (it : zmodDef (u + 1) → α) :
    auxDef_1534 (aux_sym_13 1 x, 0) it (aux_sym_13 0 p) = min (it (aux_sym_13 0 p)) (it (aux_sym_13 1 (p + x))) := by
  have h0 : aux_sym_13 0 p 0 = 0 := Fin.cons_zero _ _
  simp only [auxDef_1534]; rw [h0, if_pos rfl, aux_eq_lem_828, zero_add]
lemma aux_sym_6716 (x p : zmodDef u) (it : zmodDef (u + 1) → α) :
    auxDef_1534 (aux_sym_13 1 x, 0) it (aux_sym_13 1 p) = max (it (aux_sym_13 1 p)) (it (aux_sym_13 0 (p + x))) := by
  have h0 : aux_sym_13 1 p 0 = 1 := Fin.cons_zero _ _
  simp only [auxDef_1534]; rw [h0, if_neg (by decide), aux_eq_lem_828, zmod_eq_zero_lem_6]

lemma aux_lem_7664 (l) (it : zmodDef u → α) (p) : ∃ q, auxDef_1534 l it p = it q := by
  unfold auxDef_1534
  split_ifs
  · rcases min_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
  · rcases max_choice (it p) (it (p + l.1)) with h | h <;> exact ⟨_, h⟩
lemma aux_eq_lem_6834 (L : aux_sym_4262 u) (it : zmodDef u → α) (p) : ∃ q, aux_sym_338 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, hq⟩ := ih (auxDef_1534 l it)
    obtain ⟨r, hr⟩ := aux_lem_7664 l it q
    exact ⟨r, hq.trans hr⟩
lemma aux_eq_lem_6993 (L : aux_sym_4262 u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : zmodDef u → α) (p) :
    ∃ q, it p = aux_sym_338 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    have hl := hL l (by simp)
    have e : p + l.1 + l.1 = p := funext fun i => by simp [add_assoc, CharTwo.add_self_eq_zero]
    obtain ⟨r, hr⟩ : ∃ r, auxDef_1534 l it r = it p := by
      rcases le_total (it p) (it (p + l.1)) with h' | h' <;> rcases aux_sym_7884 (p l.2) with h | h <;>
        [use p; use p + l.1; use p + l.1; use p] <;> simp +decide [auxDef_1534, h, hl, h', e]
    obtain ⟨q, hq⟩ := ih (fun l' h' => hL l' (by simp [h'])) (auxDef_1534 l it) r
    exact ⟨q, hr.symm.trans hq⟩

def AuxNs221 (it : zmodDef u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def auxDef_9505 (it : zmodDef u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma aux_decl_351 {L : aux_sym_4262 u} (ih : ∀ it : zmodDef u → α, auxDef_9505 it → AuxNs221 (aux_sym_338 L it)) (it : zmodDef (u + 1) → α)
    (h0 : auxDef_9505 fun p => it (aux_sym_13 0 p)) (h1 : auxDef_9505 fun p => it (aux_sym_13 1 p))
    (h : ∀ t p q, t ≤ it (aux_sym_13 0 p) → t ≤ it (aux_sym_13 1 q)) : AuxNs221 (aux_sym_338 (lift L) it) := by
  intro P Q hPQ
  induction P using aux_lem_26691 <;> induction Q using aux_lem_26691 <;>
    simp only [aux_eq_lem_6999, aux_sym_3942, aux_sym_1604] at hPQ ⊢ <;> rename_i p q
  · exact ih _ h0 p q hPQ
  · obtain ⟨p', hp⟩ := aux_eq_lem_6834 L (fun p => it (aux_sym_13 0 p)) p
    obtain ⟨q', hq⟩ := aux_eq_lem_6834 L (fun p => it (aux_sym_13 1 p)) q
    rw [hp, hq]; exact h _ p' q' le_rfl
  · have := aux_lem_319 q; omega
  · exact ih _ h1 p q (by omega)

lemma aux_lem_20247 (u) : ∀ it : zmodDef u → α, auxDef_9505 it → AuxNs221 (aux_sym_338 (aux_decl_418 u) it) := by
  induction u with
  | zero => intro it _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hb
    simp only [aux_decl_418, aux_sym_338]
    refine aux_decl_351 ih _ ?_ ?_ ?_ <;> simp only [aux_sym_10407, aux_sym_6716, add_zero]
    rotate_right
    · intro t p q hpq
      rcases hb t with ⟨a, b, hS | hS⟩ <;>
        simp only [le_min_iff, le_max_iff, hS, aux_sym_3942, aux_sym_1604] at hpq ⊢ <;>
        have := aux_lem_319 p <;> have := aux_lem_319 q <;> omega
    all_goals
      intro t
      rcases hb t with ⟨a, b, hS | hS⟩ <;> simp only [le_min_iff, le_max_iff, hS, aux_sym_3942, aux_sym_1604] <;>
        by_cases h1 : 2 ^ u ≤ a <;> by_cases h2 : b ≤ 2 ^ u <;>
        first
        | exact ⟨a, b - 2 ^ u, .inl fun p => by have := aux_lem_319 p; omega⟩
        | exact ⟨a, b - 2 ^ u, .inr fun p => by have := aux_lem_319 p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inl fun p => by have := aux_lem_319 p; omega⟩
        | exact ⟨a - 2 ^ u, b - 2 ^ u, .inr fun p => by have := aux_lem_319 p; omega⟩
        | exact ⟨a, b, .inl fun p => by have := aux_lem_319 p; omega⟩
        | exact ⟨a, b, .inr fun p => by have := aux_lem_319 p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inl fun p => by have := aux_lem_319 p; omega⟩
        | exact ⟨b - 2 ^ u, a, .inr fun p => by have := aux_lem_319 p; omega⟩

lemma AuxNs221.aux_sym_7575 {it : zmodDef u → α} (h : AuxNs221 it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases hex : ∃ n p, val p = n ∧ t ≤ it p
  · refine ⟨Nat.find hex, fun p => ⟨fun hp => Nat.find_min' hex ⟨p, rfl, hp⟩, fun hp => ?_⟩⟩
    obtain ⟨p0, h0, ht⟩ := Nat.find_spec hex
    exact ht.trans (h p0 p (by omega))
  · refine ⟨2 ^ u, fun p => ⟨fun hp => (hex ⟨_, p, rfl, hp⟩).elim, fun hp => ?_⟩⟩
    have := aux_lem_319 p; omega

lemma aux_lem_3924 (u) : ∀ it : zmodDef u → α, AuxNs221 (aux_sym_338 (aux_decl_249 u) it) := by
  induction u with
  | zero => intro it p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    simp only [aux_decl_249, aux_eq_lem_14342, aux_sym_338]
    refine aux_decl_351 (aux_lem_20247 u) _ ?_ ?_ ?_ <;> simp only [aux_sym_10407, aux_sym_6716, aux_eq_lem_6999] <;> intro t <;>
      obtain ⟨a, ha⟩ := (ih fun p => it (aux_sym_13 0 p)).aux_sym_7575 t <;>
      obtain ⟨b, hb⟩ := (ih fun p => it (aux_sym_13 1 p)).aux_sym_7575 t <;>
      simp only [le_min_iff, le_max_iff, ha, hb]
    · exact ⟨a, 2 ^ u - b, .inl fun p => by have := aux_lem_319 p; omega⟩
    · exact ⟨2 ^ u - a, b, .inr fun p => by have := aux_lem_319 p; omega⟩
    · intro p q hpq
      have := aux_lem_319 p; have := aux_lem_319 q; omega

lemma aux_eq_lem_11196 (hk : Monotone key) (u) : ∀ it : zmodDef u → α, AuxNs221 it → AuxNs184 key (auxDef_8249 u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => intro it _ _ p q _; rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it hs hp
    simp only [auxDef_8249, AuxNs184] at hp
    obtain ⟨h1, hp⟩ := hp
    have hfix : auxDef_1534 (aux_sym_13 1 1, 0) it = it := by
      funext P
      induction P using aux_lem_26691 with
      | h0 p =>
        rw [aux_sym_10407, min_eq_left (hs _ _ ?_)]; rw [aux_sym_3942, aux_sym_1604]; have := aux_lem_319 p; omega
      | h1 p =>
        rw [aux_sym_6716, max_eq_left (hs _ _ ?_)]; rw [aux_sym_3942, aux_sym_1604]; have := aux_lem_319 (p + 1); omega
    rw [hfix] at hp
    have hh (b : ZMod 2) := ih (fun p => it (aux_sym_13 b p))
      (fun p q h => hs _ _ (by simpa [val, aux_sym_13] using h)) (aux_lem_4850 _ _ b hp)
    have cross p q (hk' : key (it (aux_sym_13 0 p)) = key (it (aux_sym_13 1 q))) : it (aux_sym_13 0 p) = it (aux_sym_13 1 q) := by
      have h0 := aux_lem_319 (0 : zmodDef u); have := aux_lem_319 p
      rw [zero_add, aux_sym_290] at h0
      have aux_sym_5336 := hk (hs (aux_sym_13 0 p) (aux_sym_13 0 1) (by rw [aux_sym_3942, aux_sym_3942]; omega))
      have aux_sym_5555 := hk (hs (aux_sym_13 0 1) (aux_sym_13 1 0) (by rw [aux_sym_3942, aux_sym_1604]; omega))
      have aux_sym_3657 := hk (hs (aux_sym_13 1 0) (aux_sym_13 1 q) (by rw [aux_sym_1604, aux_sym_1604, aux_sym_290]; omega))
      have aux_sym_878 := h1 (aux_sym_13 0 1)
      rw [aux_eq_lem_828, zero_add, show (1 + 1 : zmodDef u) = 0 from funext fun _ => zmod_eq_zero_lem_6] at aux_sym_878
      rw [hh 0 p 1 (by order), aux_sym_878 (by order), hh 1 0 q (by order)]
    intro P Q hPQ
    induction P using aux_lem_26691 <;> induction Q using aux_lem_26691
    exacts [hh 0 _ _ hPQ, cross _ _ hPQ, (cross _ _ hPQ.symm).symm, hh 1 _ _ hPQ]

private lemma aux_eq_lem_4460 (u) : (∀ l ∈ aux_decl_418 u, l.1 l.2 = 1) ∧ ∀ l ∈ aux_decl_249 u, l.1 l.2 = 1 := by
  induction u <;> simp only [aux_decl_418, aux_decl_249, lift, List.forall_mem_map, List.forall_mem_cons,
    List.forall_mem_append, aux_sym_13, Fin.cons_succ, Fin.cons_zero] at * <;> simp_all

theorem aux_lem_6369 : aux_sym_10366.listDef_35 := by
  have hm : ∀ u, (aux_decl_418 u).length = u ∧ (auxDef_8249 u).length = u := fun u => by
    induction u <;> simp_all [aux_decl_418, auxDef_8249, lift]
  have hs : ∀ u, (aux_decl_249 u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp_all [aux_decl_249, lift]; nlinarith
  intro u
  refine ⟨aux_decl_249 u ++ auxDef_8249 u, by simp [hm]; nlinarith [hs u], ?_⟩
  intro α β _ _ key hk it
  constructor
  · intro hp p q hpq
    have hinj := aux_eq_lem_11196 hk u _ (aux_lem_3924 u it) (aux_lem_13407 _ _ _ hp)
    obtain ⟨p', hp'⟩ := aux_eq_lem_6993 _ (aux_eq_lem_4460 u).2 it p
    obtain ⟨q', hq'⟩ := aux_eq_lem_6993 _ (aux_eq_lem_4460 u).2 it q
    rw [hp', hq'] at hpq ⊢; exact hinj _ _ hpq
  · intro h
    suffices ∀ (L : aux_sym_4262 u) (it : zmodDef u → α), (∀ p q, key (it p) = key (it q) → it p = it q) →
        AuxNs184 key L it from this _ _ h
    intro L
    induction L with
    | nil => intros; trivial
    | cons l L ih =>
      intro it h
      refine And.intro (fun p => h _ _) (ih _ fun p q => ?_)
      obtain ⟨p', hp⟩ := aux_lem_7664 l it p
      obtain ⟨q', hq⟩ := aux_lem_7664 l it q
      rw [hp, hq]; exact h _ _

end aux_sym_6343.AuxNs1204
