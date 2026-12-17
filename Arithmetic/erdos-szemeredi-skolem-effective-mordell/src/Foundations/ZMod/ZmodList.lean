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
lemma aux_eq_lem_828 (a b) (p q : zmodDef u) : aux_sym_13 a p + aux_sym_13 b q = aux_sym_13 (a + b) (p + q) := by
  ext i; cases i using Fin.cases <;> rfl
lemma aux_lem_26691 {P : zmodDef (u + 1) → Prop} (h0 : ∀ p, P (aux_sym_13 0 p)) (h1 : ∀ p, P (aux_sym_13 1 p)) (p) : P p := by
  have : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
lemma aux_sym_3942 (p : zmodDef u) : val (aux_sym_13 0 p) = val p := by simp [val, aux_sym_13]
lemma aux_sym_1604 (p : zmodDef u) : val (aux_sym_13 1 p) = 2 ^ u + val p := by simp [val, aux_sym_13, ZMod.val_one]
lemma zmod_eq_zero_lem_6 : (1 + 1 : ZMod 2) = 0 := by decide
lemma aux_lem_319 (p : zmodDef u) : val (p + 1) + val p + 1 = 2 ^ u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e : (1 : zmodDef (u + 1)) = aux_sym_13 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using aux_lem_26691 <;> simp only [e, aux_eq_lem_828, zmod_eq_zero_lem_6, zero_add, aux_sym_3942, aux_sym_1604, pow_succ] <;>
      grind
lemma aux_sym_290 : val (0 : zmodDef u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih

noncomputable def aux_sym_338 : aux_sym_4262 u → (zmodDef u → α) → zmodDef u → α
  | [], it => it
  | l :: L, it => aux_sym_338 L (auxDef_1534 l it)
lemma aux_eq_lem_14342 (L L' : aux_sym_4262 u) (it : zmodDef u → α) : aux_sym_338 (L ++ L') it = aux_sym_338 L' (aux_sym_338 L it) := by
  induction L generalizing it <;> simp [aux_sym_338, *]
lemma aux_lem_13407 (L L' : aux_sym_4262 u) (it : zmodDef u → α) (h : AuxNs184 key (L ++ L') it) :
    AuxNs184 key L' (aux_sym_338 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
lemma aux_eq_lem_16325 (l : zmodDef u × Fin u) (it : zmodDef (u + 1) → α) (b) :
    (fun p => auxDef_1534 (aux_sym_13 0 l.1, l.2.succ) it (aux_sym_13 b p)) = auxDef_1534 l fun p => it (aux_sym_13 b p) := by
  ext p; simp only [auxDef_1534, aux_eq_lem_828, add_zero]; rfl
lemma aux_eq_lem_6999 (L : aux_sym_4262 u) (it : zmodDef (u + 1) → α) (b p) :
    aux_sym_338 (lift L) it (aux_sym_13 b p) = aux_sym_338 L (fun p => it (aux_sym_13 b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [aux_sym_338, ← aux_eq_lem_16325]; exact ih _
lemma aux_lem_4850 (L : aux_sym_4262 u) (it : zmodDef (u + 1) → α) (b) (h : AuxNs184 key (lift L) it) :
    AuxNs184 key L fun p => it (aux_sym_13 b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [aux_eq_lem_828, add_zero] using h.1 (aux_sym_13 b p), aux_eq_lem_16325 l it b ▸ ih _ h.2⟩
lemma aux_sym_10407 (x p : zmodDef u) (it : zmodDef (u + 1) → α) :
    auxDef_1534 (aux_sym_13 1 x, 0) it (aux_sym_13 0 p) = min (it (aux_sym_13 0 p)) (it (aux_sym_13 1 (p + x))) := by
  simp only [auxDef_1534, aux_eq_lem_828, zero_add]; exact if_pos rfl
lemma aux_sym_6716 (x p : zmodDef u) (it : zmodDef (u + 1) → α) :
    auxDef_1534 (aux_sym_13 1 x, 0) it (aux_sym_13 1 p) = max (it (aux_sym_13 1 p)) (it (aux_sym_13 0 (p + x))) := by
  simp only [auxDef_1534, aux_eq_lem_828, zmod_eq_zero_lem_6]; exact if_neg (one_ne_zero (α := ZMod 2))

lemma aux_lem_7664 (l) (it : zmodDef u → α) (p) : ∃ q, auxDef_1534 l it p = it q := by
  unfold auxDef_1534; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
lemma aux_eq_lem_6834 (L : aux_sym_4262 u) (it : zmodDef u → α) (p) : ∃ q, aux_sym_338 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (auxDef_1534 l it); exact (aux_lem_7664 l it q).imp fun _ => e.trans
lemma aux_eq_lem_6993 (L : aux_sym_4262 u) (hL : ∀ l ∈ L, l.1 l.2 = 1) (it : zmodDef u → α) (p) :
    ∃ q, it p = aux_sym_338 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩ : ∃ q, it p = auxDef_1534 l it q := by
      have e : p + l.1 + l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have : ∀ a : ZMod 2, a + 1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p + l.1)
      simp only [auxDef_1534, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q

def AuxNs221 (it : zmodDef u → α) : Prop := ∀ p q, val p ≤ val q → it p ≤ it q
def auxDef_9505 (it : zmodDef u → α) : Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)

lemma aux_decl_351 {L : aux_sym_4262 u} (ih : ∀ it : zmodDef u → α, auxDef_9505 it → AuxNs221 (aux_sym_338 L it)) (it : zmodDef (u + 1) → α)
    (h0 : auxDef_9505 fun p => it (aux_sym_13 0 p)) (h1 : auxDef_9505 fun p => it (aux_sym_13 1 p))
    (h : ∀ t p q, t ≤ it (aux_sym_13 0 p) → t ≤ it (aux_sym_13 1 q)) : AuxNs221 (aux_sym_338 (lift L) it) := by
  intro p q
  induction p using aux_lem_26691 with
  | h0 p =>
    induction q using aux_lem_26691 with
    | h0 q => simpa only [aux_sym_3942, aux_eq_lem_6999] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := aux_eq_lem_6834 L (fun p => it (aux_sym_13 0 p)) p
      obtain ⟨_, e'⟩ := aux_eq_lem_6834 L (fun p => it (aux_sym_13 1 p)) q
      rw [aux_eq_lem_6999, aux_eq_lem_6999, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using aux_lem_26691 with
    | h0 q => rw [aux_sym_3942, aux_sym_1604]; have := aux_lem_319 q; omega
    | h1 q => simpa only [aux_sym_1604, aux_eq_lem_6999, add_le_add_iff_left] using ih _ h1 p q

lemma aux_lem_20247 (u) : ∀ it : zmodDef u → α, auxDef_9505 it → AuxNs221 (aux_sym_338 (aux_decl_418 u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key : ∀ a b, ∃ a' b', (∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2 ^ u, (a ≤ v ∧ v < b ∨ a ≤ 2 ^ u + v ∧ 2 ^ u + v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2 ^ u ≤ a
      · exact ⟨a - 2 ^ u, b - 2 ^ u, Or.inl (by omega)⟩
      by_cases b ≤ 2 ^ u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b - 2 ^ u, a, Or.inr (by omega)⟩
    have lt : ∀ p : zmodDef u, val p < 2 ^ u := fun p => by have := aux_lem_319 p; omega
    refine aux_decl_351 ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [aux_sym_10407, aux_sym_6716, add_zero, le_min_iff, le_max_iff, H, aux_sym_3942, aux_sym_1604]
    · exact ⟨a, b - 2 ^ u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b - 2 ^ u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega

lemma AuxNs221.aux_sym_7575 {it : zmodDef u → α} (h : AuxNs221 it) (t : α) : ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e : ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2 ^ u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := aux_lem_319 p; omega)⟩

lemma aux_lem_3924 (u) : ∀ it : zmodDef u → α, AuxNs221 (aux_sym_338 (aux_decl_249 u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [aux_decl_249, aux_eq_lem_14342]
    refine aux_decl_351 (aux_lem_20247 u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (aux_sym_13 0 p)).aux_sym_7575 t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (aux_sym_13 1 p)).aux_sym_7575 t <;>
      simp only [aux_sym_10407, aux_sym_6716, le_min_iff, le_max_iff, aux_eq_lem_6999, A, B]
    · exact ⟨a, 2 ^ u - b, Or.inl fun p => by have := aux_lem_319 p; omega⟩
    · exact ⟨2 ^ u - a, b, Or.inr fun p => by have := aux_lem_319 p; omega⟩
    · have := aux_lem_319 p; have := aux_lem_319 q; omega

lemma aux_eq_lem_11196 (hk : Monotone key) (u) : ∀ it : zmodDef u → α, AuxNs221 it → AuxNs184 key (auxDef_8249 u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le : ∀ p q, it (aux_sym_13 0 p) ≤ it (aux_sym_13 1 q) := fun p q => h _ _ (by
      rw [aux_sym_3942, aux_sym_1604]; have := aux_lem_319 p; omega)
    rw [show auxDef_1534 (aux_sym_13 1 1, 0) it = it from funext (aux_lem_26691 (fun p => by rw [aux_sym_10407, min_eq_left (le ..)])
      fun p => by rw [aux_sym_6716, max_eq_left (le ..)])] at h2
    have aux_sym_6713 := ih _ (fun p q e => h _ _ (by rwa [aux_sym_3942, aux_sym_3942])) (aux_lem_4850 _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [aux_sym_1604, aux_sym_1604]; omega)) (aux_lem_4850 _ _ 1 h2)
    have cr : ∀ p q, key (it (aux_sym_13 0 p)) = key (it (aux_sym_13 1 q)) → it (aux_sym_13 0 p) = it (aux_sym_13 1 q) :=
      fun p q e => by
        have a := hk (h (aux_sym_13 0 p) (aux_sym_13 0 (0 + 1)) (by
          rw [aux_sym_3942, aux_sym_3942]; have := aux_lem_319 p; have := aux_lem_319 (0 : zmodDef u); rw [aux_sym_290] at this
          omega))
        have b := hk (le (0 + 1) 0)
        have c := hk (h (aux_sym_13 1 0) (aux_sym_13 1 q) (by rw [aux_sym_1604, aux_sym_1604, aux_sym_290]; omega))
        have d := h1 (aux_sym_13 1 0)
        simp only [aux_eq_lem_828, zmod_eq_zero_lem_6] at d
        exact (aux_sym_6713 _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact aux_lem_26691 (fun p => aux_lem_26691 (aux_sym_6713 p) (cr p)) fun p =>
      aux_lem_26691 (fun q e => (cr q p e.symm).symm) (g1 p)

theorem aux_lem_6369 : aux_sym_10366.listDef_35 := by
  intro u
  have lm : ∀ u, (aux_decl_418 u).length = u := fun u => by induction u <;> simp [aux_decl_418, lift, *]
  have aux_sym_4565 : ∀ u, (auxDef_8249 u).length = u := fun u => by induction u <;> simp [auxDef_8249, lift, *]
  have aux_sym_2767 : ∀ u, (aux_decl_249 u).length ≤ u ^ 2 := fun u => by
    induction u <;> simp [aux_decl_249, lift, lm]; nlinarith
  have aux_sym_2124 : ∀ {u} {L : aux_sym_4262 u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have aux_sym_10539 : ∀ u, ∀ l ∈ aux_decl_418 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [aux_decl_418]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, aux_sym_2124 ih⟩
  have aux_sym_4233 : ∀ u, ∀ l ∈ aux_decl_249 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [aux_decl_249]
    | succ u ih => exact List.forall_mem_append.2 ⟨aux_sym_2124 ih, List.forall_mem_cons.2 ⟨rfl, aux_sym_2124 (aux_sym_10539 u)⟩⟩
  refine ⟨aux_decl_249 u ++ auxDef_8249 u, by rw [List.length_append, aux_sym_4565]; nlinarith [aux_sym_2767 u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := aux_eq_lem_6993 _ (aux_sym_4233 u) it p; obtain ⟨q, e'⟩ := aux_eq_lem_6993 _ (aux_sym_4233 u) it q
    rw [e, e']; exact aux_eq_lem_11196 hk u _ (aux_lem_3924 u it) (aux_lem_13407 _ _ _ h) p q
  · induction aux_decl_249 u ++ auxDef_8249 u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := aux_lem_7664 l it p; obtain ⟨q, e'⟩ := aux_lem_7664 l it q
      rw [e, e']; exact h p q

end aux_sym_6343.AuxNs1204
