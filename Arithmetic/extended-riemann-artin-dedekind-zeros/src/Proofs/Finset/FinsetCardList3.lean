module

public import Proofs.Finset.FinsetCardOptionLe7
public import Proofs.Finset.ExpFinsetCardLe5

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

namespace FinsetCardNs2
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def aux_sym_6565 (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def auxDef_3972 (a : J) : F := A a + aux_sym_294 (aux_sym_6565 E g A B a)
def auxDef_12016 (s : J) : F := B s + aux_sym_294 (aux_sym_6565 E g A B (g.symm s))
def aux_decl_719 : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: aux_sym_7356, A, B, a =>
    if aux_sym_6565 E g A B a then some (g a) else aux_decl_719 aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B) a

variable {E g A B} {aux_sym_7356 : List (Equiv.Perm J)} {a a' s : J}

lemma aux_iff_lem_314 : auxDef_3972 E g A B a = 1 ↔ A a = 1 ∧ ¬ aux_sym_6565 E g A B a := by
  by_cases h : aux_sym_6565 E g A B a <;> simp [auxDef_3972, h]
  all_goals simp [h.1]

lemma aux_iff_lem_1508 : auxDef_12016 E g A B s = 1 ↔ B s = 1 ∧ ¬ aux_sym_6565 E g A B (g.symm s) := by
  by_cases h : aux_sym_6565 E g A B (g.symm s) <;> simp [auxDef_12016, h]
  all_goals simp [(by simpa using h.2.1 : B s = 1)]

lemma aux_eq_lem_13581 (h : aux_sym_6565 E g A B a) : aux_decl_719 E (g :: aux_sym_7356) A B a = some (g a) := by simp [aux_decl_719, h]
lemma aux_eq_lem_10895 (h : ¬ aux_sym_6565 E g A B a) :
    aux_decl_719 E (g :: aux_sym_7356) A B a = aux_decl_719 E aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B) a := by simp [aux_decl_719, h]

lemma aux_eq_lem_5584 (h : aux_decl_719 E aux_sym_7356 A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction aux_sym_7356 generalizing A B with
  | nil => simp [aux_decl_719] at h
  | cons g aux_sym_7356 ih =>
    by_cases hh : aux_sym_6565 E g A B a
    · rw [aux_eq_lem_13581 hh] at h; cases h; exact hh
    · rw [aux_eq_lem_10895 hh] at h
      obtain ⟨h1, h2, h3⟩ := ih (A := _) (B := _) h
      exact ⟨(aux_iff_lem_314.1 h1).1, (aux_iff_lem_1508.1 h2).1, h3⟩

lemma aux_eq_lem_10813 (h : aux_sym_6565 E g A B a) : aux_decl_719 E aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B) a = none := by
  rcases e : aux_decl_719 E aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B) a with _ | s
  · rfl
  · exact ((aux_iff_lem_314.1 (aux_eq_lem_5584 e).1).2 h).elim

lemma aux_eq_lem_2037 (h : aux_decl_719 E aux_sym_7356 A B a = some s) (h' : aux_decl_719 E aux_sym_7356 A B a' = some s) : a = a' := by
  induction aux_sym_7356 generalizing A B with
  | nil => simp [aux_decl_719] at h
  | cons g aux_sym_7356 ih =>
    by_cases ha : aux_sym_6565 E g A B a <;> by_cases ha' : aux_sym_6565 E g A B a'
    · rw [aux_eq_lem_13581 ha] at h; rw [aux_eq_lem_13581 ha'] at h'
      exact g.injective (Option.some_injective _ (h.trans h'.symm))
    · rw [aux_eq_lem_13581 ha] at h; cases h; rw [aux_eq_lem_10895 ha'] at h'
      exact ((aux_iff_lem_1508.1 (aux_eq_lem_5584 h').2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [aux_eq_lem_13581 ha'] at h'; cases h'; rw [aux_eq_lem_10895 ha] at h
      exact ((aux_iff_lem_1508.1 (aux_eq_lem_5584 h).2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [aux_eq_lem_10895 ha] at h; rw [aux_eq_lem_10895 ha'] at h'
      exact ih (A := _) (B := _) h h'

lemma aux_ne_lem_15 (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : aux_decl_719 E aux_sym_7356 A B a = none)
    (h' : ∀ a', aux_decl_719 E aux_sym_7356 A B a' ≠ some s) : ∀ g ∈ aux_sym_7356, g a ≠ s := by
  induction aux_sym_7356 generalizing A B with
  | nil => simp
  | cons g aux_sym_7356 ih =>
    have hn : ¬ aux_sym_6565 E g A B a := fun hh => by rw [aux_eq_lem_13581 hh] at h; cases h
    rw [aux_eq_lem_10895 hn] at h
    have hs' : ¬ aux_sym_6565 E g A B (g.symm s) := fun hh =>
      h' (g.symm s) (by rw [aux_eq_lem_13581 hh, Equiv.apply_symm_apply])
    rintro g' (_ | ⟨_, hg'⟩)
    · intro q; subst q; exact hn (by unfold aux_sym_6565; exact ⟨ha, hs, e⟩)
    · refine ih (A := auxDef_3972 E g A B) (B := auxDef_12016 E g A B) (aux_iff_lem_314.2 ⟨ha, hn⟩)
        (aux_iff_lem_1508.2 ⟨hs, hs'⟩) h (fun a' q => ?_) g' hg'
      by_cases ha' : aux_sym_6565 E g A B a'
      · rw [aux_eq_lem_10813 ha'] at q; cases q
      · exact h' a' (by rw [aux_eq_lem_10895 ha']; exact q)

lemma aux_ne_lem_41 : (aux_sym_294 (aux_decl_719 E (g :: aux_sym_7356) A B a ≠ none) : F) =
    aux_sym_294 (aux_sym_6565 E g A B a) + aux_sym_294 (aux_decl_719 E aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B) a ≠ none) := by
  by_cases hh : aux_sym_6565 E g A B a <;> simp [aux_eq_lem_13581, aux_eq_lem_10895, aux_eq_lem_10813, hh]

lemma aux_lem_14009 [Fintype J] (u : J → F) : aux_sym_864 (fun _ => 1) (aux_decl_719 E (g :: aux_sym_7356) A B) u (some s) =
    aux_sym_294 (aux_sym_6565 E g A B (g.symm s)) * u (g.symm s) +
      aux_sym_864 (fun _ => 1) (aux_decl_719 E aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B)) u (some s) := by
  simp only [aux_sym_864]
  rw [← sum_eq_lem_921 (g.symm s) fun j => (aux_sym_294 (aux_sym_6565 E g A B j) : F) * u j, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : aux_sym_6565 E g A B j <;> simp [aux_eq_lem_13581, aux_eq_lem_10895, aux_eq_lem_10813, hh, Equiv.eq_symm_apply]
end

lemma card_lem_127 {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → aux_sym_7418}
    (h : ∀ k, aux_sym_5976 s fun x : ι ⊕ κ → F => aux_sym_294 (x (.inr k) = G (fun i => x (.inl i)) k))
    (h' : aux_sym_5976 s' Φ) : aux_sym_5976 (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) := by
  exact aux_sym_6047.use (g := G) (aux_lem_33111 (card_lem_107 h) fun _ => aux_eq_lem_4920 funext_iff) h'

lemma eq_of_finset_lem_236 {aux_sym_5781 : Type} (L : Finset aux_sym_5781) : ∀ {ι : Type} {o a b : (ι → F) → F}
    {f f' : (ι → F) → aux_sym_5781 → F}, aux_sym_9419 o → aux_sym_9419 a → aux_sym_9419 b → (∀ t, aux_sym_9419 (f · t)) → (∀ t, aux_sym_9419 (f' · t)) →
    aux_sym_5976 (129 * #L + 1) fun x => aux_sym_294 (o x = aux_sym_294 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι o a b f f' ho ha hb _ _
    exact (aux_sym_8141 ho ha hb fun o a b => o = aux_sym_294 (a = 1 ∧ b = 1)).mono (by simp)
      fun x => aux_eq_lem_4920 (by simp)
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    refine (card_lem_127 (κ := Unit) (G := fun x _ => aux_sym_294 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t))
      (fun _ => ih (aux_sym_9419.aux_sym_353 _) (ha.aux_sym_9758 Sum.inl) (hb.aux_sym_9758 Sum.inl) (fun t => (hf t).aux_sym_9758 Sum.inl)
        fun t => (hf' t).aux_sym_9758 Sum.inl)
      (aux_lem_27554 (ho.aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 (.inr ())) ((hf t).aux_sym_9758 Sum.inl) ((hf' t).aux_sym_9758 Sum.inl)
        fun o w c c' => o = w * aux_sym_294 (c = c'))).mono
      (by simp [card_insert_of_notMem ht] <;> omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, aux_eq_lem_2442]
    congr 2
    exact aux_eq_lem_4920 (by rw [forall_mem_insert]; tauto)

variable {J aux_sym_5781 Kv : Type} [Fintype J] [Fintype aux_sym_5781] [Fintype Kv]

lemma card_ne_of_list_lem (aux_sym_7356 : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F}
    {f f' : (ι → F) → J → aux_sym_5781 → F} {u o : (ι → F) → J → Kv → F}, (∀ a, aux_sym_9419 (A · a)) →
    (∀ s, aux_sym_9419 (B · s)) → (∀ a, aux_sym_9419 (m · a)) → (∀ a t, aux_sym_9419 (f · a t)) → (∀ s t, aux_sym_9419 (f' · s t)) →
    (∀ a v, aux_sym_9419 (u · a v)) → (∀ s v, aux_sym_9419 (o · s v)) →
    aux_sym_5976 ((400 * aux_sym_7356.length + 1) * (card J * (card aux_sym_5781 + card Kv + 1))) fun x =>
      aux_sym_294 ((∀ a, m x a = aux_sym_294 (aux_decl_719 (fun a s => ∀ t, f x a t = f' x s t) aux_sym_7356 (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v =
          aux_sym_864 (fun _ => 1) (aux_decl_719 (fun a s => ∀ t, f x a t = f' x s t) aux_sym_7356 (A x) (B x)) (u x · v)
            (some s)) := by
  induction aux_sym_7356 with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    exact (aux_lem_26413 (card_lem_107 fun a => aux_sym_8141 (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (card_lem_107 fun s => card_lem_107 fun v => aux_sym_8141 (ho s v) (ho s v) (ho s v) fun c _ _ => c = 0)).mono
      (by simp only [List.length_nil]; nlinarith [Nat.zero_le (card J * card aux_sym_5781)])
      fun x => by simp [aux_decl_719, aux_sym_864]
  | cons g aux_sym_7356 ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have key : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    refine (card_lem_127 (κ := J)
      (G := fun x a => aux_sym_294 (aux_sym_6565 (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => aux_lem_33111 (eq_of_finset_lem_236 univ (aux_sym_9419.aux_sym_353 (Sum.inr a))
        ((hA a).aux_sym_9758 Sum.inl) ((hB (g a)).aux_sym_9758 Sum.inl) (fun t => (hf a t).aux_sym_9758 Sum.inl)
        fun t => (hf' (g a) t).aux_sym_9758 Sum.inl) fun x => by simp [aux_sym_6565])
      (card_lem_127 (s := 128) (G := fun (y : ι ⊕ J → F) => let x := fun i => y (.inl i)
          Sum.elim (Sum.elim (fun a => A x a + y (.inr a)) fun s => B x s + y (.inr (g.symm s)))
            (Sum.elim (fun a => m x a + y (.inr a)) fun p : J × Kv =>
              o x p.1 p.2 + y (.inr (g.symm p.1)) * u x (g.symm p.1) p.2))
        (fun k => ?_) (ih (fun a => aux_sym_9419.aux_sym_353 (.inr (.inl (.inl a))))
          (fun s => aux_sym_9419.aux_sym_353 (.inr (.inl (.inr s))))
          (fun a => aux_sym_9419.aux_sym_353 (.inr (.inr (.inl a)))) (fun a t => ((hf a t).aux_sym_9758 Sum.inl).aux_sym_9758 Sum.inl)
          (fun s t => ((hf' s t).aux_sym_9758 Sum.inl).aux_sym_9758 Sum.inl)
          (fun a v => ((hu a v).aux_sym_9758 Sum.inl).aux_sym_9758 Sum.inl)
          fun s v => aux_sym_9419.aux_sym_353 (.inr (.inr (.inr (s, v))))))).mono ?_ fun x => ?_
    · rcases k with (a | s) | a | ⟨s, v⟩
      · exact aux_lem_18852 (aux_sym_8141 (aux_sym_9419.aux_sym_353 _) (((hA a).aux_sym_9758 Sum.inl).aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 _)
          fun c a h => c = a + h) (by norm_num)
      · exact aux_lem_18852 (aux_sym_8141 (aux_sym_9419.aux_sym_353 _) (((hB s).aux_sym_9758 Sum.inl).aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 _)
          fun c b h => c = b + h) (by norm_num)
      · exact aux_lem_18852 (aux_sym_8141 (aux_sym_9419.aux_sym_353 _) (((hm a).aux_sym_9758 Sum.inl).aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 _)
          fun c a h => c = a + h) (by norm_num)
      · exact aux_lem_27554 (aux_sym_9419.aux_sym_353 _) (((ho s v).aux_sym_9758 Sum.inl).aux_sym_9758 Sum.inl) (aux_sym_9419.aux_sym_353 _)
          (((hu (g.symm s) v).aux_sym_9758 Sum.inl).aux_sym_9758 Sum.inl) fun c o h w => c = o + h * w
    · simp only [List.length_cons, Fintype.card_sum, Fintype.card_prod, card_univ]
      nlinarith [Nat.zero_le (card J * card aux_sym_5781), Nat.zero_le (card J * card Kv)]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      refine aux_eq_lem_4920 (and_congr (forall_congr' fun a => ?_)
        (forall_congr' fun s => forall_congr' fun v => ?_))
      · rw [aux_ne_lem_41]; exact key _ _ _
      · rw [aux_lem_14009]; exact key _ _ _

end FinsetCardNs2

open FinsetCardNs2 in
theorem card_option_le_lem_10 : ∃ c, ∀ (J aux_sym_5781 Kv : Type) [Fintype J] [Fintype aux_sym_5781] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option aux_sym_5781 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : aux_sym_5781 → F),
        q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤
          card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤
          card J) ∧
      aux_sym_5976 (c * q ^ 2 * card J * (card aux_sym_5781 + card Kv + 1))
        fun x : Bool × J × Option aux_sym_5781 ⊕ J ⊕ Bool × J × Kv → F =>
        aux_sym_294 ((∀ a, x (.inr (.inl a)) = aux_sym_294 (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = aux_sym_864 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J aux_sym_5781 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := finset_card_lt_lem_5 (J := J) q
  refine ⟨fun k => aux_decl_719 (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) (fun s => k (true, s, none)), fun k a b s h h' => aux_eq_lem_2037 h h',
    fun k a s h => aux_eq_lem_5584 h, fun k γ => ?_, ?_⟩
  · by_contra! hc
    obtain ⟨r, a, ha, hs⟩ := hg _ _ hc.1 hc.2
    simp only [mem_filter, mem_univ, true_and] at ha hs
    exact aux_ne_lem_15 (a := a) (s := g r a) ha.1
      hs.1 (fun t => (ha.2.1 t).trans (hs.2.1 t).symm) ha.2.2 hs.2.2 (g r) (by simp) rfl
  · have h2 := Nat.le_mul_of_pos_left (card J * (card aux_sym_5781 + card Kv + 1)) (Nat.one_le_pow 2 q hq)
    refine (card_ne_of_list_lem (ι := Bool × J × Option aux_sym_5781 ⊕ J ⊕ Bool × J × Kv) (List.ofFn g)
      (fun a => aux_sym_9419.aux_sym_353 (.inl (false, a, none))) (fun s => aux_sym_9419.aux_sym_353 (.inl (true, s, none)))
      (fun a => aux_sym_9419.aux_sym_353 (.inr (.inl a))) (fun a t => aux_sym_9419.aux_sym_353 (.inl (false, a, some t)))
      (fun s t => aux_sym_9419.aux_sym_353 (.inl (true, s, some t))) (fun a v => aux_sym_9419.aux_sym_353 (.inr (.inr (false, a, v))))
      fun s v => aux_sym_9419.aux_sym_353 (.inr (.inr (true, s, v)))).mono ?_ fun _ => rfl
    rw [List.length_ofFn]; nlinarith

end
end aux_sym_4249.AuxNs385
