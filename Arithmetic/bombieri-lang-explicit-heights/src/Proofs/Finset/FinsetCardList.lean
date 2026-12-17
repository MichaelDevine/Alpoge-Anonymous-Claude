module

public import Proofs.Finset.FinsetCardOptionLe3
public import Proofs.Matrix.MatrixExpFinsetLe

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
  | g :: aux_sym_7356, A, B, a => if aux_sym_6565 E g A B a then some (g a) else aux_decl_719 aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B) a

variable {E g A B} {aux_sym_7356 : List (Equiv.Perm J)} {a a' s : J}

lemma aux_iff_lem_314 : auxDef_3972 E g A B a = 1 ↔ A a = 1 ∧ ¬ aux_sym_6565 E g A B a := by
  by_cases h : aux_sym_6565 E g A B a
  · simp [auxDef_3972, h, h.1]
  · simp [auxDef_3972, h]

lemma aux_iff_lem_1508 : auxDef_12016 E g A B s = 1 ↔ B s = 1 ∧ ¬ aux_sym_6565 E g A B (g.symm s) := by
  by_cases h : aux_sym_6565 E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [auxDef_12016, h, this]
  · simp [auxDef_12016, h]

lemma aux_eq_lem_13581 (h : aux_sym_6565 E g A B a) : aux_decl_719 E (g :: aux_sym_7356) A B a = some (g a) := by simp [aux_decl_719, h]
lemma aux_eq_lem_10895 (h : ¬ aux_sym_6565 E g A B a) : aux_decl_719 E (g :: aux_sym_7356) A B a = aux_decl_719 E aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B) a := by
  simp [aux_decl_719, h]

lemma aux_eq_lem_5584 (h : aux_decl_719 E aux_sym_7356 A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction aux_sym_7356 generalizing A B with
  | nil => exact absurd h nofun
  | cons g aux_sym_7356 ih =>
    by_cases c : aux_sym_6565 E g A B a
    · obtain rfl := Option.some.inj ((aux_eq_lem_13581 c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((aux_eq_lem_10895 c).symm.trans h)
      exact ⟨(aux_iff_lem_314.1 h1).1, (aux_iff_lem_1508.1 h2).1, h3⟩

lemma aux_eq_lem_10813 (h : aux_sym_6565 E g A B a) : aux_decl_719 E aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (aux_iff_lem_314.1 (aux_eq_lem_5584 e).1).2 h

lemma aux_eq_lem_2037 (h : aux_decl_719 E aux_sym_7356 A B a = some s) (h' : aux_decl_719 E aux_sym_7356 A B a' = some s) : a = a' := by
  induction aux_sym_7356 generalizing A B with
  | nil => exact absurd h nofun
  | cons g aux_sym_7356 ih =>
    have aux_sym_10858 : ∀ {a a'}, aux_sym_6565 E g A B a → ¬ aux_sym_6565 E g A B a' → aux_decl_719 E (g :: aux_sym_7356) A B a = some s →
        aux_decl_719 E (g :: aux_sym_7356) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((aux_eq_lem_13581 c).symm.trans h)
      exact (aux_iff_lem_1508.1 (aux_eq_lem_5584 ((aux_eq_lem_10895 c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : aux_sym_6565 E g A B a <;> by_cases c' : aux_sym_6565 E g A B a'
    · rw [aux_eq_lem_13581 c] at h
      rw [aux_eq_lem_13581 c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (aux_sym_10858 c c' h)
    · exact absurd h (aux_sym_10858 c' c h')
    · exact ih ((aux_eq_lem_10895 c).symm.trans h) ((aux_eq_lem_10895 c').symm.trans h')

lemma aux_ne_lem_15 (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : aux_decl_719 E aux_sym_7356 A B a = none)
    (h' : ∀ a', aux_decl_719 E aux_sym_7356 A B a' ≠ some s) : ∀ g ∈ aux_sym_7356, g a ≠ s := by
  induction aux_sym_7356 generalizing A B with
  | nil => exact nofun
  | cons g aux_sym_7356 ih =>
    have c : ¬ aux_sym_6565 E g A B a := fun c => absurd ((aux_eq_lem_13581 c).symm.trans h) nofun
    have c' : ¬ aux_sym_6565 E g A B (g.symm s) := fun c => h' _ ((aux_eq_lem_13581 c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (aux_iff_lem_314.2 ⟨ha, c⟩)
      (aux_iff_lem_1508.2 ⟨hs, c'⟩) ((aux_eq_lem_10895 c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (aux_eq_lem_10895 (aux_iff_lem_314.1 (aux_eq_lem_5584 n).1).2).trans n

lemma aux_ne_lem_41 : (aux_sym_294 (aux_decl_719 E (g :: aux_sym_7356) A B a ≠ none) : F) =
    aux_sym_294 (aux_sym_6565 E g A B a) + aux_sym_294 (aux_decl_719 E aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B) a ≠ none) := by
  by_cases c : aux_sym_6565 E g A B a
  · simp [aux_eq_lem_13581 c, aux_eq_lem_10813 c, c]
  · simp [aux_eq_lem_10895 c, c]

lemma aux_lem_14009 [Fintype J] (u : J → F) : aux_sym_864 (fun _ => 1) (aux_decl_719 E (g :: aux_sym_7356) A B) u (some s) =
    aux_sym_294 (aux_sym_6565 E g A B (g.symm s)) * u (g.symm s) +
      aux_sym_864 (fun _ => 1) (aux_decl_719 E aux_sym_7356 (auxDef_3972 E g A B) (auxDef_12016 E g A B)) u (some s) := by
  rw [← sum_eq_lem_921 (g.symm s) fun a => aux_sym_294 (aux_sym_6565 E g A B a) * u a, aux_sym_864, aux_sym_864, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : aux_sym_6565 E g A B a
  · simp [aux_eq_lem_13581 c, aux_eq_lem_10813 c, c, Equiv.eq_symm_apply]
  · simp [aux_eq_lem_10895 c, c]
end

lemma card_lem_127 {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → aux_sym_7418}
    (h : ∀ k, aux_sym_5976 s fun x : ι ⊕ κ → F => aux_sym_294 (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : aux_sym_5976 s' Φ) :
    aux_sym_5976 (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  aux_sym_6047.use (aux_lem_33111 (card_lem_107 h) fun _ => aux_eq_lem_4920 funext_iff) h'

lemma eq_of_finset_lem_236 {aux_sym_5781 : Type} (L : Finset aux_sym_5781) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → aux_sym_5781 → F},
    aux_sym_9419 o → aux_sym_9419 a → aux_sym_9419 b → (∀ t, aux_sym_9419 (f · t)) → (∀ t, aux_sym_9419 (f' · t)) →
    aux_sym_5976 (129 * #L + 1) fun x => aux_sym_294 (o x = aux_sym_294 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => aux_lem_33111 (aux_sym_8141 ho ha hb fun o a b => o = aux_sym_294 (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.aux_sym_353 (.inr ())) (ha.aux_sym_9758 .inl) (hb.aux_sym_9758 .inl) (fun t => (hf t).aux_sym_9758 .inl)
      fun t => (hf' t).aux_sym_9758 .inl
    have step := aux_lem_27554 (ι := ι ⊕ Unit) (ho.aux_sym_9758 .inl) (.aux_sym_353 (.inr ())) ((hf t).aux_sym_9758 .inl) ((hf' t).aux_sym_9758 .inl)
      fun o w c c' => o = w * aux_sym_294 (c = c')
    refine (card_lem_127 (G := fun x _ => aux_sym_294 (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, aux_eq_lem_2442, forall_mem_insert]
    exact congrArg (fun p => aux_sym_294 (o x = aux_sym_294 p)) (propext (by tauto))

variable {J aux_sym_5781 Kv : Type} [Fintype J] [Fintype aux_sym_5781] [Fintype Kv]

lemma card_ne_of_list_lem (aux_sym_7356 : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → aux_sym_5781 → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, aux_sym_9419 (A · a)) → (∀ s, aux_sym_9419 (B · s)) → (∀ a, aux_sym_9419 (m · a)) →
    (∀ a t, aux_sym_9419 (f · a t)) → (∀ s t, aux_sym_9419 (f' · s t)) → (∀ a v, aux_sym_9419 (u · a v)) → (∀ s v, aux_sym_9419 (o · s v)) →
    aux_sym_5976 ((400 * aux_sym_7356.length + 1) * (card J * (card aux_sym_5781 + card Kv + 1))) fun x =>
      aux_sym_294 ((∀ a, m x a = aux_sym_294 (aux_decl_719 (fun a s => ∀ t, f x a t = f' x s t) aux_sym_7356 (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = aux_sym_864 (fun _ => 1) (aux_decl_719 (fun a s => ∀ t, f x a t = f' x s t) aux_sym_7356 (A x) (B x))
          (u x · v) (some s)) := by
  induction aux_sym_7356 with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (aux_lem_26413 (card_lem_107 fun a => aux_sym_8141 (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (card_lem_107 fun p : J × Kv => aux_sym_8141 (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card aux_sym_5781)]
    · simp [aux_decl_719, aux_sym_864]
  | cons g aux_sym_7356 ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have aux_sym_6542 : ∀ {φ : (ι → F) → F}, aux_sym_9419 φ →
        aux_sym_9419 fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.aux_sym_9758 fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, aux_sym_9419 fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .aux_sym_353 _
    have aux_sym_8281 := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _)
      (fun a t => aux_sym_6542 (hf a t)) (fun s t => aux_sym_6542 (hf' s t)) (fun a v => aux_sym_6542 (hu a v)) fun _ _ => .aux_sym_353 _
    have update := card_lem_127 (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact aux_lem_18852 (aux_sym_8141 (.aux_sym_353 _) (aux_sym_6542 (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact aux_lem_18852 (aux_sym_8141 (.aux_sym_353 _) (aux_sym_6542 (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact aux_lem_18852 (aux_sym_8141 (.aux_sym_353 _) (aux_sym_6542 (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact aux_lem_27554 (.aux_sym_353 _) (aux_sym_6542 (ho s v)) (hh (g.symm s)) (aux_sym_6542 (hu (g.symm s) v)) fun w c h y => w = c + h * y) aux_sym_8281
    have round := card_lem_127 (G := fun x a => aux_sym_294 (aux_sym_6565 (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => aux_lem_33111 (eq_of_finset_lem_236 univ (.aux_sym_353 (.inr a)) ((hA a).aux_sym_9758 .inl) ((hB (g a)).aux_sym_9758 .inl)
        (fun t => (hf a t).aux_sym_9758 .inl) fun t => (hf' (g a) t).aux_sym_9758 .inl) fun x => by simp [aux_sym_6565]) update
    refine round.mono ?_ fun x => aux_eq_lem_4920 ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card aux_sym_5781), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, aux_ne_lem_41, aux_lem_14009, flip]
    rfl

end FinsetCardNs2

open FinsetCardNs2 in
theorem card_option_le_lem_10 : ∃ c, ∀ (J aux_sym_5781 Kv : Type) [Fintype J] [Fintype aux_sym_5781] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option aux_sym_5781 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : aux_sym_5781 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      aux_sym_5976 (c * q ^ 2 * card J * (card aux_sym_5781 + card Kv + 1)) fun x : Bool × J × Option aux_sym_5781 ⊕ J ⊕ Bool × J × Kv → F =>
        aux_sym_294 ((∀ a, x (.inr (.inl a)) = aux_sym_294 (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = aux_sym_864 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J aux_sym_5781 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := finset_card_lt_lem_5 (J := J) q
  refine ⟨fun k => aux_decl_719 (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => aux_eq_lem_2037, fun k a s => aux_eq_lem_5584,
    fun k γ => ?_, ?_⟩
  · by_contra aux_sym_7269
    rw [not_or, not_le, not_le] at aux_sym_7269
    obtain ⟨r, a, ha, hs⟩ := hg _ _ aux_sym_7269.1 aux_sym_7269.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, aux_sym_7098⟩ := mem_filter.1 hs
    refine aux_ne_lem_15 ?_ ?_ ?_ a3 aux_sym_7098 (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine aux_lem_18852 (card_ne_of_list_lem (List.ofFn g) (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _) (fun _ => .aux_sym_353 _) (fun _ _ => .aux_sym_353 _)
      (fun _ _ => .aux_sym_353 _) (fun _ _ => .aux_sym_353 _) fun _ _ => .aux_sym_353 _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end aux_sym_4249.AuxNs385
