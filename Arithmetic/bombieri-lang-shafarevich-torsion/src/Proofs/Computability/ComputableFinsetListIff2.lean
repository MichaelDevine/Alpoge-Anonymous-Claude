import Proofs.Computability.PrimeComputableFinset2

namespace aux_sym_9224.AuxNs3469

open Nat.Partrec aux_sym_7783

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem aux_lem_17221 {p : A → Prop} (hp : REPred p) :
    ∃ q : A × ℕ → Prop, ComputablePred q ∧ (∀ a n n', n ≤ n' → q (a, n) → q (a, n')) ∧
      ∀ a, p a ↔ ∃ n, q (a, n) := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hp
  have hd : ∀ a, (c.eval (Encodable.encode a)).Dom ↔ p a := by
    intro a
    rw [hc]
    simp [Part.dom_iff_mem, Part.mem_assert_iff]
  refine ⟨fun x => (Code.evaln x.2 c (Encodable.encode x.1)).isSome = true, ?_, ?_, ?_⟩
  · exact ComputablePred.computable_iff.2 ⟨_, Primrec.to_comp (Primrec.option_isSome.comp
      (Code.primrec_evaln.comp ((Primrec.snd.pair (Primrec.const c)).pair
        (Primrec.encode.comp Primrec.fst)))), rfl⟩
  · intro a n n' h h'
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h'
    exact Option.isSome_iff_exists.2 ⟨y, Code.evaln_mono h hy⟩
  · intro a
    rw [← hd, Part.dom_iff_mem]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨t, ht⟩ := Code.evaln_complete.1 hy
      exact ⟨t, Option.isSome_iff_exists.2 ⟨y, ht⟩⟩
    · rintro ⟨t, ht⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ht
      exact ⟨y, Code.evaln_sound hy⟩

theorem aux_exists_lem_551 {q : A × ℕ → Prop} (hq : ComputablePred q) : REPred fun a => ∃ n, q (a, n) := by
  classical
  have h : Partrec fun a => Nat.rfind fun n => Part.some (decide (q (a, n))) :=
    Partrec.rfind hq.decide.partrec
  refine h.dom_re.of_eq fun a => Nat.rfind_dom.trans ?_
  simp

theorem aux_exists_lem_440 {q : A × B → Prop} (hq : ComputablePred q) : REPred fun a => ∃ b, q (a, b) := by
  have hP : ComputablePred fun x : A × ℕ =>
      ∃ b ∈ (Encodable.decode x.2 : Option B).toList, q (x.1, b) :=
    aux_lem_10112 (r := fun (x : A × ℕ) b => q (x.1, b))
      (aux_lem_18339 hq (g := fun y : (A × ℕ) × B => (y.1.1, y.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  refine (aux_exists_lem_551 hP).of_eq fun a => ⟨fun ⟨_, b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ?_⟩
  exact ⟨Encodable.encode b, b, by simp, h⟩

theorem aux_lem_24742 {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∧ q a := by
  obtain ⟨P, h1, h2, h3⟩ := aux_lem_17221 hp
  obtain ⟨Q, aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := aux_lem_17221 hq
  refine (aux_exists_lem_551 (aux_lem_30575 h1 aux_sym_5336)).of_eq fun a => ?_
  rw [h3, aux_sym_3657]
  exact ⟨fun ⟨n, h, k⟩ => ⟨⟨n, h⟩, n, k⟩, fun ⟨⟨n, h⟩, n', k⟩ =>
    ⟨max n n', h2 _ _ _ (le_max_left _ _) h, aux_sym_5555 _ _ _ (le_max_right _ _) k⟩⟩

theorem aux_lem_18321 {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∨ q a := by
  obtain ⟨P, h1, -, h3⟩ := aux_lem_17221 hp
  obtain ⟨Q, aux_sym_5336, -, aux_sym_3657⟩ := aux_lem_17221 hq
  refine (aux_exists_lem_551 (aux_lem_21777 h1 aux_sym_5336)).of_eq fun a => ?_
  rw [h3, aux_sym_3657, exists_or]

theorem of_computable_lem_51 {p : A → Prop} (hp : REPred p) {g : B → A} (hg : Computable g) :
    REPred fun b => p (g b) :=
  Partrec.comp hp hg

theorem aux_exists_lem_63 {p : A × B → Prop} (hp : REPred p) : REPred fun a => ∃ b, p (a, b) := by
  obtain ⟨P, h1, -, h3⟩ := aux_lem_17221 hp
  refine (aux_exists_lem_440 (aux_lem_18339 h1 (g := fun x : A × B × ℕ => ((x.1, x.2.1), x.2.2))
    (by fun_prop))).of_eq fun a => ?_
  simp [h3]

theorem mem_of_computable_list_lem_7 {p : A × B → Prop} (hp : REPred p) {l : A → List B} (hl : Computable l) :
    REPred fun a => ∀ b ∈ l a, p (a, b) := by
  obtain ⟨P, h1, h2, h3⟩ := aux_lem_17221 hp
  have h : ComputablePred fun x : A × ℕ => ∀ b ∈ l x.1, P ((x.1, b), x.2) :=
    mem_of_computable_list_lem (r := fun (x : A × ℕ) b => P ((x.1, b), x.2))
      (aux_lem_18339 h1 (g := fun y : (A × ℕ) × B => ((y.1.1, y.2), y.1.2)) (by fun_prop)) (by fun_prop)
  refine (aux_exists_lem_551 h).of_eq fun a => ⟨fun ⟨n, hn⟩ b hb => (h3 _).2 ⟨n, hn b hb⟩, ?_⟩
  show (∀ b ∈ l a, p (a, b)) → ∃ n, ∀ b ∈ l a, P ((a, b), n)
  induction l a with
  | nil => exact fun _ => ⟨0, by simp⟩
  | cons b L ih =>
    intro H
    obtain ⟨n, hn⟩ := ih fun b hb => H b (List.mem_cons_of_mem _ hb)
    obtain ⟨n', hn'⟩ := (h3 _).1 (H b List.mem_cons_self)
    refine ⟨max n n', fun b' hb' => ?_⟩
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact h2 _ _ _ (le_max_right _ _) hn'
    · exact h2 _ _ _ (le_max_left _ _) (hn _ hb')

theorem aux_lem_3734 {ι : Type} [Finite ι] {r : ι → A → Prop} (hr : ∀ i, REPred (r i)) :
    REPred fun a => ∀ i, r i a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, REPred fun a => ∀ i ∈ s, r i a from
    (this Finset.univ).of_eq fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (aux_eq_lem_7371 (const 0) (const 0)).to_re.of_eq fun _ => by simp
  | insert i s _ ih => exact (aux_lem_24742 (hr i) ih).of_eq fun _ => by simp

theorem computable_lem_572 {r : A × B → Prop} (hr : REPred r) (h : ∀ a, ∃ b, r (a, b)) :
    ∃ f : A → B, Computable f ∧ ∀ a, r (a, f a) := by
  classical
  obtain ⟨P, h1, -, h3⟩ := aux_lem_17221 hr
  let Q : A → ℕ → Prop := fun a n =>
    ∃ b ∈ (Encodable.decode n : Option (B × ℕ)).toList, P ((a, b.1), b.2)
  have hQ : ComputablePred fun x : A × ℕ => Q x.1 x.2 :=
    aux_lem_10112 (r := fun (x : A × ℕ) (b : B × ℕ) => P ((x.1, b.1), b.2))
      (aux_lem_18339 h1 (g := fun y : (A × ℕ) × B × ℕ => ((y.1.1, y.2.1), y.2.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, Q a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    obtain ⟨n, hn⟩ := (h3 _).1 hb
    exact ⟨Encodable.encode (b, n), (b, n), by simp, hn⟩
  choose f aux_sym_5336 aux_sym_5555 using fun a => Nat.find_spec (ex a)
  have hf : Computable f := Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hQ ex)).of_eq fun a => by simpa using aux_sym_5336 a)
  exact ⟨fun a => (f a).1, by fun_prop, fun a => (h3 _).2 ⟨_, aux_sym_5555 a⟩⟩

def aux_sym_6779 {C : Type} (l : List C) (n : ℕ) : List (List C) :=
  (fun L => l.flatMap fun a => L.map fun x => a :: x)^[n] [[]]

theorem iff_of_list_lem_9 {C : Type} {l : List C} {n : ℕ} {x : List C} :
    x ∈ aux_sym_6779 l n ↔ x.length = n ∧ ∀ a ∈ x, a ∈ l := by
  induction n generalizing x with
  | zero => cases x <;> simp [aux_sym_6779]
  | succ n ih =>
    have : aux_sym_6779 l (n + 1) = l.flatMap fun a => (aux_sym_6779 l n).map fun x => a :: x := by
      simp [aux_sym_6779, Function.iterate_succ_apply']
    rw [this]
    cases x with
    | nil => simp
    | cons a x => simp [ih]; tauto

@[fun_prop] theorem computable_of_list_lem_23 {l : A → List B} {n : A → ℕ} (hl : Computable l)
    (hn : Computable n) : Computable fun a => aux_sym_6779 (l a) (n a) :=
  iterate (h := fun a (L : List (List B)) => (l a).flatMap fun b => L.map fun x => b :: x)
    (by fun_prop) hn (const _)

end aux_sym_9224.AuxNs3469
