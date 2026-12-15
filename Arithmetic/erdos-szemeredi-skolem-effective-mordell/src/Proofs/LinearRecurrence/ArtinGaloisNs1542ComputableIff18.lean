import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

namespace LinearRecurrenceNs142.ArtinGaloisNs1542

open Nat.Partrec LinearRecurrenceNatNs8

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem computable_iff_lem_18 {p : A → Prop} (hp : REPred p) :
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

theorem linear_recurrence_exists_of_computable_lem_4 {q : A × ℕ → Prop} (hq : ComputablePred q) : REPred fun a => ∃ n, q (a, n) := by
  classical
  have h : Partrec fun a => Nat.rfind fun n => Part.some (decide (q (a, n))) :=
    Partrec.rfind hq.decide.partrec
  refine h.dom_re.of_eq fun a => Nat.rfind_dom.trans ?_
  simp

theorem computable_exists_lem_44 {q : A × B → Prop} (hq : ComputablePred q) : REPred fun a => ∃ b, q (a, b) := by
  have hP : ComputablePred fun x : A × ℕ =>
      ∃ b ∈ (Encodable.decode x.2 : Option B).toList, q (x.1, b) :=
    computable_exists_lem_16 (r := fun (x : A × ℕ) b => q (x.1, b))
      (computable_eq_lem_722 hq (g := fun y : (A × ℕ) × B => (y.1.1, y.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  refine (linear_recurrence_exists_of_computable_lem_4 hP).of_eq fun a => ⟨fun ⟨_, b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ?_⟩
  exact ⟨Encodable.encode b, b, by simp, h⟩

theorem linear_recurrence_eq_lem_754 {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∧ q a := by
  obtain ⟨P, h1, h2, h3⟩ := computable_iff_lem_18 hp
  obtain ⟨Q, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := computable_iff_lem_18 hq
  refine (linear_recurrence_exists_of_computable_lem_4 (computable_eq_lem_1214 h1 linear_recurrence_eq_lem_486)).of_eq fun a => ?_
  rw [h3, linear_recurrence_eq_lem_320]
  exact ⟨fun ⟨n, h, k⟩ => ⟨⟨n, h⟩, n, k⟩, fun ⟨⟨n, h⟩, n', k⟩ =>
    ⟨max n n', h2 _ _ _ (le_max_left _ _) h, linear_recurrence_eq_lem_500 _ _ _ (le_max_right _ _) k⟩⟩

theorem linear_recurrence_eq_lem_550 {p q : A → Prop} (hp : REPred p) (hq : REPred q) : REPred fun a => p a ∨ q a := by
  obtain ⟨P, h1, -, h3⟩ := computable_iff_lem_18 hp
  obtain ⟨Q, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_320⟩ := computable_iff_lem_18 hq
  refine (linear_recurrence_exists_of_computable_lem_4 (computable_eq_lem_870 h1 linear_recurrence_eq_lem_486)).of_eq fun a => ?_
  rw [h3, linear_recurrence_eq_lem_320, exists_or]

theorem linear_recurrence_eq_of_computable_lem_44 {p : A → Prop} (hp : REPred p) {g : B → A} (hg : Computable g) :
    REPred fun b => p (g b) :=
  Partrec.comp hp hg

theorem linear_recurrence_exists_lem_22 {p : A × B → Prop} (hp : REPred p) : REPred fun a => ∃ b, p (a, b) := by
  obtain ⟨P, h1, -, h3⟩ := computable_iff_lem_18 hp
  refine (computable_exists_lem_44 (computable_eq_lem_722 h1 (g := fun x : A × B × ℕ => ((x.1, x.2.1), x.2.2))
    (by fun_prop))).of_eq fun a => ?_
  simp [h3]

theorem linear_recurrence_mem_of_computable_lem_8 {p : A × B → Prop} (hp : REPred p) {l : A → List B} (hl : Computable l) :
    REPred fun a => ∀ b ∈ l a, p (a, b) := by
  obtain ⟨P, h1, h2, h3⟩ := computable_iff_lem_18 hp
  have h : ComputablePred fun x : A × ℕ => ∀ b ∈ l x.1, P ((x.1, b), x.2) :=
    computable_mem_lem_4 (r := fun (x : A × ℕ) b => P ((x.1, b), x.2))
      (computable_eq_lem_722 h1 (g := fun y : (A × ℕ) × B => ((y.1.1, y.2), y.1.2)) (by fun_prop)) (by fun_prop)
  refine (linear_recurrence_exists_of_computable_lem_4 h).of_eq fun a => ⟨fun ⟨n, hn⟩ b hb => (h3 _).2 ⟨n, hn b hb⟩, ?_⟩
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

theorem linear_recurrence_eq_lem_106 {ι : Type} [Finite ι] {r : ι → A → Prop} (hr : ∀ i, REPred (r i)) :
    REPred fun a => ∀ i, r i a := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, REPred fun a => ∀ i ∈ s, r i a from
    (this Finset.univ).of_eq fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (computable_eq_lem_590 (const 0) (const 0)).to_re.of_eq fun _ => by simp
  | insert i s _ ih => exact (linear_recurrence_eq_lem_754 (hr i) ih).of_eq fun _ => by simp

theorem computable_prop_lem_112 {r : A × B → Prop} (hr : REPred r) (h : ∀ a, ∃ b, r (a, b)) :
    ∃ f : A → B, Computable f ∧ ∀ a, r (a, f a) := by
  classical
  obtain ⟨P, h1, -, h3⟩ := computable_iff_lem_18 hr
  let Q : A → ℕ → Prop := fun a n =>
    ∃ b ∈ (Encodable.decode n : Option (B × ℕ)).toList, P ((a, b.1), b.2)
  have hQ : ComputablePred fun x : A × ℕ => Q x.1 x.2 :=
    computable_exists_lem_16 (r := fun (x : A × ℕ) (b : B × ℕ) => P ((x.1, b.1), b.2))
      (computable_eq_lem_722 h1 (g := fun y : (A × ℕ) × B × ℕ => ((y.1.1, y.2.1), y.2.2)) (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, Q a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    obtain ⟨n, hn⟩ := (h3 _).1 hb
    exact ⟨Encodable.encode (b, n), (b, n), by simp, hn⟩
  choose f linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using fun a => Nat.find_spec (ex a)
  have hf : Computable f := Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hQ ex)).of_eq fun a => by simpa using linear_recurrence_eq_lem_486 a)
  exact ⟨fun a => (f a).1, by fun_prop, fun a => (h3 _).2 ⟨_, linear_recurrence_eq_lem_500 a⟩⟩

def IsLinearRecurrenceIffPred {C : Type} (l : List C) (n : ℕ) : List (List C) :=
  (fun L => l.flatMap fun a => L.map fun x => a :: x)^[n] [[]]

theorem linear_recurrence_iff_lem_106 {C : Type} {l : List C} {n : ℕ} {x : List C} :
    x ∈ IsLinearRecurrenceIffPred l n ↔ x.length = n ∧ ∀ a ∈ x, a ∈ l := by
  induction n generalizing x with
  | zero => cases x <;> simp [IsLinearRecurrenceIffPred]
  | succ n ih =>
    have : IsLinearRecurrenceIffPred l (n + 1) = l.flatMap fun a => (IsLinearRecurrenceIffPred l n).map fun x => a :: x := by
      simp [IsLinearRecurrenceIffPred, Function.iterate_succ_apply']
    rw [this]
    cases x with
    | nil => simp
    | cons a x => simp [ih]; tauto

@[fun_prop] theorem computable_eq_lem_944 {l : A → List B} {n : A → ℕ} (hl : Computable l)
    (hn : Computable n) : Computable fun a => IsLinearRecurrenceIffPred (l a) (n a) :=
  iterate (h := fun a (L : List (List B)) => (l a).flatMap fun b => L.map fun x => b :: x)
    (by fun_prop) hn (const _)

end LinearRecurrenceNs142.ArtinGaloisNs1542
