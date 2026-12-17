import Mathlib

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.B.AuxNs1994
open Set

theorem aux_le_lem_57 {α : Type} {aux_sym_9729 : ℕ → α → Prop} {C : ℕ → ℕ} {O T : α → Set α} {P : α → Prop} {r : α → ℕ} {a : ℕ} (le : ∀ x, x ≤ C x)
    (aux_sym_1403 : ∀ {b b' Y}, b ≤ b' → aux_sym_9729 b Y → aux_sym_9729 b' Y) (aux_sym_3750 : ∀ b Z, aux_sym_9729 b Z → (O Z).Finite ∧ (O Z).ncard ≤ C b ∧ ∀ W ∈ O Z, aux_sym_9729 (C b) W)
    (st : ∀ b Y, a ≤ b → P Y → aux_sym_9729 b Y → T Y ⊆ O Y ∨ ∃ Z, aux_sym_9729 b Z ∧ (∀ W ∈ O Z, P W ∧ r W < r Y) ∧ T Y ⊆ ⋃ W ∈ O Z, T W) (d : ℕ) :
    ∀ b Y, a ≤ b → P Y → aux_sym_9729 b Y → r Y < d → (T Y).Finite ∧ (T Y).ncard ≤ C^[d] b ^ d ∧ ∀ W ∈ T Y, aux_sym_9729 (C^[d] b) W := by
  induction d with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro b Y l p c h
    have k : C b ≤ C^[d + 1] b := Function.id_le_iterate_of_id_le le d (C b)
    rcases st b Y l p c with s | ⟨Z, z, u, s⟩
    · obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_3750 b Y c
      exact ⟨f1.subset s, (ncard_le_ncard s f1).trans (f2.trans (k.trans (Nat.le_self_pow d.succ_ne_zero _))), fun W m => aux_sym_1403 k (aux_sym_2616 W (s m))⟩
    obtain ⟨f1, f2, aux_sym_2616⟩ := aux_sym_3750 b Z z
    have i := fun W m => ih _ W (l.trans (le b)) (u W m).1 (aux_sym_2616 W m) ((u W m).2.trans_le (Nat.le_of_lt_succ h))
    have f := f1.biUnion fun W m => (i W m).1
    refine ⟨f.subset s, (ncard_le_ncard s f).trans ?_, fun W m => let ⟨V, v, n⟩ := mem_iUnion₂.1 (s m); (i V v).2.2 W n⟩
    lift O Z to Finset α using f1 with t
    rw [ncard_coe_finset] at f2
    rw [pow_succ']
    exact (Finset.set_ncard_biUnion_le t T).trans ((Finset.sum_le_card_nsmul _ _ _ fun W m => (i W m).2.1).trans
      (Nat.mul_le_mul_right _ (f2.trans k)))

section
variable {A : Type} (aux_sym_995 aux_sym_5458 : Set A → Prop)
def aux_sym_8288 (W : Set A) : Prop := aux_sym_995 W ∧ W.Nonempty ∧ ∀ Y Z, aux_sym_995 Y → aux_sym_995 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def aux_sym_6987 (W : Set A) : ℕ := sSup {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, aux_sym_8288 aux_sym_995 (c i) ∧ c i ⊆ W}
def aux_sym_7769 (W : Set A) : ℤ := (sInf {n | ∃ S, aux_sym_5458 S ∧ W ⊆ S ∧ aux_sym_6987 aux_sym_995 S = n} : ℕ) - (aux_sym_6987 aux_sym_995 W : ℤ)
def AuxNs231 (V W : Set A) : Prop := aux_sym_8288 aux_sym_995 W ∧ W ⊆ V ∧ ∀ W', aux_sym_8288 aux_sym_995 W' → W ⊂ W' → W' ⊆ V → aux_sym_7769 aux_sym_995 aux_sym_5458 W < aux_sym_7769 aux_sym_995 aux_sym_5458 W'
end
def aux_decl_11 {A B : Type} (X : Set A) (τ : A → B) (Z : Set B) : Set A := {x ∈ X | τ x ∈ Z}

theorem aux_sym_369 {A B : Type} {X : Set A} {τ : A → B} {aux_sym_995 aux_sym_5458 : Set A → Prop} {h_step_21961 h_step_555 : Set B → Prop} {S : Set B}
    (aux_sym_9054 : ∀ Z, h_step_21961 Z → aux_sym_995 (aux_decl_11 X τ Z)) (up : ∀ Y, aux_sym_995 Y → ∃ Z, h_step_21961 Z ∧ Z ⊆ S ∧ aux_decl_11 X τ Z = Y)
    (h : ∀ Z Z', h_step_21961 Z → h_step_21961 Z' → Z ⊆ S → aux_decl_11 X τ Z ⊆ aux_decl_11 X τ Z' → Z ⊆ Z') (e0 : h_step_21961 ∅) (un : ∀ Y Z, h_step_21961 Y → h_step_21961 Z → h_step_21961 (Y ∪ Z))
    (sp : ∀ Y, aux_sym_5458 Y ↔ ∃ T, h_step_555 T ∧ T ⊆ S ∧ Y = aux_decl_11 X τ T) (hS : h_step_555 S) (c0 : ∀ T, h_step_555 T → h_step_21961 T)
    (s0 : ∀ W, aux_sym_8288 h_step_21961 W → ∃ T, IsLeast {T | h_step_555 T ∧ W ⊆ T} T) (aux_sym_6145 : ∀ W W', W ⊆ W' → aux_sym_6987 h_step_21961 W ≤ aux_sym_6987 h_step_21961 W')
    {V : Set B} (v1 : h_step_21961 V) (v2 : V ⊆ S) : {Y | AuxNs231 aux_sym_995 aux_sym_5458 (aux_decl_11 X τ V) Y} ⊆ aux_decl_11 X τ '' {W | AuxNs231 h_step_21961 h_step_555 V W} := by
  have aux_sym_1403 : ∀ {Z Z'}, Z ⊆ Z' → aux_decl_11 X τ Z ⊆ aux_decl_11 X τ Z' := fun u x m => ⟨m.1, u m.2⟩
  have lt : ∀ {Z Z'}, h_step_21961 Z → h_step_21961 Z' → Z ⊆ S → Z' ⊆ S → (aux_decl_11 X τ Z ⊂ aux_decl_11 X τ Z' ↔ Z ⊂ Z') := fun a b c d =>
    and_congr ⟨h _ _ a b c, aux_sym_1403⟩ (not_congr ⟨h _ _ b a d, aux_sym_1403⟩)
  have s1 : ∀ W, aux_sym_8288 h_step_21961 W → W ⊆ S → aux_sym_8288 aux_sym_995 (aux_decl_11 X τ W) := fun W w c =>
    ⟨aux_sym_9054 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 e0 c (fun y m => (u ⟨y, m⟩).elim) hx, fun Y Z y z u => by
      obtain ⟨Y, aux_sym_2778, -, rfl⟩ := up Y y
      obtain ⟨Z, aux_sym_7014, -, rfl⟩ := up Z z
      exact (w.2.2 Y Z aux_sym_2778 aux_sym_7014 (h W _ w.1 (un _ _ aux_sym_2778 aux_sym_7014) c fun x m => ⟨m.1, (u m).imp (·.2) (·.2)⟩)).imp aux_sym_1403 aux_sym_1403⟩
  have s2 : ∀ Y, aux_sym_8288 aux_sym_995 Y → ∃ W, aux_sym_8288 h_step_21961 W ∧ W ⊆ S ∧ aux_decl_11 X τ W = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.elim fun x m => ⟨_, m.2⟩, fun Y Z a b u => (y.2.2 _ _ (aux_sym_9054 Y a) (aux_sym_9054 Z b) fun x m =>
      (u m.2).imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)).imp (h _ _ w a c) (h _ _ w b c)⟩, c, rfl⟩
  have aux_sym_3558 : ∀ Z, h_step_21961 Z → Z ⊆ S → aux_sym_6987 aux_sym_995 (aux_decl_11 X τ Z) = aux_sym_6987 h_step_21961 Z := fun Z z c => congrArg sSup (Set.ext fun n =>
    ⟨fun ⟨k, aux_sym_5336, aux_sym_5555⟩ => by
      choose W aux_sym_3055 aux_sym_2416 aux_sym_9490 using fun i => s2 _ (aux_sym_5555 i).1
      exact ⟨W, fun i i' u => (lt (aux_sym_3055 i).1 (aux_sym_3055 i').1 (aux_sym_2416 i) (aux_sym_2416 i')).1 (by rw [aux_sym_9490, aux_sym_9490]; exact aux_sym_5336 u),
        fun i => ⟨aux_sym_3055 i, h _ _ (aux_sym_3055 i).1 z (aux_sym_2416 i) (by rw [aux_sym_9490]; exact (aux_sym_5555 i).2)⟩⟩,
    fun ⟨k, aux_sym_5336, aux_sym_5555⟩ => ⟨fun i => aux_decl_11 X τ (k i), fun i i' u => (lt (aux_sym_5555 i).1.1 (aux_sym_5555 i').1.1 ((aux_sym_5555 i).2.trans c)
      ((aux_sym_5555 i').2.trans c)).2 (aux_sym_5336 u), fun i => ⟨s1 _ (aux_sym_5555 i).1 ((aux_sym_5555 i).2.trans c), aux_sym_1403 (aux_sym_5555 i).2⟩⟩⟩)
  have aux_sym_3724 : ∀ W, aux_sym_8288 h_step_21961 W → W ⊆ S → aux_sym_7769 aux_sym_995 aux_sym_5458 (aux_decl_11 X τ W) = aux_sym_7769 h_step_21961 h_step_555 W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, aux_sym_9222⟩ := s0 W w
    have aux_sym_569 : T ⊆ S := aux_sym_9222 ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, aux_sym_5458 Y ∧ aux_decl_11 X τ W ⊆ Y ∧ aux_sym_6987 aux_sym_995 Y = n} (aux_sym_6987 h_step_21961 T) :=
      ⟨⟨_, (sp _).2 ⟨T, t1, aux_sym_569, rfl⟩, aux_sym_1403 t2, aux_sym_3558 T (c0 T t1) aux_sym_569⟩, by
        rintro _ ⟨Y, y, aux_sym_10939, rfl⟩
        obtain ⟨T', u1, aux_sym_8753, rfl⟩ := (sp Y).1 y
        rw [aux_sym_3558 T' (c0 T' u1) aux_sym_8753]
        exact aux_sym_6145 _ _ (aux_sym_9222 ⟨u1, h _ _ w.1 (c0 T' u1) c aux_sym_10939⟩)⟩
    have b : IsLeast {n | ∃ T, h_step_555 T ∧ W ⊆ T ∧ aux_sym_6987 h_step_21961 T = n} (aux_sym_6987 h_step_21961 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, aux_sym_8753, rfl⟩; exact aux_sym_6145 _ _ (aux_sym_9222 ⟨u1, aux_sym_8753⟩)⟩
    rw [aux_sym_7769, aux_sym_7769, a.csInf_eq, b.csInf_eq, aux_sym_3558 W w.1 c]
  intro Y y
  obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
  refine ⟨W, ⟨w, h _ _ w.1 v1 c y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
  rw [← aux_sym_3724 W w c, ← aux_sym_3724 W' w' (u'.trans v2)]
  exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (aux_sym_1403 u')

end aux_sym_4729.B.AuxNs1994
