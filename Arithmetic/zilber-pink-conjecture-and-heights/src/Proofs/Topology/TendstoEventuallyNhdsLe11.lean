module

public import Proofs.General.AuxModule21

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct318
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ι : Type} [Fintype ι]

theorem aux_le_lem_1911 (A A' B B' : M.toAuxStruct26.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' :=
  (M.aux_le_lem_7259 _ (A' ⊔ B) _).trans <| add_le_add (M.aux_le_lem_7067 A A' B) <| by
    simpa only [sup_comm A'] using M.aux_le_lem_7067 B B' A'

theorem aux_le_lem_10618 (A A' B B' : M.toAuxStruct26.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' :=
  (M.aux_le_lem_7259 _ (A' ⊓ B) _).trans <| add_le_add (M.aux_le_lem_8682 A A' B) <| by
    simpa only [inf_comm A'] using M.aux_le_lem_8682 B B' A'

theorem aux_lem_178 {A A' B B' : M.toAuxStruct26.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.aux_le_lem_5168 hA B).trans (M.aux_le_lem_9646 A' hB)

theorem aux_le_lem_8931 {P P' Q X : M.toAuxStruct26.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have h : X ⊓ ((X ⊔ P') ⊓ Q ⊔ P') = X ⊓ (P' ⊔ Q) := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← inf_assoc, inf_sup_self, sup_comm]
  rw [← M.aux_eq_lem_15046 ((X ⊔ P') ⊓ Q) P']
  exact (M.aux_le_lem_7259 _ _ _).trans <| add_le_add ((M.aux_eq_lem_146 h).trans_le <|
    (M.aux_le_lem_5168 hX _).trans (M.aux_le_lem_7067 P P' Q)) le_rfl

theorem le_of_ennreal_nnreal_lem_12 {P : ℝ → M.toAuxStruct26.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  by_contra! hcon
  have aux_sym_1930 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn))
  set d := (t - s) / n
  have hd : 0 < d := div_pos (sub_pos.2 hst) aux_sym_1930
  have hnd : n * d = t - s := mul_div_cancel₀ _ aux_sym_1930.ne'
  have key : ∀ k : ℕ, k ≤ n → k * ε ≤ M.rel (P s) (P (s + k * d)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : ((k : ℝ) + 1) * d ≤ n * d := by gcongr; exact_mod_cast hk
      have h2 : s ≤ s + k * d := le_add_of_nonneg_right (by positivity)
      push_cast
      rw [M.rel_add (hP (by linarith)) (hP h2), add_mul, one_mul]
      exact add_le_add (ih (by omega)) (hcon _ _ h2 (by linarith) (by linarith)).le
  exact not_le.2 hn (by simpa [hnd] using key n le_rfl)

def aux_sym_7087 {α : Type} (l : Filter α) (A B : α → M.toAuxStruct26.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace aux_sym_7087
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toAuxStruct26.Sub ι}

theorem of_tendsto_eventually_lem_3 {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0))
    (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) : M.aux_sym_7087 l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf
    (.of_forall fun _ => zero_le) h

theorem aux_sym_224 (h : ∀ᶠ x in l, A x ≤ B x) : M.aux_sym_7087 l A B :=
  of_tendsto_eventually_lem_3 tendsto_const_nhds (h.mono fun _ hx => (M.aux_sym_7315 hx).le)

theorem trans (h : M.aux_sym_7087 l A B) (h' : M.aux_sym_7087 l B C) : M.aux_sym_7087 l A C :=
  of_tendsto_eventually_lem_3 (by simpa using h.add h') (.of_forall fun _ => M.aux_le_lem_7259 _ _ _)

theorem mono (h : M.aux_sym_7087 l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) :
    M.aux_sym_7087 l A B :=
  of_tendsto_eventually_lem_3 h ((hA.and hB).mono fun _ hx => M.aux_lem_178 hx.1 hx.2)

theorem aux_decl_213 (h : M.aux_sym_7087 l A A') (h' : M.aux_sym_7087 l B B') :
    M.aux_sym_7087 l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  of_tendsto_eventually_lem_3 (by simpa using h.add h') (.of_forall fun _ => M.aux_le_lem_1911 _ _ _ _)

theorem aux_decl_208 (h : M.aux_sym_7087 l A A') (h' : M.aux_sym_7087 l B B') :
    M.aux_sym_7087 l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  of_tendsto_eventually_lem_3 (by simpa using h.add h') (.of_forall fun _ => M.aux_le_lem_10618 _ _ _ _)

theorem aux_lem_171 (h : M.aux_sym_7087 l A C) (h' : M.aux_sym_7087 l B C) : M.aux_sym_7087 l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using aux_sym_7087.aux_decl_213 h h'

theorem aux_lem_382 (h : M.aux_sym_7087 l A B) (h' : M.aux_sym_7087 l A C) : M.aux_sym_7087 l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using aux_sym_7087.aux_decl_208 h h'

theorem of_finset_lem_217 {J : Type*} {s : Finset J} {F : J → α → M.toAuxStruct26.Sub ι}
    (h : ∀ j ∈ s, M.aux_sym_7087 l (F j) C) : M.aux_sym_7087 l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_sym_224 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).aux_lem_171 (ih fun i hi => h i (by simp [hi]))

theorem of_finset_lem_91 {J : Type*} {s : Finset J} {F : J → α → M.toAuxStruct26.Sub ι}
    (h : ∀ j ∈ s, M.aux_sym_7087 l A (F j)) : M.aux_sym_7087 l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_sym_224 (.of_forall fun _ => by simp)
  | insert j s hj ih => simpa using (h j (by simp)).aux_lem_382 (ih fun i hi => h i (by simp [hi]))

theorem aux_lem_5369 [l.NeBot] {X Y : M.toAuxStruct26.Sub ι} (h : M.aux_sym_7087 l (fun _ => X) fun _ => Y) :
    M.rel X Y = 0 :=
  tendsto_const_nhds_iff.mp h
end aux_sym_7087
end AuxStruct318

namespace AuxStruct328
variable {R : Type} [CommRing R] (M : AuxStruct328.{u} R) {ι : Type} [Fintype ι] {A B : M.toAuxStruct26.Sub ι}

theorem aux_le_lem_2134 (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem aux_le_lem_1249 {α : Type} {l : Filter α} [l.NeBot]
    (h : M.toAuxStruct318.aux_sym_7087 l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict (AuxStruct318.aux_sym_7087.aux_lem_5369 h)
end AuxStruct328

end aux_sym_4249
