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

theorem aux_le_lem_1911 (A A' B B' : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.aux_le_lem_7259 _ (A' ⊔ B) _).trans (add_le_add (M.aux_le_lem_7067 _ _ _) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact M.aux_le_lem_7067 _ _ _

theorem aux_le_lem_10618 (A A' B B' : M.toAuxStruct26.Sub ι) : M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (M.aux_le_lem_7259 _ (A' ⊓ B) _).trans (add_le_add (M.aux_le_lem_8682 _ _ _) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact M.aux_le_lem_8682 _ _ _

theorem aux_lem_178 {A A' B B' : M.toAuxStruct26.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) : M.rel A B ≤ M.rel A' B' :=
  (M.aux_le_lem_5168 hA B).trans (M.aux_le_lem_9646 A' hB)

theorem aux_le_lem_8931 {P P' Q X : M.toAuxStruct26.Sub ι} (hX : X ≤ P ⊔ Q) (hP : P' ≤ P) :
    M.rel X P' ≤ M.rel P P' + M.rel ((X ⊔ P') ⊓ Q) P' := by
  have aux_sym_5944 : X ⊔ P' ≤ P ⊔ Q := sup_le hX (hP.trans le_sup_left)
  refine (M.aux_le_lem_5168 le_sup_left P').trans
    ((M.aux_le_lem_7259 (X ⊔ P') ((X ⊔ P') ⊓ (P' ⊔ Q)) P').trans (add_le_add ?_ ?_))
  · rw [M.fld_2898]
    exact (M.aux_le_lem_5168 aux_sym_5944 _).trans (M.aux_le_lem_7067 _ _ _)
  · rw [inf_comm, sup_inf_assoc_of_le Q le_sup_right, M.aux_eq_lem_3497, inf_comm]

theorem le_of_ennreal_nnreal_lem_12 {P : ℝ → M.toAuxStruct26.Sub ι} (hP : Antitone P) {s t : ℝ} (hst : s < t)
    (hfin : M.rel (P s) (P t) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ u v, s ≤ u ∧ u < v ∧ v ≤ t ∧ M.rel (P u) (P v) ≤ ε := by
  by_contra! hcon
  set p : ℕ → ℝ := fun n => t - (t - s) / (n + 1) with hp
  have hmono : StrictMono p := strictMono_nat_of_lt_succ fun n => by
    simp only [hp]
    gcongr
    linarith
  have hp0 : p 0 = s := by simp [hp]
  have hs : ∀ n, s ≤ p n := fun n => hp0 ▸ hmono.monotone n.zero_le
  have ht : ∀ n, p n ≤ t := fun n => sub_le_self _ (div_nonneg (by linarith) (by positivity))
  have hsum : ∀ n : ℕ, n * ε ≤ M.rel (P s) (P (p n)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn := hmono n.lt_succ_self
      rw [M.rel_add (hP hn.le) (hP (hs n)), Nat.cast_succ, add_mul, one_mul]
      exact add_le_add ih (hcon _ _ (hs n) hn (ht _)).le
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hε.ne' hfin
  exact hn.not_ge ((hsum n).trans (M.aux_le_lem_9646 _ (hP (ht n))))

def aux_sym_7087 {α : Type} (l : Filter α) (A B : α → M.toAuxStruct26.Sub ι) : Prop :=
  Tendsto (fun x => M.rel (A x) (B x)) l (𝓝 0)

namespace aux_sym_7087
variable {M} {α : Type} {l : Filter α} {A A' B B' C : α → M.toAuxStruct26.Sub ι}

theorem of_tendsto_eventually_lem_3 {f : α → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (h : ∀ᶠ x in l, M.rel (A x) (B x) ≤ f x) :
    M.aux_sym_7087 l A B :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf (.of_forall fun _ => zero_le) h

theorem aux_sym_224 (h : ∀ᶠ x in l, A x ≤ B x) : M.aux_sym_7087 l A B :=
  of_tendsto_eventually_lem_3 tendsto_const_nhds (h.mono fun _ hx => (M.aux_sym_7315 hx).le)

theorem trans (h : M.aux_sym_7087 l A B) (h' : M.aux_sym_7087 l B C) : M.aux_sym_7087 l A C :=
  of_tendsto_eventually_lem_3 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.aux_le_lem_7259 _ _ _)

theorem mono (h : M.aux_sym_7087 l A' B') (hA : ∀ᶠ x in l, A x ≤ A' x) (hB : ∀ᶠ x in l, B' x ≤ B x) : M.aux_sym_7087 l A B :=
  ((aux_sym_224 hA).trans h).trans (aux_sym_224 hB)

theorem aux_decl_213 (h : M.aux_sym_7087 l A A') (h' : M.aux_sym_7087 l B B') : M.aux_sym_7087 l (fun x => A x ⊔ B x) fun x => A' x ⊔ B' x :=
  of_tendsto_eventually_lem_3 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.aux_le_lem_1911 _ _ _ _)

theorem aux_decl_208 (h : M.aux_sym_7087 l A A') (h' : M.aux_sym_7087 l B B') : M.aux_sym_7087 l (fun x => A x ⊓ B x) fun x => A' x ⊓ B' x :=
  of_tendsto_eventually_lem_3 (by simpa using Tendsto.add h h') (.of_forall fun _ => M.aux_le_lem_10618 _ _ _ _)

theorem aux_lem_171 (h : M.aux_sym_7087 l A C) (h' : M.aux_sym_7087 l B C) : M.aux_sym_7087 l (fun x => A x ⊔ B x) C := by
  simpa only [sup_idem] using h.aux_decl_213 h'

theorem aux_lem_382 (h : M.aux_sym_7087 l A B) (h' : M.aux_sym_7087 l A C) : M.aux_sym_7087 l A fun x => B x ⊓ C x := by
  simpa only [inf_idem] using h.aux_decl_208 h'

theorem of_finset_lem_217 {J : Type*} {s : Finset J} {F : J → α → M.toAuxStruct26.Sub ι} (h : ∀ j ∈ s, M.aux_sym_7087 l (F j) C) :
    M.aux_sym_7087 l (fun x => s.sup fun j => F j x) C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_sym_224 (.of_forall fun _ => bot_le)
  | insert j s _ ih =>
    simpa only [Finset.sup_insert] using
      (h j (Finset.mem_insert_self j s)).aux_lem_171 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem of_finset_lem_91 {J : Type*} {s : Finset J} {F : J → α → M.toAuxStruct26.Sub ι} (h : ∀ j ∈ s, M.aux_sym_7087 l A (F j)) :
    M.aux_sym_7087 l A fun x => s.inf fun j => F j x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact aux_sym_224 (.of_forall fun _ => le_top)
  | insert j s _ ih =>
    simpa only [Finset.inf_insert] using
      (h j (Finset.mem_insert_self j s)).aux_lem_382 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem aux_lem_5369 [l.NeBot] {X Y : M.toAuxStruct26.Sub ι} (h : M.aux_sym_7087 l (fun _ => X) fun _ => Y) : M.rel X Y = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h
end aux_sym_7087
end AuxStruct318

namespace AuxStruct328
variable {R : Type} [CommRing R] (M : AuxStruct328.{u} R) {ι : Type} [Fintype ι] {A B : M.toAuxStruct26.Sub ι}

theorem aux_le_lem_2134 (h : ∀ ε > (0 : ℝ≥0∞), M.rel A B ≤ ε) : A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))

theorem aux_le_lem_1249 {α : Type} {l : Filter α} [l.NeBot] (h : M.toAuxStruct318.aux_sym_7087 l (fun _ => A) fun _ => B) : A ≤ B :=
  M.strict h.aux_lem_5369
end AuxStruct328

end aux_sym_4249
