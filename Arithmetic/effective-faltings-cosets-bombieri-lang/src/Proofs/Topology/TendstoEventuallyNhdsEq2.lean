module

public import Proofs.Matrix.MatrixSubmoduleEnnrealIff

@[expose] public section

open Filter Topology
noncomputable section
namespace aux_sym_4249
universe u
open AuxStruct26 AuxStruct26.Sub

variable {R : Type} [CommRing R] {A B ι κ : Type} [Fintype ι] [Fintype κ]

private theorem AuxNs5377.eval_eq_lem_23 (f : A → B) (w : AuxNs5377 R A ι) :
    ∃ w' : AuxNs5377 R B ι, ∀ (M : AuxStruct26.{u} R) (U : B → M.Sub Unit), w'.eval U = w.eval fun a => U (f a) := by
  induction w with
  | gen a => exact ⟨.gen (f a), fun _ _ => rfl⟩
  | bot ι => exact ⟨.bot ι, fun _ _ => rfl⟩
  | inf _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.inf w', fun M U => congrArg₂ (· ⊓ ·) (hw M U) (hw' M U)⟩
  | sup _ _ h h' =>
    obtain ⟨⟨w, hw⟩, w', hw'⟩ := And.intro h h'
    exact ⟨w.sup w', fun M U => congrArg₂ (· ⊔ ·) (hw M U) (hw' M U)⟩
  | map t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.map t, fun M U => congrArg (Sub.map t) (hw M U)⟩
  | comap t _ h =>
    obtain ⟨w, hw⟩ := h
    exact ⟨w.comap t, fun M U => congrArg (Sub.aux_sym_254 t) (hw M U)⟩

private theorem AuxNs5377.eval_eq_lem_111 (w : AuxNs5377 R A ι) (κ : Type) [Fintype κ] : ∃ w' : AuxNs5377 R A (ι × κ),
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.aux_decl_151 fun _ : κ => w.eval U := by
  have key : ∀ s : Finset κ, ∃ w' : AuxNs5377 R A (ι × κ), ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit),
      w'.eval U = s.inf fun k => (w.eval U).aux_sym_254 (aux_sym_10991 R fun i => (i, k)) := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨(AuxNs5377.bot Unit).comap 0, fun _ _ => matrix_eq_lem _⟩
    | cons k s _ ih =>
      obtain ⟨w', hw'⟩ := ih
      exact ⟨(w.comap (aux_sym_10991 R fun i => (i, k))).inf w', fun M U => by rw [Finset.inf_cons, ← hw']; rfl⟩
  simpa only [aux_eq_lem_78] using key Finset.univ

private theorem AuxNs5377.eval_eq_lem_53 (w : AuxNs5377 R A ι) (w' : AuxNs5377 R A κ) : ∃ p : AuxNs5377 R A (ι × κ),
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).aux_decl_828 (w'.eval U) := by
  classical
  obtain ⟨a, ha⟩ := AuxNs5377.eval_eq_lem_111.{u} w κ
  obtain ⟨b, hb⟩ := AuxNs5377.eval_eq_lem_111.{u} w' ι
  refine ⟨a.inf (b.comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0), fun M U => ?_⟩
  rw [aux_decl_828, ← ha, ← hb]
  rfl

theorem AuxNs5377.eventually_eval_mem_of_filter_lem {I : Type*} {l : Filter I} {M : I → AuxStruct26.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, AuxStruct26.aux_sym_223 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : AuxNs5377 R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact .of_forall fun i => (c i).bot ι
  | inf _ _ h h' => exact (h.and h').mono fun i hi => (c i).inf _ hi.1 _ hi.2
  | sup _ _ h h' => exact (h.and h').mono fun i hi => (c i).sup _ hi.1 _ hi.2
  | map t _ h => exact h.mono fun i hi => (c i).map t _ hi
  | comap t _ h => exact h.mono fun i hi => (c i).comap t _ hi

theorem aux_sym_3844.eq_of_tendsto_eventually_lem_2 {I : Type*} {l : Filter I} [l.NeBot] {M : I → aux_sym_3844.{u} R} {N : aux_sym_3844.{u} R}
    {U : ∀ i, A → (M i).Sub Unit} {V : A → N.Sub Unit}
    (lim : ∀ {ι : Type} [Fintype ι] (w : AuxNs5377 R A ι), Tendsto (fun i => aux_sym_3844.aux_sym_6360 (M := M i) (w.eval (U i))) l
      (𝓝 (aux_sym_3844.aux_sym_6360 (M := N) (w.eval V))))
    {𝒱 aux_sym_2726 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, AuxStruct26.aux_sym_223 (𝒱 i)) (c' : ∀ i, AuxStruct26.aux_sym_223 (aux_sym_2726 i))
    (h : ∀ i, (M i).Indep (𝒱 i) (aux_sym_2726 i)) {p p' : A → Prop} (hp : ∀ a, p a → ∀ᶠ i in l, U i a ∈ 𝒱 i Unit)
    (hp' : ∀ a, p' a → ∀ᶠ i in l, U i a ∈ aux_sym_2726 i Unit) {S : N.Sub ι} {T : N.Sub κ}
    (hS : AuxStruct26.AuxNs457 (Set.range fun a : Subtype p => V a) ι S) (hT : AuxStruct26.AuxNs457 (Set.range fun a : Subtype p' => V a) κ T) :
    aux_sym_3844.aux_sym_6360 (M := N) (S.aux_decl_828 T) = aux_sym_3844.aux_sym_6360 S * aux_sym_3844.aux_sym_6360 T := by
  obtain ⟨w, rfl⟩ := (AuxStruct26.eval_iff_lem _ _).1 hS
  obtain ⟨w', rfl⟩ := (AuxStruct26.eval_iff_lem _ _).1 hT
  obtain ⟨s, hs⟩ := AuxNs5377.eval_eq_lem_23.{u} Subtype.val w
  obtain ⟨t, ht⟩ := AuxNs5377.eval_eq_lem_23.{u} Subtype.val w'
  obtain ⟨q, hq⟩ := AuxNs5377.eval_eq_lem_53.{u} s t
  rw [← hs, ← ht, ← hq]
  refine tendsto_nhds_unique (lim q) (((lim s).mul (lim t)).congr' ?_)
  filter_upwards [AuxNs5377.eventually_eval_mem_of_filter_lem c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w,
    AuxNs5377.eventually_eval_mem_of_filter_lem c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'] with i hi hi'
  rw [hq, hs, ht, h i _ hi _ hi']

end aux_sym_4249
