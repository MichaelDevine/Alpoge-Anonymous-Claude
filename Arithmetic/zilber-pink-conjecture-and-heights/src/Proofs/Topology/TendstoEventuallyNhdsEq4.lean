module
public import Proofs.Matrix.MatrixSubmoduleEnnrealIff4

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
    obtain ⟨v, aux_sym_6589⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.inf v v', fun M U => by simp only [AuxNs5377.eval, aux_sym_6589, hv']⟩
  | sup _ _ h h' =>
    obtain ⟨v, aux_sym_6589⟩ := h
    obtain ⟨v', hv'⟩ := h'
    exact ⟨.sup v v', fun M U => by simp only [AuxNs5377.eval, aux_sym_6589, hv']⟩
  | map t _ h =>
    obtain ⟨v, aux_sym_6589⟩ := h
    exact ⟨.map t v, fun M U => by simp only [AuxNs5377.eval, aux_sym_6589]⟩
  | comap t _ h =>
    obtain ⟨v, aux_sym_6589⟩ := h
    exact ⟨.comap t v, fun M U => by simp only [AuxNs5377.eval, aux_sym_6589]⟩

private theorem AuxNs5377.eval_eq_of_finset_lem_7 {J : Type} (s : Finset J) (w : J → AuxNs5377 R A ι) : ∃ w' : AuxNs5377 R A ι,
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), w'.eval U = s.inf fun j => (w j).eval U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.comap 0 (.bot Unit), fun M U => by simp only [AuxNs5377.eval, matrix_eq_lem, Finset.inf_empty]⟩
  | insert j s _ h =>
    obtain ⟨v, aux_sym_6589⟩ := h
    exact ⟨.inf (w j) v, fun M U => by simp only [AuxNs5377.eval, aux_sym_6589, Finset.inf_insert]⟩

private theorem AuxNs5377.eval_eq_lem_111 (w : AuxNs5377 R A ι) (κ : Type) [Fintype κ] : ∃ w' : AuxNs5377 R A (ι × κ),
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), w'.eval U = Sub.aux_decl_151 fun _ : κ => w.eval U := by
  obtain ⟨v, aux_sym_6589⟩ := AuxNs5377.eval_eq_of_finset_lem_7 (Finset.univ : Finset κ) fun j => .comap (aux_sym_10991 R fun i => (i, j)) w
  exact ⟨v, fun M U => by rw [aux_sym_6589, Sub.aux_eq_lem_78]; rfl⟩

open Classical in
private theorem AuxNs5377.eval_eq_lem_53 (w : AuxNs5377 R A ι) (w' : AuxNs5377 R A κ) : ∃ p : AuxNs5377 R A (ι × κ),
    ∀ (M : AuxStruct26.{u} R) (U : A → M.Sub Unit), p.eval U = (w.eval U).aux_decl_828 (w'.eval U) := by
  obtain ⟨v, aux_sym_6589⟩ := AuxNs5377.eval_eq_lem_111 w κ
  obtain ⟨v', hv'⟩ := AuxNs5377.eval_eq_lem_111 w' ι
  exact ⟨.inf v (.comap (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0) v'),
    fun M U => by rw [Sub.aux_decl_828, ← aux_sym_6589, ← hv']; rfl⟩

theorem AuxNs5377.eventually_eval_mem_of_filter_lem {I : Type*} {l : Filter I} {M : I → AuxStruct26.{u} R}
    {𝒱 : ∀ i (ι : Type) [Fintype ι], Set ((M i).Sub ι)} (c : ∀ i, AuxStruct26.aux_sym_223 (𝒱 i)) {U : ∀ i, A → (M i).Sub Unit}
    (h : ∀ a, ∀ᶠ i in l, U i a ∈ 𝒱 i Unit) (w : AuxNs5377 R A ι) : ∀ᶠ i in l, w.eval (U i) ∈ 𝒱 i ι := by
  induction w with
  | gen a => exact h a
  | bot ι => exact Eventually.of_forall fun i => (c i).bot ι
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
  obtain ⟨w, rfl⟩ := (AuxStruct26.eval_iff_lem _ S).1 hS
  obtain ⟨w', rfl⟩ := (AuxStruct26.eval_iff_lem _ T).1 hT
  obtain ⟨v, aux_sym_6589⟩ := AuxNs5377.eval_eq_lem_23 Subtype.val w
  obtain ⟨v', hv'⟩ := AuxNs5377.eval_eq_lem_23 Subtype.val w'
  obtain ⟨q, hq⟩ := AuxNs5377.eval_eq_lem_53 v v'
  have e := AuxNs5377.eventually_eval_mem_of_filter_lem c (U := fun i (a : Subtype p) => U i a) (fun a => hp a a.2) w
  have e' := AuxNs5377.eventually_eval_mem_of_filter_lem c' (U := fun i (a : Subtype p') => U i a) (fun a => hp' a a.2) w'
  have key : ∀ᶠ i in l, aux_sym_3844.aux_sym_6360 (M := M i) (q.eval (U i)) = aux_sym_3844.aux_sym_6360 (v.eval (U i)) * aux_sym_3844.aux_sym_6360 (v'.eval (U i)) :=
    (e.and e').mono fun i hi => by rw [hq, aux_sym_6589, hv']; exact h i _ hi.1 _ hi.2
  have := tendsto_nhds_unique ((lim q).congr' key) ((lim v).mul (lim v'))
  rwa [hq, aux_sym_6589, hv'] at this

end aux_sym_4249
