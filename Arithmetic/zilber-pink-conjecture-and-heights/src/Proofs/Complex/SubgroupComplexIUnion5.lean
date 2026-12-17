import Proofs.MvPolynomial.MvpolySubgroupComplexIff
set_option autoImplicit false
namespace AuxNs383.aux_sym_5238
open Set aux_sym_9078.F
variable {A G ι : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

def AuxNs414 (X : Set A) (𝓕 : Set (A → ℂ)) (T : ι → Set A → Prop) (V : Set A) : Prop := ∃ 𝒰 : Set ι, 𝒰.Finite ∧
  ∀ W, auxDef_1201 X 𝓕 (fun S => ∃ i, T i S) V W → ∃ i ∈ 𝒰, ∃ S, T i S ∧ IsLeast {S | (∃ i, T i S) ∧ W ⊆ S} S

variable (c : aux_sym_280 a Λ X 𝓕 𝓕') (n1 : aux_sym_10678) (n : AuxStruct322 X 𝓕) {T T' : ι → Set A → Prop}
  (t1 : ∀ i γ, ∃ i', ∀ S, T i S → T i' (a γ '' S)) (t2 : ∀ i S', T' i S' ↔ ∃ S, T i S ∧ S' = aux_sym_9078.F.aux_decl_279 a ⊤ S)
  (aux_sym_7098 : auxDef_10868 X 𝓕 fun S => ∃ i, T i S)
include c n1 n t1 t2 aux_sym_7098
theorem aux_sym_280.aux_sym_3724 {W : Set A} (w : auxDef_14139 X 𝓕 W) :
    aux_sym_3781 X 𝓕' (fun S => ∃ i, T' i S) (aux_sym_9078.F.aux_decl_279 a ⊤ W) = aux_sym_3781 X 𝓕 (fun S => ∃ i, T i S) W :=
  aux_eq_lem_9587 c.cl n1 n c.act c.aux_sym_6762 (fun S ⟨i, h⟩ γ _ => (t1 i γ).imp fun _ u => u S h) (fun S' =>
    ⟨fun ⟨i, h⟩ => ((t2 i S').1 h).imp fun _ u => ⟨⟨i, u.1⟩, u.2⟩, fun ⟨S, ⟨i, h⟩, e⟩ => ⟨i, (t2 i S').2 ⟨S, h, e⟩⟩⟩) aux_sym_7098 w
theorem aux_sym_280.aux_lem_2662 (h : ∀ V, auxDef_14139 X 𝓕 V → AuxNs414 X 𝓕 T V) (V' : Set A) (v' : auxDef_14139 X 𝓕' V') :
    AuxNs414 X 𝓕' T' V' := by
  obtain ⟨V, v, rfl⟩ := aux_eq_lem_5853 c.cl n1 n c.act c.aux_sym_6762 v'
  refine (h V v).imp fun 𝒰 u => ⟨u.1, fun W' ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ => ?_⟩
  obtain ⟨W, w, l, rfl⟩ := aux_eq_lem_383 c.cl n1 n c.act c.aux_sym_6762 aux_sym_3055 v.1 aux_sym_2416
  obtain ⟨i, hi, S, b, ⟨-, aux_sym_8407⟩, aux_sym_6691⟩ := u.2 W ⟨w, l, fun Z z y x => by
    rw [← c.aux_sym_3724 n1 n t1 t2 aux_sym_7098 w, ← c.aux_sym_3724 n1 n t1 t2 aux_sym_7098 z]
    exact aux_sym_9490 _ (c.aux_sym_60 z) (aux_lem_1090 n1 n c.act c.aux_sym_6762 w z y) (aux_lem_3310 x)⟩
  have aux_sym_5404 := (t2 i _).2 ⟨S, b, rfl⟩
  refine ⟨i, hi, _, aux_sym_5404, ⟨⟨i, aux_sym_5404⟩, aux_lem_3310 aux_sym_8407⟩, fun S' ⟨⟨j, p⟩, q⟩ => ?_⟩
  obtain ⟨R, r, rfl⟩ := (t2 j S').1 p
  have r' := (aux_sym_7098.1 R ⟨j, r⟩).1
  obtain ⟨γ, t, e⟩ := aux_mem_lem_133 n1 n c.aux_sym_6762 w r' ((aux_sym_11011 c.act (aux_subset_lem_65 w.1)).trans q)
  exact (aux_lem_3310 (aux_sym_6691 ⟨(t1 j γ).imp fun _ u => u R r, e⟩)).trans (aux_eq_lem_1146 c.act t (aux_subset_lem_65 r')).subset
theorem aux_sym_280.aux_lem_14998 (h : ∀ V, auxDef_14139 X 𝓕' V → AuxNs414 X 𝓕' T' V) (V₀ : Set A) (v₀ : auxDef_14139 X 𝓕 V₀) :
    AuxNs414 X 𝓕 T V₀ := by
  by_contra aux_sym_8494
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | auxDef_14139 X 𝓕 V ∧ ¬ AuxNs414 X 𝓕 T V} ⟨V₀, v₀, aux_sym_8494⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have aux_sym_9323 := fun {W} (w : auxDef_14139 X 𝓕 W) => aux_sym_11011 c.act (aux_subset_lem_65 w.1)
  have aux_sym_3724 := fun {W} (w : auxDef_14139 X 𝓕 W) => c.aux_sym_3724 n1 n t1 t2 aux_sym_7098 w
  have := c.fin
  obtain ⟨𝒰, u1, aux_sym_8753⟩ := h _ (c.aux_sym_60 v)
  choose τ hτ using t1
  have f := ((c.aux_sym_6762 V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => {Z | Maximal (fun Z => auxDef_14139 X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z})
    fun Y ⟨⟨γ, _, e⟩, _⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1
  choose! 𝒱 f1 f2 using fun V₁ (u : V₁ ∈ f.toFinset) => (mem_iUnion₂.1 (f.mem_toFinset.1 u)).elim fun Y y =>
    y.elim fun y b => (by_contra fun z => y.2 ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans
      (b.1.2.trans inter_subset_right)) : AuxNs414 X 𝓕 T V₁)
  refine hV ⟨_, (u1.image2 (fun i (q : G ⧸ Λ) => τ i q.out) finite_univ).union (f.toFinset.finite_toSet.biUnion f1),
    fun W ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ => ?_⟩
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, aux_sym_8407, aux_sym_6691⟩ := hW
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, aux_sym_3657, aux_sym_9236⟩ := (un _ aux_sym_5336 fun _ u => u.1.1.1).2 W aux_sym_3055 ((subset_inter aux_sym_2416 aux_sym_8407).trans aux_sym_5555.subset)
    have aux_sym_4183 := f.mem_toFinset.2 (mem_biUnion ⟨⟨γ, trivial, rfl⟩, aux_sym_6691⟩ aux_sym_3657)
    exact (f2 V₁ aux_sym_4183 W ⟨aux_sym_3055, aux_sym_9236, fun W' x y z => aux_sym_9490 W' x y (z.trans (aux_sym_3657.1.2.trans inter_subset_left))⟩).imp
      fun _ u => ⟨.inr (mem_biUnion aux_sym_4183 u.1), u.2⟩
  obtain ⟨j, hj, _, p, ⟨-, p1⟩, p2⟩ := aux_sym_8753 _ ⟨c.aux_sym_60 aux_sym_3055, aux_lem_3310 aux_sym_2416, fun W' x y z => by
    obtain ⟨Y, aux_sym_2778, y2, rfl⟩ := aux_eq_lem_383 c.cl n1 n c.act c.aux_sym_6762 x v.1 z
    obtain ⟨γ, t, b⟩ := aux_mem_lem_133 n1 n c.aux_sym_6762 aux_sym_3055 aux_sym_2778.1 ((aux_sym_9323 aux_sym_3055).trans y.1)
    have h_step_28263 := aux_lem_12374 c.act c.aux_sym_6762 t aux_sym_2778
    have e := aux_eq_lem_1146 c.act t (aux_subset_lem_65 aux_sym_2778.1)
    have aux_sym_8407 : a γ '' V ⊆ V := c.strict n.wf v.1 (aux_lem_12374 c.act c.aux_sym_6762 t v)
      (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
    rw [← e, aux_sym_3724 aux_sym_3055, aux_sym_3724 h_step_28263]
    exact aux_sym_9490 _ h_step_28263 ⟨b, fun l => y.2 (e.superset.trans (aux_lem_3310 l))⟩ ((image_mono y2).trans aux_sym_8407)⟩
  obtain ⟨R, r, rfl⟩ := (t2 j _).1 p
  have r' := aux_sym_7098.1 R ⟨j, r⟩
  obtain ⟨γ, t, e⟩ := aux_mem_lem_133 n1 n c.aux_sym_6762 aux_sym_3055 r'.1 ((aux_sym_9323 aux_sym_3055).trans p1)
  obtain ⟨S, ⟨⟨k, s⟩, aux_sym_8407⟩, aux_sym_6691⟩ := aux_sym_7098.2 W aux_sym_3055
  have l := aux_sym_6691 ⟨⟨_, hτ j γ R r⟩, e⟩
  refine ⟨_, .inl ⟨j, hj, γ, trivial, rfl⟩, S, ?_, ⟨⟨k, s⟩, aux_sym_8407⟩, aux_sym_6691⟩
  rw [l.antisymm (c.strict n.wf (aux_sym_7098.1 S ⟨k, s⟩).1 (aux_lem_12374 c.act c.aux_sym_6762 t r') l fun _ ⟨x, u, e⟩ =>
    p2 ⟨⟨k, (t2 k _).2 ⟨S, s, rfl⟩⟩, aux_lem_3310 aux_sym_8407⟩ ⟨γ, t, x, u, e.symm⟩), ← c.aux_sym_249 r'.1]
  exact hτ j _ R r

end AuxNs383.aux_sym_5238
