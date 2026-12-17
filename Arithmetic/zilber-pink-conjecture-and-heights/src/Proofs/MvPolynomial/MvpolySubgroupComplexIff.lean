import Proofs.Complex.SubgroupComplexIUnion3
set_option autoImplicit false
namespace AuxNs383.aux_sym_5238
open Set aux_sym_9078.F
variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

theorem aux_sym_9434 {W : Set A} : aux_sym_223 X 𝓕 W ↔ W ⊆ X ∧ ∀ τ ∈ X, τ ∉ W → ∃ f ∈ 𝓕, f τ ≠ 0 ∧ ∀ σ ∈ W, f σ = 0 :=
  ⟨fun ⟨_, t, e⟩ => ⟨fun _ u => (e.subset u).1, fun _ h n => by_contra fun c => n (e.superset ⟨h, fun f hf =>
    by_contra fun z => c ⟨f, t hf, z, fun _ u => (e.subset u).2 f hf⟩⟩)⟩,
  fun ⟨h1, h2⟩ => ⟨{f ∈ 𝓕 | ∀ σ ∈ W, f σ = 0}, fun _ h => h.1, Subset.antisymm (fun x u => ⟨h1 u, fun _ h => h.2 x u⟩)
    fun x u => by_contra fun n => let ⟨f, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := h2 x u.1 n; aux_sym_6691 (u.2 f ⟨aux_sym_8407, aux_sym_5404⟩)⟩⟩
theorem aux_mem_lem_1036 {ι : Type} {I : Set ι} {W : ι → Set A} (h : ∀ i ∈ I, aux_sym_223 X 𝓕 (W i)) :
    aux_sym_223 X 𝓕 {x ∈ X | ∀ i ∈ I, x ∈ W i} := aux_sym_9434.2 ⟨fun _ u => u.1, fun x u n => by
  obtain ⟨i, hi, b⟩ : ∃ i ∈ I, x ∉ W i := by_contra fun c => n ⟨u, fun i hi => by_contra fun z => c ⟨i, hi, z⟩⟩
  obtain ⟨f, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 (h i hi)).2 x u b
  exact ⟨f, aux_sym_8407, aux_sym_6691, fun σ v => aux_sym_5404 σ (v.2 i hi)⟩⟩
def complexDef_581 (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, aux_sym_223 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
def AuxStruct27 (X : Set A) (𝓕 : Set (A → ℂ)) : Prop := ∀ V, auxDef_14139 X 𝓕 V → ∀ 𝒵 : Set (Set A), 𝒵.Countable →
  (∀ Z ∈ 𝒵, aux_sym_223 X 𝓕 Z) → V ⊆ ⋃₀ 𝒵 → ∃ Z ∈ 𝒵, V ⊆ Z
theorem aux_iff_lem_309 : complexDef_581 X 𝓕 ↔ WellFoundedLT {W // aux_sym_223 X 𝓕 W} := by
  refine ⟨fun h => WellFounded.wellFounded_iff_has_min.2 fun s hs => ?_, fun h 𝒞 ⟨Y, hY⟩ hc => ?_⟩
  · obtain ⟨_, ⟨Y, hY, rfl⟩, m⟩ := h (Subtype.val '' s) (hs.image _) (forall_mem_image.2 fun Y _ => Y.2)
    exact ⟨Y, hY, fun Z aux_sym_5944 l => l.not_ge (m ⟨Z, aux_sym_5944, rfl⟩ l.le)⟩
  · obtain ⟨Z, aux_sym_5944, m⟩ := WellFounded.has_min h {Z | Z.1 ∈ 𝒞} ⟨⟨Y, hc Y hY⟩, hY⟩
    exact ⟨Z.1, aux_sym_5944, fun W hW l => by_contra fun n => m ⟨W, hc W hW⟩ hW (lt_of_le_not_ge l n)⟩

structure aux_sym_280 (a : G → A → A) (Λ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ)) : Prop where
  act : subgroupDef_46 a ⊤ X
  fin : Λ.FiniteIndex
  empty : aux_sym_223 X 𝓕 ∅
  union : ∀ Y Z, aux_sym_223 X 𝓕 Y → aux_sym_223 X 𝓕 Z → aux_sym_223 X 𝓕 (Y ∪ Z)
  mv : ∀ W, aux_sym_223 X 𝓕 W → ∀ γ, aux_sym_223 X 𝓕 (a γ '' W)
  inv : ∀ W, aux_sym_223 X 𝓕 W → ∀ s ∈ Λ, ∀ x ∈ W, a s x ∈ W
  cl : ∀ W, aux_sym_223 X 𝓕' W ↔ aux_sym_223 X 𝓕 W ∧ aux_decl_279 a ⊤ W = W

variable (c : aux_sym_280 a Λ X 𝓕 𝓕') {W : Set A}
include c
theorem aux_sym_280.mul (δ γ : G) (h : W ⊆ X) : a (δ * γ) '' W = a δ '' (a γ '' W) := by
  rw [image_image]
  exact image_congr fun x u => ((c.act x (h u)).2 γ trivial).2 δ trivial
theorem aux_sym_280.aux_sym_249 (h : aux_sym_223 X 𝓕 W) (γ : G) : a (γ : G ⧸ Λ).out '' W = a γ '' W := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  have w := aux_subset_lem_65 h
  rw [hs, c.mul _ _ w]
  exact congrArg _ (Subset.antisymm (image_subset_iff.2 (c.inv W h s s.2)) fun x u =>
    image_mono (image_subset_iff.2 (c.inv W h _ (inv_mem s.2))) ((aux_eq_lem_717 c.act trivial w).superset u))
theorem aux_sym_280.aux_sym_6762 : subgroupComplexDef a ⊤ X 𝓕 := fun W h =>
  have := c.fin
  ⟨(finite_range fun q : G ⧸ Λ => a q.out '' W).subset fun _ ⟨γ, _, e⟩ => ⟨γ, (c.aux_sym_249 h γ).trans e.symm⟩,
    fun γ _ => c.mv W h γ⟩
theorem aux_sym_280.aux_decl_279 (h : aux_sym_223 X 𝓕 W) : aux_sym_223 X 𝓕' (aux_decl_279 a ⊤ W) := by
  refine (c.cl _).2 ⟨?_, aux_eq_lem_3367 c.act (aux_subset_lem_65 h)⟩
  have k : ∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, aux_sym_223 X 𝓕 Y) → aux_sym_223 X 𝓕 (⋃₀ 𝒞) := fun 𝒞 f => by
    induction 𝒞, f using Set.Finite.induction_on with
    | empty => exact fun _ => sUnion_empty.symm ▸ c.empty
    | insert _ _ ih =>
      exact fun u => sUnion_insert _ _ ▸ c.union _ _ (forall_mem_insert.1 u).1 (ih (forall_mem_insert.1 u).2)
  rw [i_union_eq_lem_11]
  exact k _ (c.aux_sym_6762 W h).1 fun _ ⟨γ, _, e⟩ => e ▸ c.mv W h γ
theorem aux_sym_280.aux_lem_28561 (h : complexDef_581 X 𝓕') : complexDef_581 X 𝓕 := by
  have := c.fin
  have := aux_iff_lem_309.1 h
  let Φ : {W // aux_sym_223 X 𝓕 W} → Set (G ⧸ Λ) → {W // aux_sym_223 X 𝓕' W} := fun W I =>
    ⟨_, c.aux_decl_279 (aux_mem_lem_1036 (I := I) fun q _ => c.mv W.1 W.2 q.out)⟩
  have m : Monotone Φ := fun W W' l I => aux_lem_3310 fun x u => ⟨u.1, fun q hq => image_mono l (u.2 q hq)⟩
  refine aux_iff_lem_309.2 (StrictMono.wellFoundedLT (f := Φ) fun W W' l => lt_of_le_not_ge (m l.le) fun e => l.not_ge fun x hx => ?_)
  have w := aux_subset_lem_65 W.2
  have w' := aux_subset_lem_65 W'.2
  obtain ⟨δ, -, y, ⟨-, hy⟩, rfl⟩ := e {q | x ∈ a q.out '' W'.1} (aux_sym_11011 c.act (fun _ u => u.1) ⟨w' hx, fun _ u => u⟩)
  have one : ∀ V : {W // aux_sym_223 X 𝓕 W}, a ((1 : G) : G ⧸ Λ).out '' V.1 = V.1 := fun V =>
    (c.aux_sym_249 V.2 1).trans ((image_congr fun x u => (c.act x (aux_subset_lem_65 V.2 u)).1).trans (image_id' _))
  have k : {q : G ⧸ Λ | a δ y ∈ a q.out '' W.1} = {q | a δ y ∈ a q.out '' W'.1} :=
    eq_of_subset_of_ncard_le (fun q u => image_mono l.le u) (ncard_le_ncard_of_injOn (δ • ·) (fun q hq => by
      have := c.aux_sym_249 W.2 (δ * q.out)
      rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_eq_mul, c.mul _ _ w] at this
      exact this.superset ⟨y, hy q hq, rfl⟩) (MulAction.injective δ).injOn)
  exact (one W).subset (k.superset ((one W').superset hx))
theorem aux_sym_280.strict (h : complexDef_581 X 𝓕) {Y Z : Set A} (hY : aux_sym_223 X 𝓕 Y) (aux_sym_5944 : auxDef_14139 X 𝓕 Z) (l : Y ⊆ Z)
    (u : Z ⊆ aux_sym_9078.F.aux_decl_279 a ⊤ Y) : Z ⊆ Y := by
  obtain ⟨_, ⟨γ, -, rfl⟩, u⟩ := mem_of_i_union_lem_6 c.empty c.union aux_sym_5944 (c.aux_sym_6762 Y hY).1
    (fun _ ⟨γ, _, e⟩ => e ▸ c.mv Y hY γ) (i_union_eq_lem_11 (a := a) (Γ := ⊤) Y ▸ u)
  have y := aux_subset_lem_65 hY
  have z := aux_subset_lem_65 aux_sym_5944.1
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h (range fun δ => a δ '' Z) (range_nonempty _) (forall_mem_range.2 (c.mv Z aux_sym_5944.1))
  have b : a (δ * γ⁻¹) '' Z ⊆ a δ '' Y := by
    rw [c.mul _ _ z]
    exact image_mono ((image_mono u).trans (aux_eq_lem_1147 c.act trivial y).subset)
  exact (aux_eq_lem_1147 c.act (γ := δ) trivial z).superset.trans
    ((image_mono ((m ⟨_, rfl⟩ (b.trans (image_mono l))).trans b)).trans (aux_eq_lem_1147 c.act trivial y).subset)
theorem aux_sym_280.aux_sym_60 (h : auxDef_14139 X 𝓕 W) : auxDef_14139 X 𝓕' (aux_sym_9078.F.aux_decl_279 a ⊤ W) :=
  have s := aux_sym_11011 c.act (aux_subset_lem_65 h.1)
  ⟨c.aux_decl_279 h.1, h.2.1.mono s, fun Y Z y z u => (h.2.2 Y Z ((c.cl Y).1 y).1 ((c.cl Z).1 z).1 (s.trans u)).imp
    (fun l => (aux_lem_3310 l).trans ((c.cl Y).1 y).2.subset) fun l => (aux_lem_3310 l).trans ((c.cl Z).1 z).2.subset⟩
theorem aux_sym_280.aux_sym_3806 (h : complexDef_581 X 𝓕') (b : BddAbove (aux_decl_20 X 𝓕' X)) : AuxStruct322 X 𝓕 :=
  ⟨c.empty, c.union, c.aux_lem_28561 h, BddAbove.mono (s := aux_decl_20 X 𝓕 X) (t := aux_decl_20 X 𝓕' X) (fun _ ⟨f, f1, f2⟩ => Exists.intro (fun i => aux_sym_9078.F.aux_decl_279 a ⊤ (f i)) ⟨
    fun i j l => lt_of_le_not_ge (aux_lem_3310 (f1 l).le) fun u => (f1 l).not_ge (c.strict (c.aux_lem_28561 h) (f2 i).1.1 (f2 j).1
      (f1 l).le ((aux_sym_11011 c.act (f2 j).2).trans u)), fun i => ⟨c.aux_sym_60 (f2 i).1, aux_subset_lem_46 c.act (f2 i).2⟩⟩) b⟩
theorem aux_sym_280.gen (n1 : aux_sym_10678) (n : AuxStruct322 X 𝓕) (h : AuxStruct27 X 𝓕') : AuxStruct27 X 𝓕 := fun V v 𝒵 aux_sym_7014 aux_sym_619 u => by
  have i := fun Z aux_sym_5944 => (n1 A X 𝓕 n).1 V Z v.1 (aux_sym_619 Z aux_sym_5944)
  obtain ⟨_, ⟨Z, aux_sym_5944, rfl⟩, b⟩ := h _ (c.aux_sym_60 v) _ (aux_sym_7014.image fun Z => aux_sym_9078.F.aux_decl_279 a ⊤ (V ∩ Z))
    (forall_mem_image.2 fun Z aux_sym_5944 => c.aux_decl_279 (i Z aux_sym_5944))
    fun _ ⟨γ, t, x, hx, e⟩ => let ⟨Z, aux_sym_5944, m⟩ := u hx; ⟨_, ⟨Z, aux_sym_5944, rfl⟩, γ, t, x, ⟨hx, m⟩, e⟩
  exact ⟨Z, aux_sym_5944, (c.strict n.wf (i Z aux_sym_5944) v inter_subset_left
    ((aux_sym_11011 c.act (aux_subset_lem_65 v.1)).trans b)).trans inter_subset_right⟩
theorem aux_sym_280.opt (n1 : aux_sym_10678) (n : AuxStruct322 X 𝓕) {aux_sym_1043 h_step_11405 : Set A → Prop} (s1 : ∀ S, aux_sym_1043 S → ∀ γ ∈ (⊤ : Subgroup G), aux_sym_1043 (a γ '' S))
    (s2 : ∀ S', h_step_11405 S' ↔ ∃ S, aux_sym_1043 S ∧ S' = aux_sym_9078.F.aux_decl_279 a ⊤ S) (aux_sym_7098 : auxDef_10868 X 𝓕 aux_sym_1043) (h : auxDef_7149 X 𝓕' h_step_11405) :
    auxDef_7149 X 𝓕 aux_sym_1043 := fun V₀ v₀ => by
  by_contra aux_sym_8494
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | auxDef_14139 X 𝓕 V ∧ ¬ {W | auxDef_1201 X 𝓕 aux_sym_1043 V W}.Finite} ⟨V₀, v₀, aux_sym_8494⟩ fun _ u => u.1.1
  obtain ⟨i, cp, un, -⟩ := n1 A X 𝓕 n
  have aux_sym_9323 := fun {W} (w : auxDef_14139 X 𝓕 W) => aux_sym_11011 c.act (aux_subset_lem_65 w.1)
  have aux_sym_3724 := fun {W} (w : auxDef_14139 X 𝓕 W) => aux_eq_lem_9587 c.cl n1 n c.act c.aux_sym_6762 s1 s2 aux_sym_7098 w
  have f1 := (h _ (c.aux_sym_60 v)).biUnion fun W' u => (cp W' ((c.cl W').1 u.1.1).1).1
  have f2 := ((c.aux_sym_6762 V v.1).1.inter_of_left {Y | ¬ V ⊆ Y}).biUnion
    (t := fun Y => ⋃ V₁ ∈ {Z | Maximal (fun Z => auxDef_14139 X 𝓕 Z ∧ Z ⊆ V ∩ Y) Z}, {W | auxDef_1201 X 𝓕 aux_sym_1043 V₁ W})
    fun Y ⟨⟨γ, _, e⟩, u⟩ => (cp _ (i V Y v.1 (e ▸ c.mv V v.1 γ))).1.biUnion fun V₁ b => by_contra fun z =>
      u ((m ⟨b.1.1, z⟩ (b.1.2.trans inter_subset_left)).trans (b.1.2.trans inter_subset_right))
  refine hV ((f1.union f2).subset fun W ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ => ?_)
  by_cases hW : ∃ γ, W ⊆ a γ '' V ∧ ¬ V ⊆ a γ '' V
  · obtain ⟨γ, aux_sym_8407, aux_sym_6691⟩ := hW
    obtain ⟨aux_sym_5336, aux_sym_5555⟩ := cp _ (i V _ v.1 (c.mv V v.1 γ))
    obtain ⟨V₁, aux_sym_3657, aux_sym_9236⟩ := (un _ aux_sym_5336 fun _ u => u.1.1.1).2 W aux_sym_3055 ((subset_inter aux_sym_2416 aux_sym_8407).trans aux_sym_5555.subset)
    exact .inr (mem_biUnion ⟨⟨γ, trivial, rfl⟩, aux_sym_6691⟩ (mem_biUnion aux_sym_3657 ⟨aux_sym_3055, aux_sym_9236, fun W' x y z =>
      aux_sym_9490 W' x y (z.trans (aux_sym_3657.1.2.trans inter_subset_left))⟩))
  refine .inl (mem_biUnion (x := aux_sym_9078.F.aux_decl_279 a ⊤ W) ⟨c.aux_sym_60 aux_sym_3055, aux_lem_3310 aux_sym_2416, fun W' x y z => ?_⟩
    ⟨⟨aux_sym_3055, aux_sym_9323 aux_sym_3055⟩, fun Z u l => c.strict n.wf aux_sym_3055.1 u.1 l u.2⟩)
  obtain ⟨Y, aux_sym_2778, y2, rfl⟩ := aux_eq_lem_383 c.cl n1 n c.act c.aux_sym_6762 x v.1 z
  obtain ⟨γ, t, b⟩ := aux_mem_lem_133 n1 n c.aux_sym_6762 aux_sym_3055 aux_sym_2778.1 ((aux_sym_9323 aux_sym_3055).trans y.1)
  have h_step_28263 := aux_lem_12374 c.act c.aux_sym_6762 t aux_sym_2778
  have e := aux_eq_lem_1146 c.act t (aux_subset_lem_65 aux_sym_2778.1)
  have aux_sym_8407 : a γ '' V ⊆ V := c.strict n.wf v.1 (aux_lem_12374 c.act c.aux_sym_6762 t v)
    (by_contra fun z => hW ⟨γ, b.trans (image_mono y2), z⟩) fun _ ⟨x, u, e⟩ => ⟨γ, t, x, u, e.symm⟩
  rw [← e, aux_sym_3724 aux_sym_3055, aux_sym_3724 h_step_28263]
  exact aux_sym_9490 _ h_step_28263 ⟨b, fun l => y.2 (e.superset.trans (aux_lem_3310 l))⟩ ((image_mono y2).trans aux_sym_8407)

omit c
theorem aux_sym_218 {aux_sym_1043 : Set A → Prop} (h : AuxStruct27 X 𝓕) (aux_sym_1771 : {S | aux_sym_1043 S}.Countable) (s1 : ∀ S, aux_sym_1043 S → auxDef_14139 X 𝓕 S)
    (s2 : ∀ p ∈ X, ∃ S, IsLeast {S | aux_sym_1043 S ∧ p ∈ S} S) : auxDef_10868 X 𝓕 aux_sym_1043 := ⟨s1, fun W w => by
  obtain ⟨p, hp, n⟩ := not_subset.1 fun u => (h W w {S | aux_sym_1043 S ∧ ¬ W ⊆ S} (aux_sym_1771.mono fun _ v => v.1)
    (fun S v => (s1 S v.1).1) u).elim fun _ v => v.1.2 v.2
  obtain ⟨S, aux_sym_8407, aux_sym_6691⟩ := s2 p (aux_subset_lem_65 w.1 hp)
  exact ⟨S, ⟨aux_sym_8407.1, by_contra fun z => n ⟨S, ⟨aux_sym_8407.1, z⟩, aux_sym_8407.2⟩⟩, fun T t => aux_sym_6691 ⟨t.1, t.2 hp⟩⟩⟩
theorem aux_decl_44 (n1 : aux_sym_10678) (n : AuxStruct322 X 𝓕) (h : AuxStruct27 X 𝓕) {D S : Set A} (s1 : aux_sym_223 X 𝓕 S) (s2 : D ⊆ S)
    (aux_sym_7098 : ∀ x ∈ S, ∃ y ∈ D, ∀ Z, aux_sym_223 X 𝓕 Z → (x ∈ Z ↔ y ∈ Z)) (e : aux_sym_223 D 𝓕' ∅)
    (un : ∀ Y Z, aux_sym_223 D 𝓕' Y → aux_sym_223 D 𝓕' Z → aux_sym_223 D 𝓕' (Y ∪ Z)) (cl : ∀ W, aux_sym_223 D 𝓕' W → aux_sym_223 D 𝓕 W) :
    complexDef_581 D 𝓕' ∧ AuxStruct27 D 𝓕' := by
  let k : Set A → Set A := fun W => {x ∈ X | ∀ f ∈ {f ∈ 𝓕 | ∀ y ∈ W, f y = 0}, f x = 0}
  have aux_sym_5336 : ∀ W, aux_sym_223 X 𝓕 (k W) := fun W => ⟨_, fun _ u => u.1, rfl⟩
  have aux_sym_5555 : ∀ W, aux_sym_223 D 𝓕' W → W ⊆ k W := fun W w x u =>
    ⟨aux_subset_lem_65 s1 (s2 (aux_subset_lem_65 w u)), fun _ v => v.2 x u⟩
  have aux_sym_3657 : ∀ W, aux_sym_223 D 𝓕' W → ∀ x ∈ D, x ∈ k W → x ∈ W := fun W w x u v => by_contra fun z =>
    let ⟨f, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 (cl W w)).2 x u z
    aux_sym_6691 (v.2 f ⟨aux_sym_8407, aux_sym_5404⟩)
  refine ⟨aux_iff_lem_309.2 ?_, fun V v 𝒵 aux_sym_7014 aux_sym_619 u => ?_⟩
  · have := aux_iff_lem_309.1 n.wf
    exact StrictMono.wellFoundedLT (f := fun W : {W // aux_sym_223 D 𝓕' W} => (⟨_, aux_sym_5336 W.1⟩ : {W // aux_sym_223 X 𝓕 W}))
      fun W W' l => lt_of_le_not_ge (fun x u => ⟨u.1, fun f v => u.2 f ⟨v.1, fun y t => v.2 y (l.le t)⟩⟩)
        fun b => l.not_ge fun x u => aux_sym_3657 _ W.2 x (aux_subset_lem_65 W'.2 u) (b (aux_sym_5555 _ W'.2 u))
  obtain ⟨i, cp, -⟩ := n1 A X 𝓕 n
  obtain ⟨c1, c2⟩ := cp _ (i _ _ (aux_sym_5336 V) s1)
  have b : ∀ Y ∈ {Y | Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ k V ∩ S) Y}, ∃ Z ∈ 𝒵, Y ⊆ k Z := fun Y y =>
    exists_mem_image.1 (h Y y.1.1 _ (aux_sym_7014.image k) (forall_mem_image.2 fun Z _ => aux_sym_5336 Z) fun x t => by
      obtain ⟨p, p1, p2⟩ := aux_sym_7098 x (y.1.2 t).2
      obtain ⟨Z, aux_sym_5944, m⟩ := u (aux_sym_3657 V v.1 p p1 ((p2 _ (aux_sym_5336 V)).1 (y.1.2 t).1))
      exact ⟨_, ⟨Z, aux_sym_5944, rfl⟩, (p2 _ (aux_sym_5336 Z)).2 (aux_sym_5555 Z (aux_sym_619 Z aux_sym_5944) m)⟩)
  choose! Z aux_sym_8407 aux_sym_6691 using b
  obtain ⟨_, ⟨Y, y, rfl⟩, t⟩ := mem_of_i_union_lem_6 e un v (c1.image Z)
    (forall_mem_image.2 fun Y y => aux_sym_619 _ (aux_sym_8407 Y y)) fun x t => by
      have d := aux_subset_lem_65 v.1 t
      obtain ⟨Y, y, m⟩ := c2.subset ⟨aux_sym_5555 V v.1 t, s2 d⟩
      exact ⟨_, ⟨Y, y, rfl⟩, aux_sym_3657 _ (aux_sym_619 _ (aux_sym_8407 Y y)) x d (aux_sym_6691 Y y m)⟩
  exact ⟨_, aux_sym_8407 Y y, t⟩
theorem of_complex_finset_lem_10 (p2 : aux_sym_3199) {κ : Type} [Fintype κ] {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : AuxNs400 X θ 𝒯) :
    AuxStruct27 X (aux_sym_4243 θ) := fun V v 𝒵 aux_sym_7014 aux_sym_619 u => by
  by_contra n
  have b : ∀ Z ∈ 𝒵, ∃ P : MvPolynomial κ ℂ, (∃ k, P.IsHomogeneous k) ∧ (∃ x ∈ V, MvPolynomial.eval (θ x) P ≠ 0) ∧
      ∀ y ∈ Z, MvPolynomial.eval (θ y) P = 0 := fun Z aux_sym_5944 => by
    obtain ⟨x, x1, aux_sym_9368⟩ := not_subset.1 fun l => n ⟨Z, aux_sym_5944, l⟩
    obtain ⟨_, ⟨k, P, aux_sym_8407, -, rfl⟩, aux_sym_6691, aux_sym_5404⟩ := (aux_sym_9434.1 (aux_sym_619 Z aux_sym_5944)).2 x (aux_subset_lem_65 v.1 x1) aux_sym_9368
    exact ⟨P, ⟨k, aux_sym_8407⟩, ⟨x, x1, aux_sym_6691⟩, aux_sym_5404⟩
  choose! P aux_sym_8407 aux_sym_6691 aux_sym_5404 using b
  obtain ⟨p, hp, l⟩ := (p2 A κ X θ 𝒯 m).1 V _ v (aux_sym_7014.biUnion fun Z _ => countable_range fun d => (P Z).coeff d)
  obtain ⟨Z, aux_sym_5944, t⟩ := u hp
  obtain ⟨k, hk⟩ := aux_sym_8407 Z aux_sym_5944
  obtain ⟨x, x1, aux_sym_9368⟩ := aux_sym_6691 Z aux_sym_5944
  exact aux_sym_9368 ((l x1).2 _ ⟨k, P Z, hk, fun d => mem_biUnion aux_sym_5944 ⟨d, rfl⟩, rfl⟩ (aux_sym_5404 Z aux_sym_5944 p t))

end AuxNs383.aux_sym_5238
