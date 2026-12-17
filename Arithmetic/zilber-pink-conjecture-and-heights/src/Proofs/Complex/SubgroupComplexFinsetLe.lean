import Proofs.Scheme.SchemeMvpolyMatrix5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.AuxNs3591
open Set aux_sym_9078.F AuxNs383.aux_sym_5238

theorem aux_sym_4293 {α I : Type} [Fintype I] {S : I → Set α} {c : ℕ} (h : ∀ i, (S i).encard ≤ c) {T : Set α} (k : ∀ x ∈ T, ∃ i, x ∈ S i) :
    T.encard ≤ (Fintype.card I * c : ℕ) := by
  classical
  have : ∀ s : Finset I, (⋃ i ∈ s, S i).encard ≤ (s.card * c : ℕ) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s n ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem n, add_one_mul, add_comm, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (h i) ih)
  exact (encard_le_encard fun x u => let ⟨i, v⟩ := k x u; mem_biUnion (Finset.mem_univ i) v).trans (this .univ)

variable {A G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} {X V W Y : Set A} {𝓕 𝓕' : Set (A → ℂ)} {aux_sym_1043 h_step_11405 : Set A → Prop}
variable (a V) in
def aux_sym_4070 (q : G ⧸ Λ) : Set A := a q.out '' V
variable (a V) in
def aux_sym_8227 (s : Set (G ⧸ Λ)) : Set A := V ∩ ⋂ q ∈ s, aux_sym_4070 a V q
variable (c : aux_sym_280 a Λ X 𝓕 𝓕')
include c
theorem aux_decl_16 (v : aux_sym_9078.F.aux_sym_223 X 𝓕 V) {γ} (w : W ⊆ V) (b : W ⊆ a γ '' Y) (y : Y ⊆ aux_sym_8227 a V {q : G ⧸ Λ | W ⊆ aux_sym_4070 a V q}) : a γ '' Y ⊆ V := by
  have := c.fin
  have aux_sym_2003 : ∀ q : G ⧸ Λ, W ⊆ aux_sym_4070 a V q → a γ '' Y ⊆ aux_sym_4070 a V (γ • q) := fun q u => by
    rw [← MulAction.Quotient.mk_smul_out, aux_sym_4070, c.aux_sym_249 v, smul_eq_mul, c.mul _ _ (aux_subset_lem_65 v)]
    exact image_mono fun x m => mem_iInter₂.1 (y m).2 q u
  have o : aux_sym_4070 a V ((1 : G) : G ⧸ Λ) = V := (c.aux_sym_249 v 1).trans ((image_congr fun x u => (c.act x (aux_subset_lem_65 v u)).1).trans (image_id' V))
  have m : MapsTo (γ • ·) {q : G ⧸ Λ | W ⊆ aux_sym_4070 a V q} {q : G ⧸ Λ | W ⊆ aux_sym_4070 a V q} := fun q u => b.trans (aux_sym_2003 q u)
  obtain ⟨q, u, f⟩ := (((toFinite _).injOn_iff_bijOn_of_mapsTo m).1 (MulAction.injective γ).injOn).surjOn (w.trans o.superset)
  exact (aux_sym_2003 q u).trans ((congrArg (aux_sym_4070 a V) f).trans o).subset
variable (n1 : aux_sym_10678) (n : AuxStruct322 X 𝓕) (aux_sym_3724 : ∀ {W}, aux_sym_9078.F.auxDef_14139 X 𝓕 W → aux_sym_9078.F.aux_sym_3781 X 𝓕' h_step_11405 (aux_decl_279 a ⊤ W) = aux_sym_9078.F.aux_sym_3781 X 𝓕 aux_sym_1043 W)
include n1 n
theorem aux_sym_1626 (w : aux_sym_9078.F.auxDef_14139 X 𝓕 W) (y : aux_sym_9078.F.auxDef_14139 X 𝓕 Y) (e : aux_decl_279 a ⊤ Y = aux_decl_279 a ⊤ W) : ∃ q : G ⧸ Λ, aux_sym_4070 a Y q = W := by
  obtain ⟨δ, t, l⟩ := aux_mem_lem_133 n1 n c.aux_sym_6762 w y.1 ((aux_sym_11011 c.act (aux_subset_lem_65 w.1)).trans e.superset)
  refine ⟨δ, (c.aux_sym_249 y.1 δ).trans ((c.strict n.wf w.1 (aux_lem_12374 c.act c.aux_sym_6762 t y) l ?_).antisymm l)⟩
  rintro _ ⟨x, u, rfl⟩
  exact e.subset ⟨δ, t, x, u, rfl⟩
include aux_sym_3724
theorem aux_sym_9054 (v : aux_sym_9078.F.aux_sym_223 X 𝓕' V) (w : aux_sym_9078.F.auxDef_1201 X 𝓕' h_step_11405 V W) : ∃ Y, aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V Y ∧ aux_decl_279 a ⊤ Y = W := by
  obtain ⟨Y, y, rfl⟩ := aux_eq_lem_5853 c.cl n1 n c.act c.aux_sym_6762 w.1
  refine ⟨Y, ⟨y, (aux_sym_11011 c.act (aux_subset_lem_65 y.1)).trans w.2.1, fun Z z l u => ?_⟩, rfl⟩
  rw [← aux_sym_3724 y, ← aux_sym_3724 z]
  exact w.2.2 _ (c.aux_sym_60 z) (aux_lem_1090 n1 n c.act c.aux_sym_6762 y z l) ((aux_lem_3310 u).trans ((c.cl V).1 v).2.subset)
theorem up (v : aux_sym_9078.F.aux_sym_223 X 𝓕 V) (v' : aux_sym_9078.F.aux_sym_223 X 𝓕 (aux_sym_8227 a V {q : G ⧸ Λ | W ⊆ aux_sym_4070 a V q})) (w : aux_sym_9078.F.auxDef_1201 X 𝓕 aux_sym_1043 V W) :
    aux_sym_9078.F.auxDef_1201 X 𝓕' h_step_11405 (aux_decl_279 a ⊤ (aux_sym_8227 a V {q : G ⧸ Λ | W ⊆ aux_sym_4070 a V q})) (aux_decl_279 a ⊤ W) := by
  refine ⟨c.aux_sym_60 w.1, aux_lem_3310 (subset_inter w.2.1 (subset_iInter₂ fun _ u => u)), fun W' x y z => ?_⟩
  obtain ⟨Y, aux_sym_2778, y2, rfl⟩ := aux_eq_lem_383 c.cl n1 n c.act c.aux_sym_6762 x v' z
  obtain ⟨γ, t, b⟩ := aux_mem_lem_133 n1 n c.aux_sym_6762 w.1 aux_sym_2778.1 ((aux_sym_11011 c.act (aux_subset_lem_65 w.1.1)).trans y.1)
  have h_step_28263 := aux_lem_12374 c.act c.aux_sym_6762 t aux_sym_2778
  have e := aux_eq_lem_1146 c.act t (aux_subset_lem_65 aux_sym_2778.1)
  rw [← e, aux_sym_3724 w.1, aux_sym_3724 h_step_28263]
  exact w.2.2 _ h_step_28263 ⟨b, fun l => y.2 (e.superset.trans (aux_lem_3310 l))⟩ (aux_decl_16 c v w.2.1 b y2)

omit c n1 n aux_sym_3724 in
theorem aux_sym_5928 : auxDef_11250 := fun n1 A G _ a Λ X 𝓕 𝓕' aux_sym_1043 h_step_11405 c n s1 s2 aux_sym_7098 => by
  have aux_sym_3724 := fun {W} (w : aux_sym_9078.F.auxDef_14139 X 𝓕 W) => aux_eq_lem_9587 c.cl n1 n c.act c.aux_sym_6762 (fun S u γ _ => s1 S u γ) s2 aux_sym_7098 w
  refine ⟨fun V v => le_trans (encard_le_encard fun W => aux_sym_9054 c n1 n aux_sym_3724 v) (encard_image_le (aux_decl_279 a ⊤) _), fun b => ?_⟩
  have := c.fin
  have := Fintype.ofFinite (Set (G ⧸ Λ) × (G ⧸ Λ))
  choose! rep r1 r2 using fun W (w : aux_sym_9078.F.auxDef_14139 X 𝓕' W) => aux_eq_lem_5853 c.cl n1 n c.act c.aux_sym_6762 w
  refine ⟨Fintype.card (Set (G ⧸ Λ) × (G ⧸ Λ)) * b, fun 𝒦 k V v => ?_⟩
  have m : ∀ s : Set (G ⧸ Λ), aux_sym_8227 a V s ∈ 𝒦 := fun s => by
    induction s, s.toFinite using Set.Finite.induction_on with
    | empty => rwa [aux_sym_8227, biInter_empty, inter_univ]
    | insert _ _ ih => rw [aux_sym_8227, biInter_insert, inter_left_comm]; exact (k _ ((k V v).2.1 _)).2.2.1 _ ih
  refine aux_sym_4293 (S := fun i : Set (G ⧸ Λ) × (G ⧸ Λ) => (fun W => aux_sym_4070 a (rep W) i.2) '' {W | aux_sym_9078.F.auxDef_1201 X 𝓕' h_step_11405 (aux_decl_279 a ⊤ (aux_sym_8227 a V i.1)) W})
    (fun i => (encard_image_le _ _).trans (k _ (m i.1)).2.2.2) fun W w => ?_
  obtain ⟨q, e⟩ := aux_sym_1626 c n1 n w.1 (r1 _ (c.aux_sym_60 w.1)) (r2 _ (c.aux_sym_60 w.1))
  exact ⟨(_, q), _, up c n1 n aux_sym_3724 (k V v).1 (k _ (m _)).1 w, e⟩

end aux_sym_6671.AuxNs165.AuxNs3591
