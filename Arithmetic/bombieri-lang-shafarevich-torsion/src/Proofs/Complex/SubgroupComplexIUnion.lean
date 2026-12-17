import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

namespace aux_sym_9078.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

private def subgroupDef_46 (a : G → A → A) (Γ : Subgroup G) (X : Set A) : Prop :=
  ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)

private def subgroupComplexDef (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ W, aux_sym_223 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, aux_sym_223 X 𝓕 (a γ '' W)

private lemma aux_sym_9938 (h : subgroupDef_46 a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) : a γ τ ∈ X :=
  ((h τ hτ).2 γ hγ).1

private lemma aux_eq_lem_11418 (h : subgroupDef_46 a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) :
    a γ⁻¹ (a γ τ) = τ := by
  have := ((h τ hτ).2 γ hγ).2 γ⁻¹ (inv_mem hγ)
  rw [inv_mul_cancel, (h τ hτ).1] at this
  exact this.symm

private lemma aux_subset_lem_207 (h : subgroupDef_46 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A}
    (hW : W ⊆ X) :
    a γ '' W ⊆ X := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact aux_sym_9938 h hγ (hW hτ)

private lemma aux_eq_lem_1147 (h : subgroupDef_46 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ⁻¹ '' (a γ '' W) = W := by
  rw [image_image]
  conv_rhs => rw [← image_id W]
  exact image_congr fun τ hτ => aux_eq_lem_11418 h hγ (hW hτ)

private lemma aux_eq_lem_717 (h : subgroupDef_46 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ '' (a γ⁻¹ '' W) = W := by
  have := aux_eq_lem_1147 h (inv_mem hγ) hW
  rwa [inv_inv] at this

private lemma aux_sym_11011 (h : subgroupDef_46 a Γ X) {W : Set A} (hW : W ⊆ X) : W ⊆ aux_decl_279 a Γ W :=
  fun τ hτ => ⟨1, Γ.one_mem, τ, hτ, (h τ (hW hτ)).1.symm⟩

private lemma aux_lem_3310 {W W' : Set A} (hW : W ⊆ W') : aux_decl_279 a Γ W ⊆ aux_decl_279 a Γ W' := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact ⟨γ, hγ, τ, hW hτ, rfl⟩

private lemma aux_subset_lem_46 (h : subgroupDef_46 a Γ X) {W : Set A} (hW : W ⊆ X) : aux_decl_279 a Γ W ⊆ X := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact aux_sym_9938 h hγ (hW hτ)

private lemma aux_eq_lem_3367 (h : subgroupDef_46 a Γ X) {W : Set A} (hW : W ⊆ X) :
    aux_decl_279 a Γ (aux_decl_279 a Γ W) = aux_decl_279 a Γ W := by
  refine subset_antisymm ?_ (aux_sym_11011 h (aux_subset_lem_46 h hW))
  rintro _ ⟨δ, hδ, _, ⟨γ, hγ, τ, hτ, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩

private lemma aux_eq_lem_1146 (h : subgroupDef_46 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    aux_decl_279 a Γ (a γ '' W) = aux_decl_279 a Γ W := by
  apply subset_antisymm
  · rintro _ ⟨δ, hδ, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩
  · rintro _ ⟨δ, hδ, τ, hτ, rfl⟩
    refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), a γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [((h (a γ τ) (aux_sym_9938 h hγ (hW hτ))).2 γ⁻¹ (inv_mem hγ)).2 δ hδ, aux_eq_lem_11418 h hγ (hW hτ)]

private lemma i_union_eq_lem_11 (W : Set A) : aux_decl_279 a Γ W = ⋃₀ {Y | ∃ γ ∈ Γ, Y = a γ '' W} := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨a γ '' W, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', hτ', rfl⟩

private lemma aux_eq_lem_2593 (Y Z : Set A) : aux_decl_279 a Γ (Y ∪ Z) = aux_decl_279 a Γ Y ∪ aux_decl_279 a Γ Z := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ' | hτ', rfl⟩
    exacts [Or.inl ⟨γ, hγ, τ', hτ', rfl⟩, Or.inr ⟨γ, hγ, τ', hτ', rfl⟩]
  · rintro (⟨γ, hγ, τ', hτ', rfl⟩ | ⟨γ, hγ, τ', hτ', rfl⟩)
    exacts [⟨γ, hγ, τ', Or.inl hτ', rfl⟩, ⟨γ, hγ, τ', Or.inr hτ', rfl⟩]

private lemma aux_eq_lem_5006 : aux_decl_279 a Γ (∅ : Set A) = ∅ := by
  ext τ
  constructor
  · rintro ⟨_, _, _, hτ, _⟩
    exact hτ.elim
  · intro hτ
    exact hτ.elim

private lemma aux_subset_lem_65 {W : Set A} (hW : aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma mem_of_i_union_lem_6 (hempty : aux_sym_223 X 𝓕 ∅)
    (hunion : ∀ Y Z, aux_sym_223 X 𝓕 Y → aux_sym_223 X 𝓕 Z → aux_sym_223 X 𝓕 (Y ∪ Z)) {W : Set A}
    (hW : auxDef_14139 X 𝓕 W) {𝒞 : Set (Set A)} (h𝒞 : 𝒞.Finite) (aux_sym_446 : ∀ Y ∈ 𝒞, aux_sym_223 X 𝓕 Y)
    (hsub : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  suffices H : (∀ Y ∈ 𝒞, aux_sym_223 X 𝓕 Y) → aux_sym_223 X 𝓕 (⋃₀ 𝒞) ∧ (W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) from
    (H aux_sym_446).2 hsub
  clear aux_sym_446 hsub
  induction 𝒞, h𝒞 using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨by rw [sUnion_empty]; exact hempty, fun hW' => ?_⟩
    obtain ⟨τ, hτ⟩ := hW.2.1
    exact absurd (hW' hτ) (by simp)
  | @insert Y 𝒞 _ _ ih =>
    intro aux_sym_446
    obtain ⟨h1, h2⟩ := ih fun Z aux_sym_5944 => aux_sym_446 Z (mem_insert_of_mem _ aux_sym_5944)
    have hY := aux_sym_446 Y (mem_insert _ _)
    rw [sUnion_insert]
    refine ⟨hunion _ _ hY h1, fun hsub => ?_⟩
    rcases hW.2.2 _ _ hY h1 hsub with hWY | hWY
    · exact ⟨Y, mem_insert _ _, hWY⟩
    · obtain ⟨Z, aux_sym_5944, aux_sym_1113⟩ := h2 hWY
      exact ⟨Z, mem_insert_of_mem _ aux_sym_5944, aux_sym_1113⟩

private lemma aux_subset_lem_38 {W W' : Set A} (hW : W ⊆ W') : aux_decl_20 X 𝓕 W ⊆ aux_decl_20 X 𝓕 W' := by
  rintro n ⟨c, hc, hc'⟩
  exact ⟨c, hc, fun i => ⟨(hc' i).1, (hc' i).2.trans hW⟩⟩

private lemma aux_mem_lem_608 {W : Set A} {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ aux_decl_20 X 𝓕 W) :
    m ∈ aux_decl_20 X 𝓕 W := by
  obtain ⟨c, hc, hc'⟩ := hn
  exact ⟨c ∘ Fin.castLE (by omega), hc.comp (Fin.strictMono_castLE _), fun i => hc' _⟩

private lemma aux_lem_12374 (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : auxDef_14139 X 𝓕 W) : auxDef_14139 X 𝓕 (a γ '' W) := by
  have h_step_50407 := aux_subset_lem_65 hW.1
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨(hfin W hW.1).2 γ hγ, hW.2.1.image _, fun Y Z hY aux_sym_5944 hsub => ?_⟩
  have h_step_11006 : W ⊆ a γ⁻¹ '' Y ∪ a γ⁻¹ '' Z := by
    intro w hw
    have hw' := aux_eq_lem_11418 h hγ (h_step_50407 hw)
    rcases hsub (mem_image_of_mem _ hw) with hy | hy
    · exact Or.inl ⟨_, hy, hw'⟩
    · exact Or.inr ⟨_, hy, hw'⟩
  rcases hW.2.2 _ _ ((hfin Y hY).2 _ hγ') ((hfin Z aux_sym_5944).2 _ hγ') h_step_11006 with hWY | aux_sym_1113
  · exact Or.inl ((image_mono hWY).trans (aux_eq_lem_717 h hγ (aux_subset_lem_65 hY)).subset)
  · exact Or.inr ((image_mono aux_sym_1113).trans (aux_eq_lem_717 h hγ (aux_subset_lem_65 aux_sym_5944)).subset)

private lemma aux_subset_lem_24 (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) : aux_decl_20 X 𝓕 (a γ '' W) ⊆ aux_decl_20 X 𝓕 W := by
  rintro n ⟨c, hc, h_step_37944⟩
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have h_step_31711 : ∀ i, c i ⊆ X := fun i => (h_step_37944 i).2.trans (aux_subset_lem_207 h hγ hW)
  refine ⟨fun i => a γ⁻¹ '' c i, fun i j hij => ?_,
    fun i => ⟨aux_lem_12374 h hfin hγ' (h_step_37944 i).1, ?_⟩⟩
  · refine lt_of_le_of_ne (image_mono (hc hij).le) fun heq => (hc hij).ne ?_
    have heq' : a γ⁻¹ '' c i = a γ⁻¹ '' c j := heq
    calc c i = a γ '' (a γ⁻¹ '' c i) := (aux_eq_lem_717 h hγ (h_step_31711 i)).symm
      _ = a γ '' (a γ⁻¹ '' c j) := by rw [heq']
      _ = c j := aux_eq_lem_717 h hγ (h_step_31711 j)
  · exact (image_mono (h_step_37944 i).2).trans (aux_eq_lem_1147 h hγ hW).subset

private lemma aux_lem_13220 (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (hfin : subgroupComplexDef a Γ X 𝓕) {W : Set A}
    (hW : aux_sym_223 X 𝓕 W) : aux_sym_223 X 𝓕 (aux_decl_279 a Γ W) := by
  rw [i_union_eq_lem_11]
  refine ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 ?_).1
  rintro Y ⟨γ, hγ, rfl⟩
  exact (hfin W hW).2 γ hγ

private lemma aux_mem_lem_133 (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (hfin : subgroupComplexDef a Γ X 𝓕)
    {Z W : Set A} (aux_sym_5944 : auxDef_14139 X 𝓕 Z) (hW : aux_sym_223 X 𝓕 W) (hZW : Z ⊆ aux_decl_279 a Γ W) :
    ∃ γ ∈ Γ, Z ⊆ a γ '' W := by
  have aux_sym_446 : ∀ Y ∈ {Y | ∃ γ ∈ Γ, Y = a γ '' W}, aux_sym_223 X 𝓕 Y := by
    rintro Y ⟨γ, hγ, rfl⟩
    exact (hfin W hW).2 γ hγ
  obtain ⟨Y, ⟨γ, hγ, rfl⟩, hY⟩ :=
    ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 aux_sym_446).2 Z aux_sym_5944 (by rwa [← i_union_eq_lem_11])
  exact ⟨γ, hγ, hY⟩

private lemma aux_eq_lem_13669 (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (h : subgroupDef_46 a Γ X)
    (hfin : subgroupComplexDef a Γ X 𝓕) {Z : Set A} (aux_sym_5944 : auxDef_14139 X 𝓕 Z) :
    aux_decl_20 X 𝓕 (aux_decl_279 a Γ Z) = aux_decl_20 X 𝓕 Z := by
  refine Subset.antisymm ?_ (aux_subset_lem_38 (aux_sym_11011 h (aux_subset_lem_65 aux_sym_5944.1)))
  rintro n ⟨c, hc, h_step_12891⟩
  obtain ⟨γ, hγ, hlast⟩ :=
    aux_mem_lem_133 n1 hno hfin (h_step_12891 (Fin.last n)).1 aux_sym_5944.1 (h_step_12891 (Fin.last n)).2
  exact aux_subset_lem_24 h hfin hγ (aux_subset_lem_65 aux_sym_5944.1)
    ⟨c, hc, fun i => ⟨(h_step_12891 i).1, (hc.monotone (Fin.le_last i)).trans hlast⟩⟩

private lemma aux_lem_1090 (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (h : subgroupDef_46 a Γ X)
    (hfin : subgroupComplexDef a Γ X 𝓕) {Y Z : Set A} (hY : auxDef_14139 X 𝓕 Y) (aux_sym_5944 : auxDef_14139 X 𝓕 Z)
    (h_step_4428 : Y ⊂ Z) : aux_decl_279 a Γ Y ⊂ aux_decl_279 a Γ Z := by
  refine lt_of_le_of_ne (aux_lem_3310 h_step_4428.le) fun heq => ?_
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 Y hY).2 Z aux_sym_5944 h_step_4428
  have hc : aux_decl_20 X 𝓕 Y = aux_decl_20 X 𝓕 Z := by
    rw [← aux_eq_lem_13669 n1 hno h hfin hY, ← aux_eq_lem_13669 n1 hno h hfin aux_sym_5944, heq]
  have hd : dim X 𝓕 Y = dim X 𝓕 Z := by simp only [dim, hc]
  omega

private lemma aux_lem_20753 (h_step_42591 : ∀ W, aux_sym_223 X 𝓕' W ↔ aux_sym_223 X 𝓕 W ∧ aux_decl_279 a Γ W = W)
    (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕) {W : Set A}
    (hW : auxDef_14139 X 𝓕 W) :
    auxDef_14139 X 𝓕' (aux_decl_279 a Γ W) := by
  have h_step_50407 := aux_subset_lem_65 hW.1
  refine ⟨(h_step_42591 _).2 ⟨aux_lem_13220 n1 hno hfin hW.1, aux_eq_lem_3367 h h_step_50407⟩,
    hW.2.1.mono (aux_sym_11011 h h_step_50407), ?_⟩
  intro Y Z hY aux_sym_5944 hsub
  rw [h_step_42591] at hY aux_sym_5944
  rcases hW.2.2 Y Z hY.1 aux_sym_5944.1 ((aux_sym_11011 h h_step_50407).trans hsub) with hWY | aux_sym_1113
  · left
    rw [← hY.2]
    exact aux_lem_3310 hWY
  · right
    rw [← aux_sym_5944.2]
    exact aux_lem_3310 aux_sym_1113

private lemma aux_eq_lem_5853 (h_step_42591 : ∀ W, aux_sym_223 X 𝓕' W ↔ aux_sym_223 X 𝓕 W ∧ aux_decl_279 a Γ W = W)
    (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕) {W' : Set A}
    (hW' : auxDef_14139 X 𝓕' W') :
    ∃ Y, auxDef_14139 X 𝓕 Y ∧ aux_decl_279 a Γ Y = W' := by
  obtain ⟨aux_sym_446, hst⟩ := (h_step_42591 W').1 hW'.1
  have h_step_38572 : aux_sym_223 X 𝓕' ∅ := (h_step_42591 ∅).2 ⟨hno.empty, aux_eq_lem_5006⟩
  have h_step_22199 : ∀ Y Z, aux_sym_223 X 𝓕' Y → aux_sym_223 X 𝓕' Z → aux_sym_223 X 𝓕' (Y ∪ Z) := fun Y Z hY aux_sym_5944 => by
    rw [h_step_42591] at hY aux_sym_5944 ⊢
    exact ⟨hno.union _ _ hY.1 aux_sym_5944.1, by rw [aux_eq_lem_2593, hY.2, aux_sym_5944.2]⟩
  obtain ⟨h_step_12276, hcover⟩ := (n1 A X 𝓕 hno).2.1 W' aux_sym_446
  set aux_decl_481 := {Y | Maximal (fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ W') Y}
  have h_step_1732 : ∀ Y ∈ aux_decl_481, auxDef_14139 X 𝓕 Y ∧ Y ⊆ W' := fun Y hY =>
    Maximal.prop (P := fun Y => auxDef_14139 X 𝓕 Y ∧ Y ⊆ W') hY
  have hsub : W' ⊆ ⋃₀ (aux_decl_279 a Γ '' aux_decl_481) := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨Y, hY, h_step_20570⟩ := hx
    exact ⟨aux_decl_279 a Γ Y, mem_image_of_mem _ hY, aux_sym_11011 h (aux_subset_lem_65 (h_step_1732 Y hY).1.1) h_step_20570⟩
  have h_step_22216 : ∀ Y' ∈ aux_decl_279 a Γ '' aux_decl_481, aux_sym_223 X 𝓕' Y' := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (h_step_42591 _).2 ⟨aux_lem_13220 n1 hno hfin (h_step_1732 Y hY).1.1,
      aux_eq_lem_3367 h (aux_subset_lem_65 (h_step_1732 Y hY).1.1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, h_step_43517⟩ :=
    mem_of_i_union_lem_6 h_step_38572 h_step_22199 hW' (h_step_12276.image _) h_step_22216 hsub
  refine ⟨Y, (h_step_1732 Y hY).1, Subset.antisymm ?_ h_step_43517⟩
  calc aux_decl_279 a Γ Y ⊆ aux_decl_279 a Γ W' := aux_lem_3310 (h_step_1732 Y hY).2
    _ = W' := hst

private lemma aux_eq_lem_383 (h_step_42591 : ∀ W, aux_sym_223 X 𝓕' W ↔ aux_sym_223 X 𝓕 W ∧ aux_decl_279 a Γ W = W)
    (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕) {W' V : Set A}
    (hW' : auxDef_14139 X 𝓕' W') (hV : aux_sym_223 X 𝓕 V)
    (hsub : W' ⊆ aux_decl_279 a Γ V) : ∃ W, auxDef_14139 X 𝓕 W ∧ W ⊆ V ∧ aux_decl_279 a Γ W = W' := by
  obtain ⟨Z, aux_sym_5944, rfl⟩ := aux_eq_lem_5853 h_step_42591 n1 hno h hfin hW'
  have h_step_24688 := aux_subset_lem_65 aux_sym_5944.1
  obtain ⟨γ, hγ, h_step_14523⟩ := aux_mem_lem_133 n1 hno hfin aux_sym_5944 hV ((aux_sym_11011 h h_step_24688).trans hsub)
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨a γ⁻¹ '' Z, aux_lem_12374 h hfin hγ' aux_sym_5944, ?_, aux_eq_lem_1146 h hγ' h_step_24688⟩
  calc a γ⁻¹ '' Z ⊆ a γ⁻¹ '' (a γ '' V) := image_mono h_step_14523
    _ = V := aux_eq_lem_1147 h hγ (aux_subset_lem_65 hV)

private lemma aux_sym_5685 (h_step_42591 : ∀ W, aux_sym_223 X 𝓕' W ↔ aux_sym_223 X 𝓕 W ∧ aux_decl_279 a Γ W = W)
    (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕) {W' V' : Set A}
    (hW' : auxDef_14139 X 𝓕' W')
    (hV' : auxDef_14139 X 𝓕' V') (hWV : W' ⊂ V') : dim X 𝓕 W' < dim X 𝓕 V' := by
  obtain ⟨Y, hY, rfl⟩ := aux_eq_lem_5853 h_step_42591 n1 hno h hfin hV'
  obtain ⟨W, hW, hWY, rfl⟩ := aux_eq_lem_383 h_step_42591 n1 hno h hfin hW' hY.1 hWV.subset
  have aux_sym_8036 : W ≠ Y := by
    rintro rfl
    exact hWV.ne rfl
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 W hW).2 Y hY (ssubset_iff_subset_ne.2 ⟨hWY, aux_sym_8036⟩)
  unfold dim at hlt ⊢
  rwa [aux_eq_lem_13669 n1 hno h hfin hW, aux_eq_lem_13669 n1 hno h hfin hY]

private lemma aux_eq_lem_3999 (h_step_42591 : ∀ W, aux_sym_223 X 𝓕' W ↔ aux_sym_223 X 𝓕 W ∧ aux_decl_279 a Γ W = W)
    (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕) {W : Set A}
    (hW : aux_decl_279 a Γ W ⊆ W) :
    aux_decl_20 X 𝓕' W = aux_decl_20 X 𝓕 W := by
  apply Subset.antisymm
  · rintro n ⟨c, hc, h_step_37944⟩
    have hd : StrictMono fun i => dim X 𝓕 (c i) := fun i j hij =>
      aux_sym_5685 h_step_42591 n1 hno h hfin (h_step_37944 i).1 (h_step_37944 j).1 (hc hij)
    have key : ∀ k (hk : k < n + 1), k ≤ dim X 𝓕 (c ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hd (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))))
    obtain ⟨Y, hY, h_step_43800⟩ := aux_eq_lem_5853 h_step_42591 n1 hno h hfin (h_step_37944 (Fin.last n)).1
    have hdim : dim X 𝓕 (c (Fin.last n)) = dim X 𝓕 Y := by
      unfold dim
      rw [← h_step_43800, aux_eq_lem_13669 n1 hno h hfin hY]
    have hYW : Y ⊆ W := (aux_sym_11011 h (aux_subset_lem_65 hY.1)).trans (h_step_43800 ▸ (h_step_37944 _).2)
    refine aux_mem_lem_608 (key n (Nat.lt_succ_self n)) ?_
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hdim]
    exact aux_subset_lem_38 hYW ((n1 A X 𝓕 hno).2.2.2.2 Y hY).1.1
  · rintro n ⟨c, hc, h_step_37944⟩
    exact ⟨fun i => aux_decl_279 a Γ (c i),
      fun i j hij => aux_lem_1090 n1 hno h hfin (h_step_37944 i).1 (h_step_37944 j).1 (hc hij),
      fun i => ⟨aux_lem_20753 h_step_42591 n1 hno h hfin (h_step_37944 i).1, (aux_lem_3310 (h_step_37944 i).2).trans hW⟩⟩

private lemma aux_eq_lem_2910 (h_step_42591 : ∀ W, aux_sym_223 X 𝓕' W ↔ aux_sym_223 X 𝓕 W ∧ aux_decl_279 a Γ W = W)
    (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕) {W : Set A}
    (hW : auxDef_14139 X 𝓕 W) : dim X 𝓕' (aux_decl_279 a Γ W) = dim X 𝓕 W := by
  have h_step_50407 := aux_subset_lem_65 hW.1
  unfold dim
  rw [aux_eq_lem_3999 h_step_42591 n1 hno h hfin (aux_eq_lem_3367 h h_step_50407).subset,
    aux_eq_lem_13669 n1 hno h hfin hW]

private lemma aux_eq_lem_4375 (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕) {γ : G} (hγ : γ ∈ Γ)
    {W : Set A} (hW : W ⊆ X) : dim X 𝓕 (a γ '' W) = dim X 𝓕 W := by
  unfold dim
  congr 1
  refine Subset.antisymm (aux_subset_lem_24 h hfin hγ hW) ?_
  have := aux_subset_lem_24 (𝓕 := 𝓕) h hfin (Γ.inv_mem hγ) (aux_subset_lem_207 h hγ hW)
  rwa [aux_eq_lem_1147 h hγ hW] at this

private lemma aux_eq_lem_9587 (h_step_42591 : ∀ W, aux_sym_223 X 𝓕' W ↔ aux_sym_223 X 𝓕 W ∧ aux_decl_279 a Γ W = W)
    (n1 : aux_sym_10678) (hno : AuxStruct322 X 𝓕) (h : subgroupDef_46 a Γ X) (hfin : subgroupComplexDef a Γ X 𝓕)
    {aux_sym_1043 h_step_11405 : Set A → Prop}
    (h_step_32231 : ∀ S, aux_sym_1043 S → ∀ γ ∈ Γ, aux_sym_1043 (a γ '' S))
    (h_step_52079 : ∀ S', h_step_11405 S' ↔ ∃ S, aux_sym_1043 S ∧ S' = aux_decl_279 a Γ S) (hs : auxDef_10868 X 𝓕 aux_sym_1043) {W : Set A}
    (hW : auxDef_14139 X 𝓕 W) : aux_sym_3781 X 𝓕' h_step_11405 (aux_decl_279 a Γ W) = aux_sym_3781 X 𝓕 aux_sym_1043 W := by
  have h_step_50407 := aux_subset_lem_65 hW.1
  have h_step_10179 : {n | ∃ S', h_step_11405 S' ∧ aux_decl_279 a Γ W ⊆ S' ∧ dim X 𝓕' S' = n} =
      {n | ∃ S, aux_sym_1043 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} := by
    ext n
    constructor
    · rintro ⟨S', hS', h_step_27481, rfl⟩
      obtain ⟨S, hS, rfl⟩ := (h_step_52079 S').1 hS'
      have h_step_54617 := hs.1 S hS
      obtain ⟨γ, hγ, h_step_18403⟩ :=
        aux_mem_lem_133 n1 hno hfin hW h_step_54617.1 ((aux_sym_11011 h h_step_50407).trans h_step_27481)
      exact ⟨a γ '' S, h_step_32231 S hS γ hγ, h_step_18403, by
        rw [aux_eq_lem_4375 h hfin hγ (aux_subset_lem_65 h_step_54617.1), aux_eq_lem_2910 h_step_42591 n1 hno h hfin h_step_54617]⟩
    · rintro ⟨S, hS, h_step_18403, rfl⟩
      exact ⟨aux_decl_279 a Γ S, (h_step_52079 _).2 ⟨S, hS, rfl⟩, aux_lem_3310 h_step_18403,
        aux_eq_lem_2910 h_step_42591 n1 hno h hfin (hs.1 S hS)⟩
  unfold aux_sym_3781
  rw [h_step_10179, aux_eq_lem_2910 h_step_42591 n1 hno h hfin hW]

end aux_sym_9078.F

theorem aux_sym_9078.F.aux_lem_1952 : aux_sym_9078.F.aux_sym_10678 → aux_sym_9078.F.subgroupComplexDef_8 := by
  intro n1 A G _ a Γ X 𝓕 𝓕' aux_sym_1043 h_step_11405 hno h hfin h_step_42591 h_step_32231 h_step_52079 hs
  have h_step_38572 : aux_sym_223 X 𝓕' ∅ := (h_step_42591 ∅).2 ⟨hno.empty, aux_eq_lem_5006⟩
  have h_step_22199 : ∀ Y Z, aux_sym_223 X 𝓕' Y → aux_sym_223 X 𝓕' Z → aux_sym_223 X 𝓕' (Y ∪ Z) := fun Y Z hY aux_sym_5944 => by
    rw [h_step_42591] at hY aux_sym_5944 ⊢
    exact ⟨hno.union _ _ hY.1 aux_sym_5944.1, by rw [aux_eq_lem_2593, hY.2, aux_sym_5944.2]⟩
  have hX : aux_decl_20 X 𝓕' X = aux_decl_20 X 𝓕 X :=
    aux_eq_lem_3999 h_step_42591 n1 hno h hfin (aux_subset_lem_46 h subset_rfl)
  refine ⟨⟨h_step_38572, h_step_22199, fun 𝒞 aux_sym_8036 h𝒞 => hno.wf 𝒞 aux_sym_8036 fun Y hY => ((h_step_42591 Y).1 (h𝒞 Y hY)).1,
    hX ▸ hno.bdd⟩, fun W hW => aux_lem_20753 h_step_42591 n1 hno h hfin hW, hX, ?_, ?_⟩
  · refine ⟨fun S' hS' => ?_, fun W' hW' => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := (h_step_52079 S').1 hS'
      exact aux_lem_20753 h_step_42591 n1 hno h hfin (hs.1 S hS)
    · obtain ⟨Y, hY, rfl⟩ := aux_eq_lem_5853 h_step_42591 n1 hno h hfin hW'
      obtain ⟨S, ⟨hS, h_step_2905⟩, h_step_26215⟩ := hs.2 Y hY
      refine ⟨aux_decl_279 a Γ S, ⟨(h_step_52079 _).2 ⟨S, hS, rfl⟩, aux_lem_3310 h_step_2905⟩, ?_⟩
      rintro S' ⟨hS', h_step_24364⟩
      obtain ⟨T, hT, rfl⟩ := (h_step_52079 S').1 hS'
      have h_step_1003 : T ⊆ X := aux_subset_lem_65 (hs.1 T hT).1
      obtain ⟨γ, hγ, h_step_27748⟩ := aux_mem_lem_133 n1 hno hfin hY (hs.1 T hT).1
        ((aux_sym_11011 h (aux_subset_lem_65 hY.1)).trans h_step_24364)
      calc aux_decl_279 a Γ S ⊆ aux_decl_279 a Γ (a γ '' T) := aux_lem_3310 (h_step_26215 ⟨h_step_32231 T hT γ hγ, h_step_27748⟩)
        _ = aux_decl_279 a Γ T := aux_eq_lem_1146 h hγ h_step_1003
  · intro h_step_45595 V' hV'
    obtain ⟨V, hV, rfl⟩ := aux_eq_lem_5853 h_step_42591 n1 hno h hfin hV'
    refine ((h_step_45595 V hV).image (aux_decl_279 a Γ)).subset ?_
    rintro W' ⟨hW', h_step_17693, hmax⟩
    obtain ⟨W, hW, hWV, rfl⟩ := aux_eq_lem_383 h_step_42591 n1 hno h hfin hW' hV.1 h_step_17693
    refine ⟨W, ⟨hW, hWV, fun U hU hWU hUV => ?_⟩, rfl⟩
    have := hmax (aux_decl_279 a Γ U) (aux_lem_20753 h_step_42591 n1 hno h hfin hU)
      (aux_lem_1090 n1 hno h hfin hW hU hWU) (aux_lem_3310 hUV)
    rwa [aux_eq_lem_9587 h_step_42591 n1 hno h hfin h_step_32231 h_step_52079 hs hW,
      aux_eq_lem_9587 h_step_42591 n1 hno h hfin h_step_32231 h_step_52079 hs hU] at this
