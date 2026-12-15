import Mathlib
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2
set_option autoImplicit false

namespace MatrixLinearNs2372.F

open Set

variable {A G : Type} [Group G] {a : G → A → A} {Γ : Subgroup G} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)}

private def IsCoreArithmeticMemPred40 (a : G → A → A) (Γ : Subgroup G) (X : Set A) : Prop :=
  ∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)

private def IsAbsExistsPred64 (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 : Set (A → ℂ)) : Prop :=
  ∀ W, Closed2 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed2 X 𝓕 (a γ '' W)

private lemma polynomial_rings_mem_lem_578 (h : IsCoreArithmeticMemPred40 a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) : a γ τ ∈ X :=
  ((h τ hτ).2 γ hγ).1

private lemma core_arithmetic_eq_lem_17706 (h : IsCoreArithmeticMemPred40 a Γ X) {γ : G} (hγ : γ ∈ Γ) {τ : A} (hτ : τ ∈ X) :
    a γ⁻¹ (a γ τ) = τ := by
  have := ((h τ hτ).2 γ hγ).2 γ⁻¹ (inv_mem hγ)
  rw [inv_mul_cancel, (h τ hτ).1] at this
  exact this.symm

private lemma core_arithmetic_subset_lem_58 (h : IsCoreArithmeticMemPred40 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A}
    (hW : W ⊆ X) :
    a γ '' W ⊆ X := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact polynomial_rings_mem_lem_578 h hγ (hW hτ)

private lemma core_arithmetic_eq_lem_1604 (h : IsCoreArithmeticMemPred40 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ⁻¹ '' (a γ '' W) = W := by
  rw [image_image]
  conv_rhs => rw [← image_id W]
  exact image_congr fun τ hτ => core_arithmetic_eq_lem_17706 h hγ (hW hτ)

private lemma core_arithmetic_eq_lem_952 (h : IsCoreArithmeticMemPred40 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    a γ '' (a γ⁻¹ '' W) = W := by
  have := core_arithmetic_eq_lem_1604 h (inv_mem hγ) hW
  rwa [inv_inv] at this

private lemma core_arithmetic_subset_lem_70 (h : IsCoreArithmeticMemPred40 a Γ X) {W : Set A} (hW : W ⊆ X) : W ⊆ IsAbsExistsPred10 a Γ W :=
  fun τ hτ => ⟨1, Γ.one_mem, τ, hτ, (h τ (hW hτ)).1.symm⟩

private lemma core_arithmetic_subset_lem_8 {W W' : Set A} (hW : W ⊆ W') : IsAbsExistsPred10 a Γ W ⊆ IsAbsExistsPred10 a Γ W' := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact ⟨γ, hγ, τ, hW hτ, rfl⟩

private lemma core_arithmetic_subset_lem_18 (h : IsCoreArithmeticMemPred40 a Γ X) {W : Set A} (hW : W ⊆ X) : IsAbsExistsPred10 a Γ W ⊆ X := by
  rintro _ ⟨γ, hγ, τ, hτ, rfl⟩
  exact polynomial_rings_mem_lem_578 h hγ (hW hτ)

private lemma core_arithmetic_eq_lem_5028 (h : IsCoreArithmeticMemPred40 a Γ X) {W : Set A} (hW : W ⊆ X) :
    IsAbsExistsPred10 a Γ (IsAbsExistsPred10 a Γ W) = IsAbsExistsPred10 a Γ W := by
  refine subset_antisymm ?_ (core_arithmetic_subset_lem_70 h (core_arithmetic_subset_lem_18 h hW))
  rintro _ ⟨δ, hδ, _, ⟨γ, hγ, τ, hτ, rfl⟩, rfl⟩
  exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩

private lemma core_arithmetic_eq_lem_1602 (h : IsCoreArithmeticMemPred40 a Γ X) {γ : G} (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) :
    IsAbsExistsPred10 a Γ (a γ '' W) = IsAbsExistsPred10 a Γ W := by
  apply subset_antisymm
  · rintro _ ⟨δ, hδ, _, ⟨τ, hτ, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, τ, hτ, (((h τ (hW hτ)).2 γ hγ).2 δ hδ).symm⟩
  · rintro _ ⟨δ, hδ, τ, hτ, rfl⟩
    refine ⟨δ * γ⁻¹, mul_mem hδ (inv_mem hγ), a γ τ, ⟨τ, hτ, rfl⟩, ?_⟩
    rw [((h (a γ τ) (polynomial_rings_mem_lem_578 h hγ (hW hτ))).2 γ⁻¹ (inv_mem hγ)).2 δ hδ, core_arithmetic_eq_lem_17706 h hγ (hW hτ)]

private lemma abs_exists_lem_480 (W : Set A) : IsAbsExistsPred10 a Γ W = ⋃₀ {Y | ∃ γ ∈ Γ, Y = a γ '' W} := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨a γ '' W, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', hτ', rfl⟩

private lemma abs_eq_lem_250 (Y Z : Set A) : IsAbsExistsPred10 a Γ (Y ∪ Z) = IsAbsExistsPred10 a Γ Y ∪ IsAbsExistsPred10 a Γ Z := by
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ', hτ' | hτ', rfl⟩
    exacts [Or.inl ⟨γ, hγ, τ', hτ', rfl⟩, Or.inr ⟨γ, hγ, τ', hτ', rfl⟩]
  · rintro (⟨γ, hγ, τ', hτ', rfl⟩ | ⟨γ, hγ, τ', hτ', rfl⟩)
    exacts [⟨γ, hγ, τ', Or.inl hτ', rfl⟩, ⟨γ, hγ, τ', Or.inr hτ', rfl⟩]

private lemma core_arithmetic_subset_lem_26 : IsAbsExistsPred10 a Γ (∅ : Set A) = ∅ := by
  ext τ
  constructor
  · rintro ⟨_, _, _, hτ, _⟩
    exact hτ.elim
  · intro hτ
    exact hτ.elim

private lemma core_arithmetic_subset_lem_24 {W : Set A} (hW : Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma core_arithmetic_exists_lem_1148 (hempty : Closed2 X 𝓕 ∅)
    (hunion : ∀ Y Z, Closed2 X 𝓕 Y → Closed2 X 𝓕 Z → Closed2 X 𝓕 (Y ∪ Z)) {W : Set A}
    (hW : Subvariety X 𝓕 W) {𝒞 : Set (Set A)} (h𝒞 : 𝒞.Finite) (polynomial_rings_eq_lem_148 : ∀ Y ∈ 𝒞, Closed2 X 𝓕 Y)
    (hsub : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  suffices H : (∀ Y ∈ 𝒞, Closed2 X 𝓕 Y) → Closed2 X 𝓕 (⋃₀ 𝒞) ∧ (W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) from
    (H polynomial_rings_eq_lem_148).2 hsub
  clear polynomial_rings_eq_lem_148 hsub
  induction 𝒞, h𝒞 using Set.Finite.induction_on with
  | empty =>
    intro _
    refine ⟨by rw [sUnion_empty]; exact hempty, fun hW' => ?_⟩
    obtain ⟨τ, hτ⟩ := hW.2.1
    exact absurd (hW' hτ) (by simp)
  | @insert Y 𝒞 _ _ ih =>
    intro polynomial_rings_eq_lem_148
    obtain ⟨h1, h2⟩ := ih fun Z IsConvexMeasureExistsPred82 => polynomial_rings_eq_lem_148 Z (mem_insert_of_mem _ IsConvexMeasureExistsPred82)
    have hY := polynomial_rings_eq_lem_148 Y (mem_insert _ _)
    rw [sUnion_insert]
    refine ⟨hunion _ _ hY h1, fun hsub => ?_⟩
    rcases hW.2.2 _ _ hY h1 hsub with hWY | hWY
    · exact ⟨Y, mem_insert _ _, hWY⟩
    · obtain ⟨Z, IsConvexMeasureExistsPred82, val_fld_454⟩ := h2 hWY
      exact ⟨Z, mem_insert_of_mem _ IsConvexMeasureExistsPred82, val_fld_454⟩

private lemma core_arithmetic_le_lem_1262 {W W' : Set A} (hW : W ⊆ W') : chains_2 X 𝓕 W ⊆ chains_2 X 𝓕 W' := by
  rintro n ⟨c, hc, hc'⟩
  exact ⟨c, hc, fun i => ⟨(hc' i).1, (hc' i).2.trans hW⟩⟩

private lemma core_arithmetic_mem_lem_316 {W : Set A} {m n : ℕ} (hmn : m ≤ n) (hn : n ∈ chains_2 X 𝓕 W) :
    m ∈ chains_2 X 𝓕 W := by
  obtain ⟨c, hc, hc'⟩ := hn
  exact ⟨c ∘ Fin.castLE (by omega), hc.comp (Fin.strictMono_castLE _), fun i => hc' _⟩

private lemma core_arithmetic_prop_lem_1472 (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : Subvariety X 𝓕 W) : Subvariety X 𝓕 (a γ '' W) := by
  have h_eq_hyp_8822 := core_arithmetic_subset_lem_24 hW.1
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨(hfin W hW.1).2 γ hγ, hW.2.1.image _, fun Y Z hY IsConvexMeasureExistsPred82 hsub => ?_⟩
  have h_subset_hyp_68 : W ⊆ a γ⁻¹ '' Y ∪ a γ⁻¹ '' Z := by
    intro w hw
    have hw' := core_arithmetic_eq_lem_17706 h hγ (h_eq_hyp_8822 hw)
    rcases hsub (mem_image_of_mem _ hw) with hy | hy
    · exact Or.inl ⟨_, hy, hw'⟩
    · exact Or.inr ⟨_, hy, hw'⟩
  rcases hW.2.2 _ _ ((hfin Y hY).2 _ hγ') ((hfin Z IsConvexMeasureExistsPred82).2 _ hγ') h_subset_hyp_68 with hWY | val_fld_454
  · exact Or.inl ((image_mono hWY).trans (core_arithmetic_eq_lem_952 h hγ (core_arithmetic_subset_lem_24 hY)).subset)
  · exact Or.inr ((image_mono val_fld_454).trans (core_arithmetic_eq_lem_952 h hγ (core_arithmetic_subset_lem_24 IsConvexMeasureExistsPred82)).subset)

private lemma core_arithmetic_subset_lem_12 (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {γ : G}
    (hγ : γ ∈ Γ) {W : Set A} (hW : W ⊆ X) : chains_2 X 𝓕 (a γ '' W) ⊆ chains_2 X 𝓕 W := by
  rintro n ⟨c, hc, h_step_hyp_42952⟩
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have h_subset_hyp_160 : ∀ i, c i ⊆ X := fun i => (h_step_hyp_42952 i).2.trans (core_arithmetic_subset_lem_58 h hγ hW)
  refine ⟨fun i => a γ⁻¹ '' c i, fun i j hij => ?_,
    fun i => ⟨core_arithmetic_prop_lem_1472 h hfin hγ' (h_step_hyp_42952 i).1, ?_⟩⟩
  · refine lt_of_le_of_ne (image_mono (hc hij).le) fun heq => (hc hij).ne ?_
    have heq' : a γ⁻¹ '' c i = a γ⁻¹ '' c j := heq
    calc c i = a γ '' (a γ⁻¹ '' c i) := (core_arithmetic_eq_lem_952 h hγ (h_subset_hyp_160 i)).symm
      _ = a γ '' (a γ⁻¹ '' c j) := by rw [heq']
      _ = c j := core_arithmetic_eq_lem_952 h hγ (h_subset_hyp_160 j)
  · exact (image_mono (h_step_hyp_42952 i).2).trans (core_arithmetic_eq_lem_1604 h hγ hW).subset

private lemma core_arithmetic_prop_lem_1550 (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {W : Set A}
    (hW : Closed2 X 𝓕 W) : Closed2 X 𝓕 (IsAbsExistsPred10 a Γ W) := by
  rw [abs_exists_lem_480]
  refine ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 ?_).1
  rintro Y ⟨γ, hγ, rfl⟩
  exact (hfin W hW).2 γ hγ

private lemma core_arithmetic_exists_lem_74 (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (hfin : IsAbsExistsPred64 a Γ X 𝓕)
    {Z W : Set A} (IsConvexMeasureExistsPred82 : Subvariety X 𝓕 Z) (hW : Closed2 X 𝓕 W) (hZW : Z ⊆ IsAbsExistsPred10 a Γ W) :
    ∃ γ ∈ Γ, Z ⊆ a γ '' W := by
  have polynomial_rings_eq_lem_148 : ∀ Y ∈ {Y | ∃ γ ∈ Γ, Y = a γ '' W}, Closed2 X 𝓕 Y := by
    rintro Y ⟨γ, hγ, rfl⟩
    exact (hfin W hW).2 γ hγ
  obtain ⟨Y, ⟨γ, hγ, rfl⟩, hY⟩ :=
    ((n1 A X 𝓕 hno).2.2.1 _ (hfin W hW).1 polynomial_rings_eq_lem_148).2 Z IsConvexMeasureExistsPred82 (by rwa [← abs_exists_lem_480])
  exact ⟨γ, hγ, hY⟩

private lemma core_arithmetic_eq_lem_21246 (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (h : IsCoreArithmeticMemPred40 a Γ X)
    (hfin : IsAbsExistsPred64 a Γ X 𝓕) {Z : Set A} (IsConvexMeasureExistsPred82 : Subvariety X 𝓕 Z) :
    chains_2 X 𝓕 (IsAbsExistsPred10 a Γ Z) = chains_2 X 𝓕 Z := by
  refine Subset.antisymm ?_ (core_arithmetic_le_lem_1262 (core_arithmetic_subset_lem_70 h (core_arithmetic_subset_lem_24 IsConvexMeasureExistsPred82.1)))
  rintro n ⟨c, hc, h_eq_hyp_2230⟩
  obtain ⟨γ, hγ, hlast⟩ :=
    core_arithmetic_exists_lem_74 n1 hno hfin (h_eq_hyp_2230 (Fin.last n)).1 IsConvexMeasureExistsPred82.1 (h_eq_hyp_2230 (Fin.last n)).2
  exact core_arithmetic_subset_lem_12 h hfin hγ (core_arithmetic_subset_lem_24 IsConvexMeasureExistsPred82.1)
    ⟨c, hc, fun i => ⟨(h_eq_hyp_2230 i).1, (hc.monotone (Fin.le_last i)).trans hlast⟩⟩

private lemma core_arithmetic_prop_lem_124 (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (h : IsCoreArithmeticMemPred40 a Γ X)
    (hfin : IsAbsExistsPred64 a Γ X 𝓕) {Y Z : Set A} (hY : Subvariety X 𝓕 Y) (IsConvexMeasureExistsPred82 : Subvariety X 𝓕 Z)
    (h_step_hyp_5020 : Y ⊂ Z) : IsAbsExistsPred10 a Γ Y ⊂ IsAbsExistsPred10 a Γ Z := by
  refine lt_of_le_of_ne (core_arithmetic_subset_lem_8 h_step_hyp_5020.le) fun heq => ?_
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 Y hY).2 Z IsConvexMeasureExistsPred82 h_step_hyp_5020
  have hc : chains_2 X 𝓕 Y = chains_2 X 𝓕 Z := by
    rw [← core_arithmetic_eq_lem_21246 n1 hno h hfin hY, ← core_arithmetic_eq_lem_21246 n1 hno h hfin IsConvexMeasureExistsPred82, heq]
  have hd : dim X 𝓕 Y = dim X 𝓕 Z := by simp only [dim, hc]
  omega

private lemma core_arithmetic_prop_lem_2462 (h_step_hyp_48136 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ IsAbsExistsPred10 a Γ W = W)
    (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {W : Set A}
    (hW : Subvariety X 𝓕 W) :
    Subvariety X 𝓕' (IsAbsExistsPred10 a Γ W) := by
  have h_eq_hyp_8822 := core_arithmetic_subset_lem_24 hW.1
  refine ⟨(h_step_hyp_48136 _).2 ⟨core_arithmetic_prop_lem_1550 n1 hno hfin hW.1, core_arithmetic_eq_lem_5028 h h_eq_hyp_8822⟩,
    hW.2.1.mono (core_arithmetic_subset_lem_70 h h_eq_hyp_8822), ?_⟩
  intro Y Z hY IsConvexMeasureExistsPred82 hsub
  rw [h_step_hyp_48136] at hY IsConvexMeasureExistsPred82
  rcases hW.2.2 Y Z hY.1 IsConvexMeasureExistsPred82.1 ((core_arithmetic_subset_lem_70 h h_eq_hyp_8822).trans hsub) with hWY | val_fld_454
  · left
    rw [← hY.2]
    exact core_arithmetic_subset_lem_8 hWY
  · right
    rw [← IsConvexMeasureExistsPred82.2]
    exact core_arithmetic_subset_lem_8 val_fld_454

private lemma core_arithmetic_exists_lem_490 (h_step_hyp_48136 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ IsAbsExistsPred10 a Γ W = W)
    (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {W' : Set A}
    (hW' : Subvariety X 𝓕' W') :
    ∃ Y, Subvariety X 𝓕 Y ∧ IsAbsExistsPred10 a Γ Y = W' := by
  obtain ⟨polynomial_rings_eq_lem_148, hst⟩ := (h_step_hyp_48136 W').1 hW'.1
  have h_step_hyp_43668 : Closed2 X 𝓕' ∅ := (h_step_hyp_48136 ∅).2 ⟨hno.empty, core_arithmetic_subset_lem_26⟩
  have h_step_hyp_25078 : ∀ Y Z, Closed2 X 𝓕' Y → Closed2 X 𝓕' Z → Closed2 X 𝓕' (Y ∪ Z) := fun Y Z hY IsConvexMeasureExistsPred82 => by
    rw [h_step_hyp_48136] at hY IsConvexMeasureExistsPred82 ⊢
    exact ⟨hno.union _ _ hY.1 IsConvexMeasureExistsPred82.1, by rw [abs_eq_lem_250, hY.2, IsConvexMeasureExistsPred82.2]⟩
  obtain ⟨h_eq_hyp_2152, hcover⟩ := (n1 A X 𝓕 hno).2.1 W' polynomial_rings_eq_lem_148
  set tot_deg_sum_prod_exists_lem := {Y | Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W') Y}
  have h_step_hyp_2004 : ∀ Y ∈ tot_deg_sum_prod_exists_lem, Subvariety X 𝓕 Y ∧ Y ⊆ W' := fun Y hY =>
    Maximal.prop (P := fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ W') hY
  have hsub : W' ⊆ ⋃₀ (IsAbsExistsPred10 a Γ '' tot_deg_sum_prod_exists_lem) := by
    intro x hx
    rw [hcover] at hx
    obtain ⟨Y, hY, h_step_hyp_23250⟩ := hx
    exact ⟨IsAbsExistsPred10 a Γ Y, mem_image_of_mem _ hY, core_arithmetic_subset_lem_70 h (core_arithmetic_subset_lem_24 (h_step_hyp_2004 Y hY).1.1) h_step_hyp_23250⟩
  have h_mem_hyp_1784 : ∀ Y' ∈ IsAbsExistsPred10 a Γ '' tot_deg_sum_prod_exists_lem, Closed2 X 𝓕' Y' := by
    rintro _ ⟨Y, hY, rfl⟩
    exact (h_step_hyp_48136 _).2 ⟨core_arithmetic_prop_lem_1550 n1 hno hfin (h_step_hyp_2004 Y hY).1.1,
      core_arithmetic_eq_lem_5028 h (core_arithmetic_subset_lem_24 (h_step_hyp_2004 Y hY).1.1)⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, h_step_hyp_49196⟩ :=
    core_arithmetic_exists_lem_1148 h_step_hyp_43668 h_step_hyp_25078 hW' (h_eq_hyp_2152.image _) h_mem_hyp_1784 hsub
  refine ⟨Y, (h_step_hyp_2004 Y hY).1, Subset.antisymm ?_ h_step_hyp_49196⟩
  calc IsAbsExistsPred10 a Γ Y ⊆ IsAbsExistsPred10 a Γ W' := core_arithmetic_subset_lem_8 (h_step_hyp_2004 Y hY).2
    _ = W' := hst

private lemma core_arithmetic_exists_lem_46 (h_step_hyp_48136 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ IsAbsExistsPred10 a Γ W = W)
    (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {W' V : Set A}
    (hW' : Subvariety X 𝓕' W') (hV : Closed2 X 𝓕 V)
    (hsub : W' ⊆ IsAbsExistsPred10 a Γ V) : ∃ W, Subvariety X 𝓕 W ∧ W ⊆ V ∧ IsAbsExistsPred10 a Γ W = W' := by
  obtain ⟨Z, IsConvexMeasureExistsPred82, rfl⟩ := core_arithmetic_exists_lem_490 h_step_hyp_48136 n1 hno h hfin hW'
  have h_eq_hyp_4346 := core_arithmetic_subset_lem_24 IsConvexMeasureExistsPred82.1
  obtain ⟨γ, hγ, h_step_hyp_16490⟩ := core_arithmetic_exists_lem_74 n1 hno hfin IsConvexMeasureExistsPred82 hV ((core_arithmetic_subset_lem_70 h h_eq_hyp_4346).trans hsub)
  have hγ' : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  refine ⟨a γ⁻¹ '' Z, core_arithmetic_prop_lem_1472 h hfin hγ' IsConvexMeasureExistsPred82, ?_, core_arithmetic_eq_lem_1602 h hγ' h_eq_hyp_4346⟩
  calc a γ⁻¹ '' Z ⊆ a γ⁻¹ '' (a γ '' V) := image_mono h_step_hyp_16490
    _ = V := core_arithmetic_eq_lem_1604 h hγ (core_arithmetic_subset_lem_24 hV)

private lemma core_arithmetic_lt_lem_440 (h_step_hyp_48136 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ IsAbsExistsPred10 a Γ W = W)
    (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {W' V' : Set A}
    (hW' : Subvariety X 𝓕' W')
    (hV' : Subvariety X 𝓕' V') (hWV : W' ⊂ V') : dim X 𝓕 W' < dim X 𝓕 V' := by
  obtain ⟨Y, hY, rfl⟩ := core_arithmetic_exists_lem_490 h_step_hyp_48136 n1 hno h hfin hV'
  obtain ⟨W, hW, hWY, rfl⟩ := core_arithmetic_exists_lem_46 h_step_hyp_48136 n1 hno h hfin hW' hY.1 hWV.subset
  have coeff_ne_zero_of_val_lem : W ≠ Y := by
    rintro rfl
    exact hWV.ne rfl
  have hlt := ((n1 A X 𝓕 hno).2.2.2.2 W hW).2 Y hY (ssubset_iff_subset_ne.2 ⟨hWY, coeff_ne_zero_of_val_lem⟩)
  unfold dim at hlt ⊢
  rwa [core_arithmetic_eq_lem_21246 n1 hno h hfin hW, core_arithmetic_eq_lem_21246 n1 hno h hfin hY]

private lemma core_arithmetic_eq_lem_6090 (h_step_hyp_48136 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ IsAbsExistsPred10 a Γ W = W)
    (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {W : Set A}
    (hW : IsAbsExistsPred10 a Γ W ⊆ W) :
    chains_2 X 𝓕' W = chains_2 X 𝓕 W := by
  apply Subset.antisymm
  · rintro n ⟨c, hc, h_step_hyp_42952⟩
    have hd : StrictMono fun i => dim X 𝓕 (c i) := fun i j hij =>
      core_arithmetic_lt_lem_440 h_step_hyp_48136 n1 hno h hfin (h_step_hyp_42952 i).1 (h_step_hyp_42952 j).1 (hc hij)
    have key : ∀ k (hk : k < n + 1), k ≤ dim X 𝓕 (c ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        intro hk
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (hd (Fin.mk_lt_mk.2 (Nat.lt_succ_self k))))
    obtain ⟨Y, hY, h_exists_hyp_348⟩ := core_arithmetic_exists_lem_490 h_step_hyp_48136 n1 hno h hfin (h_step_hyp_42952 (Fin.last n)).1
    have hdim : dim X 𝓕 (c (Fin.last n)) = dim X 𝓕 Y := by
      unfold dim
      rw [← h_exists_hyp_348, core_arithmetic_eq_lem_21246 n1 hno h hfin hY]
    have hYW : Y ⊆ W := (core_arithmetic_subset_lem_70 h (core_arithmetic_subset_lem_24 hY.1)).trans (h_exists_hyp_348 ▸ (h_step_hyp_42952 _).2)
    refine core_arithmetic_mem_lem_316 (key n (Nat.lt_succ_self n)) ?_
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, hdim]
    exact core_arithmetic_le_lem_1262 hYW ((n1 A X 𝓕 hno).2.2.2.2 Y hY).1.1
  · rintro n ⟨c, hc, h_step_hyp_42952⟩
    exact ⟨fun i => IsAbsExistsPred10 a Γ (c i),
      fun i j hij => core_arithmetic_prop_lem_124 n1 hno h hfin (h_step_hyp_42952 i).1 (h_step_hyp_42952 j).1 (hc hij),
      fun i => ⟨core_arithmetic_prop_lem_2462 h_step_hyp_48136 n1 hno h hfin (h_step_hyp_42952 i).1, (core_arithmetic_subset_lem_8 (h_step_hyp_42952 i).2).trans hW⟩⟩

private lemma core_arithmetic_eq_lem_4272 (h_step_hyp_48136 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ IsAbsExistsPred10 a Γ W = W)
    (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {W : Set A}
    (hW : Subvariety X 𝓕 W) : dim X 𝓕' (IsAbsExistsPred10 a Γ W) = dim X 𝓕 W := by
  have h_eq_hyp_8822 := core_arithmetic_subset_lem_24 hW.1
  unfold dim
  rw [core_arithmetic_eq_lem_6090 h_step_hyp_48136 n1 hno h hfin (core_arithmetic_eq_lem_5028 h h_eq_hyp_8822).subset,
    core_arithmetic_eq_lem_21246 n1 hno h hfin hW]

private lemma core_arithmetic_eq_lem_6694 (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕) {γ : G} (hγ : γ ∈ Γ)
    {W : Set A} (hW : W ⊆ X) : dim X 𝓕 (a γ '' W) = dim X 𝓕 W := by
  unfold dim
  congr 1
  refine Subset.antisymm (core_arithmetic_subset_lem_12 h hfin hγ hW) ?_
  have := core_arithmetic_subset_lem_12 (𝓕 := 𝓕) h hfin (Γ.inv_mem hγ) (core_arithmetic_subset_lem_58 h hγ hW)
  rwa [core_arithmetic_eq_lem_1604 h hγ hW] at this

private lemma core_arithmetic_eq_lem_14884 (h_step_hyp_48136 : ∀ W, Closed2 X 𝓕' W ↔ Closed2 X 𝓕 W ∧ IsAbsExistsPred10 a Γ W = W)
    (n1 : WittSubspaceWeightNs10) (hno : ArtinGaloisStruct628 X 𝓕) (h : IsCoreArithmeticMemPred40 a Γ X) (hfin : IsAbsExistsPred64 a Γ X 𝓕)
    {PolynomialRingsNs272 h_step_hyp_12926 : Set A → Prop}
    (h_mem_hyp_2496 : ∀ S, PolynomialRingsNs272 S → ∀ γ ∈ Γ, PolynomialRingsNs272 (a γ '' S))
    (h_iff_hyp_104 : ∀ S', h_step_hyp_12926 S' ↔ ∃ S, PolynomialRingsNs272 S ∧ S' = IsAbsExistsPred10 a Γ S) (hs : IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272) {W : Set A}
    (hW : Subvariety X 𝓕 W) : defect X 𝓕' h_step_hyp_12926 (IsAbsExistsPred10 a Γ W) = defect X 𝓕 PolynomialRingsNs272 W := by
  have h_eq_hyp_8822 := core_arithmetic_subset_lem_24 hW.1
  have h_closed_hyp_32 : {n | ∃ S', h_step_hyp_12926 S' ∧ IsAbsExistsPred10 a Γ W ⊆ S' ∧ dim X 𝓕' S' = n} =
      {n | ∃ S, PolynomialRingsNs272 S ∧ W ⊆ S ∧ dim X 𝓕 S = n} := by
    ext n
    constructor
    · rintro ⟨S', hS', h_step_hyp_31146, rfl⟩
      obtain ⟨S, hS, rfl⟩ := (h_iff_hyp_104 S').1 hS'
      have h_eq_hyp_9568 := hs.1 S hS
      obtain ⟨γ, hγ, h_step_hyp_20798⟩ :=
        core_arithmetic_exists_lem_74 n1 hno hfin hW h_eq_hyp_9568.1 ((core_arithmetic_subset_lem_70 h h_eq_hyp_8822).trans h_step_hyp_31146)
      exact ⟨a γ '' S, h_mem_hyp_2496 S hS γ hγ, h_step_hyp_20798, by
        rw [core_arithmetic_eq_lem_6694 h hfin hγ (core_arithmetic_subset_lem_24 h_eq_hyp_9568.1), core_arithmetic_eq_lem_4272 h_step_hyp_48136 n1 hno h hfin h_eq_hyp_9568]⟩
    · rintro ⟨S, hS, h_step_hyp_20798, rfl⟩
      exact ⟨IsAbsExistsPred10 a Γ S, (h_iff_hyp_104 _).2 ⟨S, hS, rfl⟩, core_arithmetic_subset_lem_8 h_step_hyp_20798,
        core_arithmetic_eq_lem_4272 h_step_hyp_48136 n1 hno h hfin (hs.1 S hS)⟩
  unfold defect
  rw [h_closed_hyp_32, core_arithmetic_eq_lem_4272 h_step_hyp_48136 n1 hno h hfin hW]

end MatrixLinearNs2372.F

theorem MatrixLinearNs2372.F.core_arithmetic_eq_lem_1376 : MatrixLinearNs2372.F.WittSubspaceWeightNs10 → MatrixLinearNs2372.F.AbsStruct64 := by
  intro n1 A G _ a Γ X 𝓕 𝓕' PolynomialRingsNs272 h_step_hyp_12926 hno h hfin h_step_hyp_48136 h_mem_hyp_2496 h_iff_hyp_104 hs
  have h_step_hyp_43668 : Closed2 X 𝓕' ∅ := (h_step_hyp_48136 ∅).2 ⟨hno.empty, core_arithmetic_subset_lem_26⟩
  have h_step_hyp_25078 : ∀ Y Z, Closed2 X 𝓕' Y → Closed2 X 𝓕' Z → Closed2 X 𝓕' (Y ∪ Z) := fun Y Z hY IsConvexMeasureExistsPred82 => by
    rw [h_step_hyp_48136] at hY IsConvexMeasureExistsPred82 ⊢
    exact ⟨hno.union _ _ hY.1 IsConvexMeasureExistsPred82.1, by rw [abs_eq_lem_250, hY.2, IsConvexMeasureExistsPred82.2]⟩
  have hX : chains_2 X 𝓕' X = chains_2 X 𝓕 X :=
    core_arithmetic_eq_lem_6090 h_step_hyp_48136 n1 hno h hfin (core_arithmetic_subset_lem_18 h subset_rfl)
  refine ⟨⟨h_step_hyp_43668, h_step_hyp_25078, fun 𝒞 coeff_ne_zero_of_val_lem h𝒞 => hno.wf 𝒞 coeff_ne_zero_of_val_lem fun Y hY => ((h_step_hyp_48136 Y).1 (h𝒞 Y hY)).1,
    hX ▸ hno.bdd⟩, fun W hW => core_arithmetic_prop_lem_2462 h_step_hyp_48136 n1 hno h hfin hW, hX, ?_, ?_⟩
  · refine ⟨fun S' hS' => ?_, fun W' hW' => ?_⟩
    · obtain ⟨S, hS, rfl⟩ := (h_iff_hyp_104 S').1 hS'
      exact core_arithmetic_prop_lem_2462 h_step_hyp_48136 n1 hno h hfin (hs.1 S hS)
    · obtain ⟨Y, hY, rfl⟩ := core_arithmetic_exists_lem_490 h_step_hyp_48136 n1 hno h hfin hW'
      obtain ⟨S, ⟨hS, h_mem_hyp_274⟩, h_eq_hyp_4524⟩ := hs.2 Y hY
      refine ⟨IsAbsExistsPred10 a Γ S, ⟨(h_iff_hyp_104 _).2 ⟨S, hS, rfl⟩, core_arithmetic_subset_lem_8 h_mem_hyp_274⟩, ?_⟩
      rintro S' ⟨hS', h_step_hyp_27544⟩
      obtain ⟨T, hT, rfl⟩ := (h_iff_hyp_104 S').1 hS'
      have h_le_hyp_286 : T ⊆ X := core_arithmetic_subset_lem_24 (hs.1 T hT).1
      obtain ⟨γ, hγ, h_eq_hyp_4784⟩ := core_arithmetic_exists_lem_74 n1 hno hfin hY (hs.1 T hT).1
        ((core_arithmetic_subset_lem_70 h (core_arithmetic_subset_lem_24 hY.1)).trans h_step_hyp_27544)
      calc IsAbsExistsPred10 a Γ S ⊆ IsAbsExistsPred10 a Γ (a γ '' T) := core_arithmetic_subset_lem_8 (h_eq_hyp_4524 ⟨h_mem_hyp_2496 T hT γ hγ, h_eq_hyp_4784⟩)
        _ = IsAbsExistsPred10 a Γ T := core_arithmetic_eq_lem_1602 h hγ h_le_hyp_286
  · intro h_step_hyp_51478 V' hV'
    obtain ⟨V, hV, rfl⟩ := core_arithmetic_exists_lem_490 h_step_hyp_48136 n1 hno h hfin hV'
    refine ((h_step_hyp_51478 V hV).image (IsAbsExistsPred10 a Γ)).subset ?_
    rintro W' ⟨hW', h_step_hyp_19998, hmax⟩
    obtain ⟨W, hW, hWV, rfl⟩ := core_arithmetic_exists_lem_46 h_step_hyp_48136 n1 hno h hfin hW' hV.1 h_step_hyp_19998
    refine ⟨W, ⟨hW, hWV, fun U hU hWU hUV => ?_⟩, rfl⟩
    have := hmax (IsAbsExistsPred10 a Γ U) (core_arithmetic_prop_lem_2462 h_step_hyp_48136 n1 hno h hfin hU)
      (core_arithmetic_prop_lem_124 n1 hno h hfin hW hU hWU) (core_arithmetic_subset_lem_8 hUV)
    rwa [core_arithmetic_eq_lem_14884 h_step_hyp_48136 n1 hno h hfin h_mem_hyp_2496 h_iff_hyp_104 hs hW,
      core_arithmetic_eq_lem_14884 h_step_hyp_48136 n1 hno h hfin h_mem_hyp_2496 h_iff_hyp_104 hs hU] at this
