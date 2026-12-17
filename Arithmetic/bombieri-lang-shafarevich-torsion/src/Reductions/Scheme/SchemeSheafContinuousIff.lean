import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafComapEq4
import Reductions.Scheme.SchemeSheafComapEq19
import Reductions.Scheme.SchemeSheaf3
import Reductions.Scheme.SchemeSheafIdealEq8
import Reductions.Scheme.SchemeSheafComapEq15
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafComapEq17
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

namespace AuxNs3126

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  {S S' : AuxNs3914 k Y aux_sym_9633}

private theorem iff_of_continuous_lem {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (C : Set α) :
    C ∈ irreducibleComponents α ↔ f '' C ∈ irreducibleComponents β := by
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg g hab
    rwa [hgf, hgf] at h
  have h_step_5075 : ∀ s : Set α, IsIrreducible s → IsIrreducible (f '' s) := fun s hs =>
    hs.image f hf.continuousOn
  have h_step_7860 : ∀ t : Set β, IsIrreducible t → IsIrreducible (g '' t) := fun t ht =>
    ht.image g hg.continuousOn
  have h_step_5657 : g '' (f '' C) = C := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro x hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hgf x⟩
  constructor
  · intro aux_sym_9176
    have hC : IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C := aux_sym_9176
    show IsIrreducible (f '' C) ∧ ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C
    refine ⟨h_step_5075 C hC.1, ?_⟩
    intro t ht hsub
    have h_step_6494 : f '' C ⊆ t := hsub
    have h_step_2179 : C ⊆ g '' t := fun x hx => ⟨f x, h_step_6494 ⟨x, hx, rfl⟩, hgf x⟩
    have hle : g '' t ⊆ C := hC.2 (h_step_7860 t ht) h_step_2179
    intro y hy
    exact ⟨g y, hle ⟨y, hy, rfl⟩, hfg y⟩
  · intro aux_sym_9176
    have hC : IsIrreducible (f '' C) ∧
        ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C := aux_sym_9176
    show IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C
    refine ⟨?_, ?_⟩
    · have h1 := h_step_7860 _ hC.1
      rwa [h_step_5657] at h1
    · intro t ht hsub
      have h_step_6494 : C ⊆ t := hsub
      have h_step_54142 : f '' C ⊆ f '' t := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, h_step_6494 hx, rfl⟩
      have hle : f '' t ⊆ f '' C := hC.2 (h_step_5075 t ht) h_step_54142
      intro x hx
      obtain ⟨x', hx', hxx⟩ := hle ⟨x, hx, rfl⟩
      have h_step_41425 : x' = x := hinj hxx
      rwa [← h_step_41425]

theorem aux_iff_lem_1854 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272)
    (C : Set ↥(S.schemeDef_270 i)) :
    C ∈ S.auxDef_7070 i ↔
      ⇑((P.auxDef_11731 i hi.le).hom) '' C ∈ S'.auxDef_7070 i := by
  have hgf : ∀ x : ↥(S.schemeDef_270 i),
      ((P.auxDef_11731 i hi.le).inv).base (((P.auxDef_11731 i hi.le).hom).base x) = x := fun x =>
    Scheme.hom_inv_apply (P.auxDef_11731 i hi.le) x
  have hfg : ∀ y : ↥(S'.schemeDef_270 i),
      ((P.auxDef_11731 i hi.le).hom).base (((P.auxDef_11731 i hi.le).inv).base y) = y := fun y =>
    Scheme.inv_hom_apply (P.auxDef_11731 i hi.le) y
  have hcomm : ∀ x : ↥(S.schemeDef_270 i),
      (S'.auxDef_6486 i).base (((P.auxDef_11731 i hi.le).hom).base x)
        = (P.aux_sym_7692 i hi.le).base ((S.auxDef_6486 i).base x) := fun x =>
    congrArg (fun g : S.schemeDef_270 i ⟶ S'.aux_sym_217 i => g.base x)
      (P.aux_eq_lem_9368 i hi.le)
  have hinj :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (P.aux_sym_7692 i hi.le)).injective
  have hsupp := P.aux_lem_30555 i hi
  simp only [AuxNs3914.aux_iff_lem_1941]
  refine and_congr (iff_of_continuous_lem (⇑((P.auxDef_11731 i hi.le).hom))
    (⇑((P.auxDef_11731 i hi.le).inv)) (P.auxDef_11731 i hi.le).hom.base.hom.continuous
    (P.auxDef_11731 i hi.le).inv.base.hom.continuous hgf hfg C) ?_
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨x, hxC, rfl⟩ := hy
    rw [hsupp]
    exact ⟨(S.auxDef_6486 i).base x, h ⟨x, hxC, rfl⟩, (hcomm x).symm⟩
  · intro h z hz
    obtain ⟨x, hxC, rfl⟩ := hz
    have hmem : (S'.auxDef_6486 i).base (((P.auxDef_11731 i hi.le).hom).base x)
        ∈ ((S'.sheafDef_18 i).support : Set ↥(S'.aux_sym_217 i)) :=
      h ⟨((P.auxDef_11731 i hi.le).hom).base x, ⟨x, hxC, rfl⟩, rfl⟩
    rw [hsupp] at hmem
    obtain ⟨w, hw, h_step_52580⟩ := hmem
    have h_step_8694 : (P.aux_sym_7692 i hi.le).base w
        = (P.aux_sym_7692 i hi.le).base ((S.auxDef_6486 i).base x) := h_step_52580.trans (hcomm x)
    have hwx : w = (S.auxDef_6486 i).base x := hinj h_step_8694
    rwa [hwx] at hw

private theorem i_union_eq_lem_7 {α β : Type u} (f : α → β)
    (hf : Function.Surjective f) (A : Set (Set α)) (B : Set (Set β))
    (h : ∀ C : Set α, C ∈ A ↔ f '' C ∈ B) :
    ⋃₀ B = f '' (⋃₀ A) := by
  apply Set.Subset.antisymm
  · rintro x ⟨D, hD, hxD⟩
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨y, ⟨f ⁻¹' D, ?_, hxD⟩, rfl⟩
    refine (h (f ⁻¹' D)).mpr ?_
    rw [Set.image_preimage_eq D hf]
    exact hD
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨C, hC, h_step_32025⟩ := hy
    exact ⟨f '' C, (h C).mp hC, ⟨y, h_step_32025, rfl⟩⟩

theorem aux_eq_lem_11558 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    S'.iUnionDef_7 i = ⇑((P.auxDef_11731 i hi.le).hom) '' S.iUnionDef_7 i := by
  have hsurj : Function.Surjective ⇑((P.auxDef_11731 i hi.le).hom) :=
    (Scheme.homeoOfIso (P.auxDef_11731 i hi.le)).surjective
  rw [S'.i_union_eq_lem_14 i, S.i_union_eq_lem_14 i]
  exact i_union_eq_lem_7 _ hsurj _ _
    (fun C => P.aux_iff_lem_1854 i hi C)

private theorem eq_of_scheme_lem_96 {X Z : Scheme.{u}} (e : X ≅ Z) (A : Set ↥X) :
    ⇑(e.hom) '' A = ⇑(e.inv) ⁻¹' A := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    have h : ⇑(e.inv) (⇑(e.hom) x) = x := Scheme.hom_inv_apply e x
    simpa only [Set.mem_preimage, h] using hx
  · intro z hz
    exact ⟨⇑(e.inv) z, hz, Scheme.inv_hom_apply e z⟩

theorem aux_eq_lem_11474 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    S'.iUnionDef_7 i = ⇑((P.auxDef_11731 i hi.le).inv) ⁻¹' S.iUnionDef_7 i :=
  (P.aux_eq_lem_11558 i hi).trans
    (eq_of_scheme_lem_96 (P.auxDef_11731 i hi.le) (S.iUnionDef_7 i))

theorem aux_eq_lem_10086 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    ⇑((P.auxDef_11731 i hi.le).hom) ⁻¹' S'.iUnionDef_7 i = S.iUnionDef_7 i := by
  rw [P.aux_eq_lem_11558 i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.auxDef_11731 i hi.le)).injective

theorem aux_lem_15450 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    (↑(S'.auxDef_5344 i) : Set ↥(S'.schemeDef_270 i)) =
      ⇑((P.auxDef_11731 i hi.le).hom) '' (↑(S.auxDef_5344 i) : Set ↥(S.schemeDef_270 i)) := by
  have h1 : (↑(S'.auxDef_5344 i) : Set ↥(S'.schemeDef_270 i)) = closure (S'.iUnionDef_7 i) := rfl
  have h2 : (↑(S.auxDef_5344 i) : Set ↥(S.schemeDef_270 i)) = closure (S.iUnionDef_7 i) := rfl
  rw [h1, h2, P.aux_eq_lem_11558 i hi]
  exact ((Scheme.homeoOfIso (P.auxDef_11731 i hi.le)).image_closure (S.iUnionDef_7 i)).symm

theorem aux_lem_19500 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    ⇑((P.auxDef_11731 i hi.le).hom) ⁻¹' (↑(S'.auxDef_5344 i) : Set ↥(S'.schemeDef_270 i)) =
      (↑(S.auxDef_5344 i) : Set ↥(S.schemeDef_270 i)) := by
  rw [P.aux_lem_15450 i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.auxDef_11731 i hi.le)).injective

theorem comap_eq_lem_7 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.aux_sym_272) :
    (S'.schemeSheafDef_60 i).comap (P.auxDef_11731 i hi.le).hom = S.schemeSheafDef_60 i := by
  have hn' : TopologicalSpace.NoetherianSpace ↥(S'.schemeDef_270 i) :=
    S'.aux_lem_28382 i hi.le
  have hn : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i) :=
    S.aux_lem_28382 i (P.aux_le_lem_1221 hi.le)
  have hr' : AlgebraicGeometry.IsReduced (S'.schemeDef_270 i) :=
    S'.aux_lem_10184 i hi.le
  have hr : AlgebraicGeometry.IsReduced (S.schemeDef_270 i) :=
    S.aux_lem_10184 i (P.aux_le_lem_1221 hi.le)
  have hfl : AlgebraicGeometry.Flat (P.auxDef_11731 i hi.le).hom := inferInstance
  have hS : S'.auxDef_7070 i ⊆ irreducibleComponents ↥(S'.schemeDef_270 i) :=
    fun C hC => ((S'.aux_iff_lem_1941 i C).mp hC).1
  have aux_sym_5944 : (↑(S'.auxDef_5344 i) : Set ↥(S'.schemeDef_270 i)) = ⋃₀ (S'.auxDef_7070 i) :=
    (S'.aux_eq_lem_3259 i).trans (S'.i_union_eq_lem_14 i)
  have hZ' : (↑(S.auxDef_5344 i) : Set ↥(S.schemeDef_270 i)) =
      ⇑((P.auxDef_11731 i hi.le).hom).base ⁻¹' (⋃₀ (S'.auxDef_7070 i)) := by
    rw [← aux_sym_5944]
    exact (P.aux_lem_19500 i hi).symm
  rw [S'.scheme_sheaf_eq_lem_20 i, S.scheme_sheaf_eq_lem_20 i]
  exact scheme_sheaf_of_i_union_lem (P.auxDef_11731 i hi.le).hom hS aux_sym_5944 hZ'

private theorem eq_of_scheme_sheaf_lem_105 {X Z : Scheme.{u}} (e : X ≅ Z)
    (I : X.IdealSheafData) (J : Z.IdealSheafData) (h : J.comap e.hom = I) :
    ∃ u : I.subscheme ≅ J.subscheme, u.hom ≫ J.subschemeι = I.subschemeι ≫ e.hom := by
  have h1 : J ≤ I.map e.hom :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq h)
  have hcomp : I.comap e.inv = J := by
    rw [← h, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  have h2 : I ≤ J.map e.inv :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq hcomp)
  obtain ⟨a, ha⟩ : ∃ a : I.subscheme ⟶ J.subscheme,
      a ≫ J.subschemeι = I.subschemeι ≫ e.hom :=
    ⟨I.subschemeMap J e.hom h1, Scheme.IdealSheafData.subschemeMap_subschemeι I J e.hom h1⟩
  obtain ⟨b, hb⟩ : ∃ b : J.subscheme ⟶ I.subscheme,
      b ≫ I.subschemeι = J.subschemeι ≫ e.inv :=
    ⟨J.subschemeMap I e.inv h2, Scheme.IdealSheafData.subschemeMap_subschemeι J I e.inv h2⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono I.subschemeι).mp ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · refine (cancel_mono J.subschemeι).mp ?_
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem aux_eq_lem_11950 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.aux_sym_272) :
    ∃ e : S.schemeDef_137 i ≅ S'.schemeDef_137 i,
      e.hom ≫ S'.auxDef_10336 i = S.auxDef_10336 i ≫ (P.auxDef_11731 i hi.le).hom := by
  exact eq_of_scheme_sheaf_lem_105 (P.auxDef_11731 i hi.le) (S.schemeSheafDef_60 i)
    (S'.schemeSheafDef_60 i) (P.comap_eq_lem_7 i hi)

def auxDef_9679 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.aux_sym_272) : S.schemeDef_137 i ≅ S'.schemeDef_137 i :=
  (P.aux_eq_lem_11950 i hi).choose

@[reassoc]
theorem aux_eq_lem_14756 (P : AuxNs3126 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.aux_sym_272) :
    (P.auxDef_9679 i hi).hom ≫ S'.auxDef_10336 i = S.auxDef_10336 i ≫ (P.auxDef_11731 i hi.le).hom :=
  (P.aux_eq_lem_11950 i hi).choose_spec

theorem aux_eq_lem_622 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    (P.auxDef_11731 i hi.le).hom ⁻¹ᵁ (S'.auxDef_12812 i) = S.auxDef_12812 i := by
  have h : ⇑((P.auxDef_11731 i hi.le).hom) ⁻¹' (↑(S'.auxDef_5344 i) : Set ↥(S'.schemeDef_270 i)) =
      (↑(S.auxDef_5344 i) : Set ↥(S.schemeDef_270 i)) := P.aux_lem_19500 i hi
  have h2 : ⇑((P.auxDef_11731 i hi.le).hom) ⁻¹'
      ((↑(S'.auxDef_5344 i) : Set ↥(S'.schemeDef_270 i))ᶜ) =
      ((↑(S.auxDef_5344 i) : Set ↥(S.schemeDef_270 i))ᶜ) := by
    rw [Set.preimage_compl, h]
  exact TopologicalSpace.Opens.ext h2

theorem aux_lem_7693 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    (↑(S'.auxDef_12812 i) : Set ↥(S'.schemeDef_270 i)) =
      ⇑((P.auxDef_11731 i hi.le).hom) '' (↑(S.auxDef_12812 i) : Set ↥(S.schemeDef_270 i)) := by
  have key : (↑(S'.auxDef_5344 i) : Set ↥(S'.schemeDef_270 i)) =
      ⇑((P.auxDef_11731 i hi.le).inv) ⁻¹' (↑(S.auxDef_5344 i) : Set ↥(S.schemeDef_270 i)) :=
    (P.aux_lem_15450 i hi).trans
      (eq_of_scheme_lem_96 (P.auxDef_11731 i hi.le)
        (↑(S.auxDef_5344 i) : Set ↥(S.schemeDef_270 i)))
  rw [S'.aux_lem_20183 i, S.aux_lem_20183 i, key,
    eq_of_scheme_lem_96 (P.auxDef_11731 i hi.le)
      ((↑(S.auxDef_5344 i) : Set ↥(S.schemeDef_270 i))ᶜ),
    Set.preimage_compl]

theorem comap_eq_lem_25 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    (S'.sheafComapDef_4 i).comap (P.auxDef_11731 i hi.le).hom = S.sheafComapDef_4 i := by
  have aux_sym_5060 : S'.sheafDef_18 i = (S.sheafDef_18 i).map (P.aux_sym_7692 i hi.le) := by
    rw [P.h_step_20678 i hi, eq_of_scheme_sheaf_lem_104]
  simp only [AuxNs3914.comap_eq_lem_53]
  rw [← Scheme.IdealSheafData.comap_comp, P.aux_eq_lem_9368 i hi.le,
    Scheme.IdealSheafData.comap_comp, aux_sym_5060, comap_eq_of_scheme_sheaf_lem_158]

private theorem eq_of_scheme_lem_209 {X Z : Scheme.{u}} (e : X ≅ Z) (U : X.Opens)
    (U' : Z.Opens) (hU : e.hom ⁻¹ᵁ U' = U) :
    ∃ ψ : U.toScheme ⟶ U'.toScheme, IsIso ψ ∧ ψ ≫ U'.ι = U.ι ≫ e.hom := by
  have h_step_17912 : ∀ y : ↥X, y ∈ (U : Set ↥X) → ⇑e.hom.base y ∈ (U' : Set ↥Z) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := by rw [hU]; exact hy
    exact h
  have h_step_10368 : ∀ y : ↥X, ⇑e.hom.base y ∈ (U' : Set ↥Z) → y ∈ (U : Set ↥X) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := hy
    rwa [hU] at h
  have h1 : Set.range ⇑(U.ι ≫ e.hom).base ⊆ Set.range ⇑U'.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show ⇑e.hom.base (⇑U.ι.base x) ∈ (U' : Set ↥Z)
    exact h_step_17912 _ x.2
  have h2 : Set.range ⇑(U'.ι ≫ e.inv).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show ⇑e.inv.base (⇑U'.ι.base y) ∈ (U : Set ↥X)
    refine h_step_10368 _ ?_
    have hy : ⇑e.hom.base (⇑e.inv.base (⇑U'.ι.base y)) = ⇑U'.ι.base y :=
      Scheme.inv_hom_apply e (⇑U'.ι.base y)
    rw [hy]
    exact y.2
  refine ⟨IsOpenImmersion.lift U'.ι (U.ι ≫ e.hom) h1, ?_, ?_⟩
  · refine ⟨⟨IsOpenImmersion.lift U.ι (U'.ι ≫ e.inv) h2, ?_, ?_⟩⟩
    · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono U'.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.inv_hom_id, Category.comp_id,
        Category.id_comp]
  · rw [IsOpenImmersion.lift_fac]

theorem comap_eq_lem_32 (P : AuxNs3126 S S') (i : ℕ) (hi : i < S'.aux_sym_272) :
    (S'.schemeSheafComapDef_16 i).comap (P.auxDef_11731 i hi.le).hom = S.schemeSheafComapDef_16 i := by
  have h_step_48661 : TopologicalSpace.NoetherianSpace ↥(S'.schemeDef_270 i) :=
    S'.aux_lem_28382 i hi.le
  have h_step_25206 : TopologicalSpace.NoetherianSpace ↥((S'.auxDef_12812 i).toScheme) :=
    of_scheme_lem_478 (S'.schemeDef_270 i) (S'.auxDef_12812 i)
  have hqc : AlgebraicGeometry.QuasiCompact (S'.auxDef_12812 i).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hfl : AlgebraicGeometry.Flat (P.auxDef_11731 i hi.le).hom := inferInstance
  obtain ⟨ψ, hψ, h_step_20513⟩ := eq_of_scheme_lem_209 (P.auxDef_11731 i hi.le) (S.auxDef_12812 i)
    (S'.auxDef_12812 i) (P.aux_eq_lem_622 i hi)
  have := hψ
  have H : IsPullback ψ (S.auxDef_12812 i).ι (S'.auxDef_12812 i).ι (P.auxDef_11731 i hi.le).hom :=
    IsPullback.of_horiz_isIso ⟨h_step_20513⟩
  have key := comap_eq_of_scheme_sheaf_lem_211 H
    ((S'.sheafComapDef_4 i).comap (S'.auxDef_12812 i).ι)
  have hW : ((S'.sheafComapDef_4 i).comap (S'.auxDef_12812 i).ι).comap ψ
      = (S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, h_step_20513, Scheme.IdealSheafData.comap_comp,
      P.comap_eq_lem_25 i hi]
  rw [hW] at key
  have hS' : S'.schemeSheafComapDef_16 i
      = ((S'.sheafComapDef_4 i).comap (S'.auxDef_12812 i).ι).map (S'.auxDef_12812 i).ι :=
    (S'.scheme_comap_lem i).trans (scheme_eq_of_sheaf_lem_4 _ _).symm
  have hS : S.schemeSheafComapDef_16 i
      = ((S.sheafComapDef_4 i).comap (S.auxDef_12812 i).ι).map (S.auxDef_12812 i).ι :=
    (S.scheme_comap_lem i).trans (scheme_eq_of_sheaf_lem_4 _ _).symm
  rw [hS', hS]
  exact key

end AuxNs3126

end AuxNs6572

end
