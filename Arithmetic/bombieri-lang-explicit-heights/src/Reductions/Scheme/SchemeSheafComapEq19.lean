import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComapDefs
import Reductions.Scheme.SchemeSheafIdealEq8
import Reductions.Scheme.SchemeContinuousIUnionIff
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafComap15
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

private theorem comap_eq_of_scheme_sheaf_lem_42 {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) :
    ∃ g : (I.comap f).subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = (I.comap f).subschemeι ≫ f ∧
        IsPullback g (I.comap f).subschemeι I.subschemeι f := by
  have aux_sym_5181 : Scheme.Hom.ker (I.comap f).subschemeι
      = Scheme.Hom.ker (pullback.fst f I.subschemeι) :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans rfl
  obtain ⟨u, h_step_37656⟩ : ∃ u : (I.comap f).subscheme ⟶ pullback f I.subschemeι,
      u ≫ pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
    ⟨IsClosedImmersion.lift _ _ aux_sym_5181.ge, IsClosedImmersion.lift_fac _ _ aux_sym_5181.ge⟩
  obtain ⟨v, h_step_14897⟩ : ∃ v : pullback f I.subschemeι ⟶ (I.comap f).subscheme,
      v ≫ (I.comap f).subschemeι = pullback.fst f I.subschemeι :=
    ⟨IsClosedImmersion.lift _ _ aux_sym_5181.le, IsClosedImmersion.lift_fac _ _ aux_sym_5181.le⟩
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono (I.comap f).subschemeι).1
    rw [Category.assoc, h_step_14897, h_step_37656, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono (pullback.fst f I.subschemeι)).1
    rw [Category.assoc, h_step_37656, h_step_14897, Category.id_comp]
  have hw : (I.comap f).subschemeι ≫ f
      = (u ≫ pullback.snd f I.subschemeι) ≫ I.subschemeι := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, h_step_37656]
  refine ⟨u ≫ pullback.snd f I.subschemeι, hw.symm, ?_⟩
  exact (IsPullback.of_iso_pullback ⟨hw⟩
    (⟨u, v, huv, hvu⟩ : (I.comap f).subscheme ≅ pullback f I.subschemeι) h_step_37656 rfl).flip

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_25553 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_25553]

namespace AuxNs3914

theorem aux_lem_28382 (S : AuxNs3914 k Y aux_sym_9633) (i : ℕ) (hi : i ≤ S.aux_sym_272) :
    TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 i) := by
  have : AlgebraicGeometry.IsNoetherian (S.aux_sym_217 i) := S.aux_lem_28306 i hi
  exact S.aux_lem_21143 i inferInstance

theorem aux_lem_10184 (S : AuxNs3914 k Y aux_sym_9633) [AlgebraicGeometry.IsReduced Y]
    (i : ℕ) (hi : i ≤ S.aux_sym_272) : AlgebraicGeometry.IsReduced (S.schemeDef_270 i) :=
  S.aux_lem_20554 (fun j hj => S.aux_lem_28306 j hj) i hi

end AuxNs3914

namespace AuxNs2897

variable {S : AuxNs3914 k Y aux_sym_9633} {S' : AuxNs3914 k' Y' h_step_25553}

theorem aux_iff_lem_1730 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272)
    (y : ↥(S'.schemeDef_270 j)) :
    (S'.auxDef_6486 j) y ∈ (↑(S'.sheafDef_18 j).support : Set ↥(S'.aux_sym_217 j)) ↔
      (S.auxDef_6486 (F.reindex j)) ((F.auxDef_469 j hj.le) y) ∈
        (↑(S.sheafDef_18 (F.reindex j)).support : Set ↥(S.aux_sym_217 (F.reindex j))) := by
  have hcomp : (S.auxDef_6486 (F.reindex j)) ((F.auxDef_469 j hj.le) y)
      = (F.aux_sym_7692 j hj.le) ((S'.auxDef_6486 j) y) :=
    congrArg (fun f : S'.schemeDef_270 j ⟶ S.aux_sym_217 (F.reindex j) => f y)
      (F.aux_eq_lem_6367 j hj.le)
  rw [F.center_eq j hj, AuxNs6572.comap_eq_of_scheme_sheaf_lem, Set.mem_preimage, hcomp]

theorem aux_lem_13838 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272) :
    S'.iUnionDef_7 j =
      (fun x : ↥(S'.schemeDef_270 j) => (F.auxDef_469 j hj.le) x) ⁻¹'
        S.iUnionDef_7 (F.reindex j) := by
  have := F.aux_lem_30860 j hj.le
  have h_step_5657 := F.aux_iff_lem_1730 j hj
  have hclosed : IsClosed
      ((fun z : ↥(S.schemeDef_270 (F.reindex j)) => (S.auxDef_6486 (F.reindex j)) z) ⁻¹'
        (↑(S.sheafDef_18 (F.reindex j)).support : Set ↥(S.aux_sym_217 (F.reindex j)))) := by
    rw [← AuxNs6572.comap_eq_of_scheme_sheaf_lem]
    exact ((S.sheafDef_18 (F.reindex j)).comap (S.auxDef_6486 (F.reindex j))).support.2
  refine Set.ext fun x => ?_
  simp only [Set.mem_preimage, S'.i_union_eq_lem_14 j, S.i_union_eq_lem_14 (F.reindex j), Set.mem_sUnion]
  constructor
  · rintro ⟨C', hC', h_step_16718⟩
    rw [S'.aux_iff_lem_1941] at hC'
    obtain ⟨hirr, hsub⟩ := hC'
    refine ⟨closure ((fun z : ↥(S'.schemeDef_270 j) => (F.auxDef_469 j hj.le) z) '' C'), ?_, ?_⟩
    · rw [S.aux_iff_lem_1941]
      refine ⟨AuxNs6572.mem_of_scheme_lem_4 _ hirr, ?_⟩
      rw [Set.image_subset_iff]
      refine closure_minimal ?_ hclosed
      rintro _ ⟨y, hy, rfl⟩
      exact (h_step_5657 y).1 (hsub ⟨y, hy, rfl⟩)
    · exact subset_closure ⟨x, h_step_16718, rfl⟩
  · rintro ⟨C, hC, hxC⟩
    rw [S.aux_iff_lem_1941] at hC
    obtain ⟨hirr, hsub⟩ := hC
    obtain ⟨C', h_step_21357, h_step_16718, aux_sym_446⟩ :=
      (AuxNs6572.iff_of_scheme_lem_12 (F.auxDef_469 j hj.le) hirr x).1 hxC
    refine ⟨C', ?_, h_step_16718⟩
    rw [S'.aux_iff_lem_1941]
    refine ⟨h_step_21357, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (h_step_5657 y).2 ?_
    have hgy : (F.auxDef_469 j hj.le) y ∈ C := by
      rw [← aux_sym_446]
      exact subset_closure ⟨y, hy, rfl⟩
    exact hsub ⟨_, hgy, rfl⟩

theorem aux_lem_9475 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272) :
    (↑(S'.auxDef_5344 j) : Set ↥(S'.schemeDef_270 j)) =
      (fun x : ↥(S'.schemeDef_270 j) => (F.auxDef_469 j hj.le) x) ⁻¹'
        (↑(S.auxDef_5344 (F.reindex j)) : Set ↥(S.schemeDef_270 (F.reindex j))) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.schemeDef_270 j) :=
    S'.aux_lem_28382 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 (F.reindex j)) :=
    S.aux_lem_28382 (F.reindex j) (F.aux_le_lem_2108 hj.le)
  rw [S'.aux_eq_lem_3259 j, S.aux_eq_lem_3259 (F.reindex j), F.aux_lem_13838 j hj]

theorem comap_eq_lem_45 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.aux_sym_272) :
    S'.schemeSheafDef_60 j = (S.schemeSheafDef_60 (F.reindex j)).comap (F.auxDef_469 j hj.le) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.schemeDef_270 j) :=
    S'.aux_lem_28382 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 (F.reindex j)) :=
    S.aux_lem_28382 (F.reindex j) (F.aux_le_lem_2108 hj.le)
  have := S'.aux_lem_10184 j hj.le
  have := S.aux_lem_10184 (F.reindex j) (F.aux_le_lem_2108 hj.le)
  have := F.aux_lem_30860 j hj.le
  have hS : S.auxDef_7070 (F.reindex j) ⊆
      irreducibleComponents ↥(S.schemeDef_270 (F.reindex j)) :=
    fun C hC => ((S.aux_iff_lem_1941 (F.reindex j) C).1 hC).1
  have aux_sym_5944 : (↑(S.auxDef_5344 (F.reindex j)) : Set ↥(S.schemeDef_270 (F.reindex j)))
      = ⋃₀ S.auxDef_7070 (F.reindex j) := by
    rw [S.aux_eq_lem_3259 (F.reindex j)]
    exact S.i_union_eq_lem_14 (F.reindex j)
  have hZ' : (↑(S'.auxDef_5344 j) : Set ↥(S'.schemeDef_270 j))
      = ⇑(F.auxDef_469 j hj.le).base ⁻¹' (⋃₀ S.auxDef_7070 (F.reindex j)) := by
    have h := F.aux_lem_9475 j hj
    rw [S.aux_eq_lem_3259 (F.reindex j), S.i_union_eq_lem_14 (F.reindex j)] at h
    exact h
  rw [S'.scheme_sheaf_eq_lem_20 j, S.scheme_sheaf_eq_lem_20 (F.reindex j)]
  exact (scheme_sheaf_of_i_union_lem (F.auxDef_469 j hj.le)
    (S := S.auxDef_7070 (F.reindex j)) (Z := S.auxDef_5344 (F.reindex j))
    (Z' := S'.auxDef_5344 j) hS aux_sym_5944 hZ').symm

theorem aux_eq_lem_8536 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.aux_sym_272) :
    ∃ g : S'.schemeDef_137 j ⟶ S.schemeDef_137 (F.reindex j),
      g ≫ S.auxDef_10336 (F.reindex j) = S'.auxDef_10336 j ≫ F.auxDef_469 j hj.le ∧
        IsPullback g (S'.auxDef_10336 j) (S.auxDef_10336 (F.reindex j)) (F.auxDef_469 j hj.le) := by
  have key : ∀ J : (S'.schemeDef_270 j).IdealSheafData,
      J = (S.schemeSheafDef_60 (F.reindex j)).comap (F.auxDef_469 j hj.le) →
      ∃ g : J.subscheme ⟶ (S.schemeSheafDef_60 (F.reindex j)).subscheme,
        g ≫ (S.schemeSheafDef_60 (F.reindex j)).subschemeι =
            J.subschemeι ≫ F.auxDef_469 j hj.le ∧
          IsPullback g J.subschemeι (S.schemeSheafDef_60 (F.reindex j)).subschemeι
            (F.auxDef_469 j hj.le) := by
    rintro J rfl
    exact comap_eq_of_scheme_sheaf_lem_42 _ _
  exact key (S'.schemeSheafDef_60 j) (F.comap_eq_lem_45 j hj)

def auxDef_4271 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.aux_sym_272) :
    S'.schemeDef_137 j ⟶ S.schemeDef_137 (F.reindex j) :=
  (F.aux_eq_lem_8536 j hj).choose

theorem aux_lem_27118 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.aux_sym_272) :
    F.auxDef_4271 j hj ≫ S.auxDef_10336 (F.reindex j) =
      S'.auxDef_10336 j ≫ F.auxDef_469 j hj.le :=
  (F.aux_eq_lem_8536 j hj).choose_spec.1

theorem of_scheme_lem_449 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.aux_sym_272) {Z : Scheme.{u}}
    (h : S.schemeDef_270 (F.reindex j) ⟶ Z) :
    F.auxDef_4271 j hj ≫ S.auxDef_10336 (F.reindex j) ≫ h =
      S'.auxDef_10336 j ≫ F.auxDef_469 j hj.le ≫ h := by
  rw [← Category.assoc, F.aux_lem_27118 j hj, Category.assoc]

theorem aux_lem_19159 (F : AuxNs2897 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.aux_sym_272) :
    IsPullback (F.auxDef_4271 j hj) (S'.auxDef_10336 j) (S.auxDef_10336 (F.reindex j))
      (F.auxDef_469 j hj.le) :=
  (F.aux_eq_lem_8536 j hj).choose_spec.2

theorem aux_eq_lem_2515 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272) :
    S'.auxDef_12812 j = (F.auxDef_469 j hj.le) ⁻¹ᵁ (S.auxDef_12812 (F.reindex j)) := by
  refine TopologicalSpace.Opens.ext ?_
  have h1 : (↑(S'.auxDef_12812 j) : Set ↥(S'.schemeDef_270 j))
      = (↑(S'.auxDef_5344 j) : Set ↥(S'.schemeDef_270 j))ᶜ := S'.aux_lem_20183 j
  have h2 : (↑((F.auxDef_469 j hj.le) ⁻¹ᵁ (S.auxDef_12812 (F.reindex j)))
        : Set ↥(S'.schemeDef_270 j))
      = (fun x : ↥(S'.schemeDef_270 j) => (F.auxDef_469 j hj.le) x) ⁻¹'
        (↑(S.auxDef_12812 (F.reindex j)) : Set ↥(S.schemeDef_270 (F.reindex j))) := rfl
  rw [h1, h2, S.aux_lem_20183 (F.reindex j), Set.preimage_compl,
    F.aux_lem_9475 j hj]

theorem of_scheme_lem_50 (F : AuxNs2897 S S') (s : ℕ) (hs : s < S.aux_sym_272)
    (h_step_33004 : ∀ j, j < S'.aux_sym_272 → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.schemeDef_137 s) (p : P ⟶ S'.aux_sym_2645)
    (hcomm : q ≫ S.auxDef_10336 s ≫ S.auxDef_6486 s ≫ S.aux_sym_5623.aux_sym_535 s = p ≫ F.fld_2001) :
    IsEmpty ↥P := by
  have : TopologicalSpace.NoetherianSpace ↥(S.schemeDef_270 s) :=
    S.aux_lem_28382 s hs.le
  constructor
  intro x
  have h_step_44304 : (q ≫ S.auxDef_10336 s ≫ S.auxDef_6486 s) ≫ S.aux_sym_5623.aux_sym_535 s = p ≫ F.fld_2001 := by
    simp only [Category.assoc]
    exact hcomm
  have hpb := IsPullback.of_hasPullback (S.aux_sym_5623.aux_sym_535 s) F.fld_2001
  have hcomap := F.fld_1165 s hs h_step_33004
    (pullback (S.aux_sym_5623.aux_sym_535 s) F.fld_2001)
    (pullback.fst (S.aux_sym_5623.aux_sym_535 s) F.fld_2001)
    (pullback.snd (S.aux_sym_5623.aux_sym_535 s) F.fld_2001) hpb
  have hwf : hpb.lift _ _ h_step_44304 ≫ pullback.fst (S.aux_sym_5623.aux_sym_535 s) F.fld_2001
      = q ≫ S.auxDef_10336 s ≫ S.auxDef_6486 s := hpb.lift_fst _ _ h_step_44304
  have aux_sym_2202 : (pullback.fst (S.aux_sym_5623.aux_sym_535 s) F.fld_2001) ((hpb.lift _ _ h_step_44304) x)
      = (S.auxDef_6486 s) ((S.auxDef_10336 s) (q x)) :=
    congrArg (fun f : P ⟶ S.aux_sym_217 s => f x) hwf
  have hfl : (S.auxDef_10336 s) (q x) ∈ S.iUnionDef_7 s := by
    have h1 : (S.auxDef_10336 s) (q x) ∈ (↑(S.schemeSheafDef_60 s).support : Set ↥(S.schemeDef_270 s)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨q x, rfl⟩
    rw [S.scheme_sheaf_eq_lem_20 s] at h1
    have h2 := (Scheme.IdealSheafData.coe_support_vanishingIdeal (S.auxDef_5344 s)).le h1
    rw [S.aux_eq_lem_3259 s] at h2
    exact h2
  have hmem : (S.auxDef_6486 s) ((S.auxDef_10336 s) (q x)) ∈
      (↑(S.sheafDef_18 s).support : Set ↥(S.aux_sym_217 s)) :=
    S.aux_subset_lem_91 s ⟨_, hfl, rfl⟩
  have h_step_8116 : (hpb.lift _ _ h_step_44304) x ∈ (↑((S.sheafDef_18 s).comap
      (pullback.fst (S.aux_sym_5623.aux_sym_535 s) F.fld_2001)).support
        : Set ↥(pullback (S.aux_sym_5623.aux_sym_535 s) F.fld_2001)) := by
    rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem, Set.mem_preimage, aux_sym_2202]
    exact hmem
  rw [hcomap] at h_step_8116
  simp at h_step_8116

end AuxNs2897

end AuxNs6572

end
