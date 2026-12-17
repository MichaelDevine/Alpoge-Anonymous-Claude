import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafMvpolyEq5
import Reductions.Scheme.SchemeRingHomCompact2
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxSurjectiveLemmas
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafCompact2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem scheme_lem_43 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) {U : Y.Opens} {n : ℕ}
    (c : AuxNs4495 q U n) :
    (morphismRestrict g U ≫ c.map) ≫ schemeDef_107 k n =
      AlgebraicGeometry.Scheme.Opens.ι ((TopologicalSpace.Opens.map g.base).obj U) ≫ (g ≫ q) := by
  rw [Category.assoc, c.fld_2632, ← Category.assoc, morphismRestrict_ι, Category.assoc]

private theorem of_scheme_lem_520 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : AuxNs4495 q U n) :
    AlgebraicGeometry.Etale (morphismRestrict g U ≫ c.map) := by
  have := c.fld_2378
  infer_instance

def AuxNs4495.schemeDef_226 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : AuxNs4495 q U n) :
    AuxNs4495 (g ≫ q) ((TopologicalSpace.Opens.map g.base).obj U) n where
  map := morphismRestrict g U ≫ c.map
  fld_2632 := scheme_lem_43 g c
  fld_2378 := of_scheme_lem_520 g c

@[simp] theorem AuxNs4495.eq_of_scheme_lem_173 {k : Type u} [Field k] {X Y : Scheme.{u}}
    {q : Y ⟶ Spec (CommRingCat.of k)} (g : X ⟶ Y) [AlgebraicGeometry.Etale g]
    {U : Y.Opens} {n : ℕ} (c : AuxNs4495 q U n) :
    (AuxNs4495.schemeDef_226 g c).map = morphismRestrict g U ≫ c.map := rfl

def schemeSheafComapDef_19 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) : Y.IdealSheafData :=
  sSup {J : Y.IdealSheafData | J.comap f ≤ I}

private theorem eq_of_scheme_sheaf_lem_361 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : X.IdealSheafData) :
    schemeSheafComapDef_19 f I = schemeSheafDef_75 f I :=
  le_antisymm (sSup_le fun _ aux_sym_5952 => Scheme.IdealSheafData.le_map_iff_comap_le.mpr aux_sym_5952)
    (le_sSup (Scheme.IdealSheafData.comap_map_le I f))

theorem i_inf_lem_7 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91) :
    AuxNs3509.sheafDef_10 T aux_sym_6589 =
      ⨅ i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx,
        schemeSheafComapDef_19 (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) ((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i) := by
  have h : ∀ i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx,
      schemeSheafDef_75 ((AuxNs3509.auxDef_8956 T aux_sym_6589).ι i)
          ((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i) =
        schemeSheafComapDef_19 (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i)
          ((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i) :=
    fun _ => (eq_of_scheme_sheaf_lem_361 _ _).symm
  show (AuxNs3509.auxDef_8956 T aux_sym_6589).sheafIInfDef = _
  unfold AuxNs2495.AuxNs2538.sheafIInfDef
  exact iInf_congr h

theorem aux_le_lem_7426 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    AuxNs3509.sheafDef_10 T aux_sym_6589 ≤
      schemeSheafComapDef_19 (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) ((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i) := by
  refine le_trans (le_of_eq (i_inf_lem_7 T aux_sym_6589)) ?_
  exact iInf_le (fun j : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx =>
    schemeSheafComapDef_19 (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 j) ((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 j)) i

theorem comap_le_lem_14 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    (AuxNs3509.sheafDef_10 T aux_sym_6589).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) ≤
      (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i :=
  le_trans (Scheme.IdealSheafData.comap_mono _
      ((aux_le_lem_7426 T aux_sym_6589 i).trans_eq (eq_of_scheme_sheaf_lem_361 _ _)))
    (Scheme.IdealSheafData.comap_map_le _ _)

private theorem subset_of_scheme_lem_10 {X : Scheme.{u}} (U : X.Opens) :
    Set.range U.ι.base ⊆ (U : Set ↥X) :=
  (Scheme.Opens.range_ι U).subset

private theorem comap_eq_of_scheme_sheaf_lem_160 {W X Y Z : Scheme.{u}} (a : W ⟶ X) (b : X ⟶ Z) (a' : W ⟶ Y)
    (b' : Y ⟶ Z) (hsq : a ≫ b = a' ≫ b') (I : Z.IdealSheafData) :
    (I.comap b).comap a = (I.comap b').comap a' := by
  have h1 : (I.comap b).comap a = I.comap (a ≫ b) := by
    simp [Scheme.IdealSheafData.comap_comp]
  have h2 : (I.comap b').comap a' = I.comap (a' ≫ b') := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [h1, h2, hsq]

private theorem comap_lem_17 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (hres : ∀ i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx,
      (AuxNs3509.sheafDef_10 T aux_sym_6589).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) =
        (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i)
    (i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx) :
    @schemeSheafComapDef_13 (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme
        (AuxNs3509.sheafDef_10 T aux_sym_6589) (SchemeSheafNs24.auxDef_1624 T aux_sym_6589 i) =
      ((AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i).comap (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv :=
  (SchemeSheafNs24.comap_eq_of_sheaf_lem_6 T aux_sym_6589 i (AuxNs3509.sheafDef_10 T aux_sym_6589)).trans
    (congrArg (fun J : (SchemeSheafNs24.schemeDef_264 T aux_sym_6589 i).IdealSheafData =>
      J.comap (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv) (hres i))

theorem aux_lem_25670 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    [AlgebraicGeometry.LocallyOfFiniteType (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535]
    (h_step_52168 : AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T))
    (hres : ∀ i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx,
      (AuxNs3509.sheafDef_10 T aux_sym_6589).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) =
        (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i) :
    AuxNs4589 (AuxNs3509.auxDef_9862 T aux_sym_6589).base
      (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535 (AuxNs3509.auxDef_9862 T aux_sym_6589).ideal
      (AuxNs3509.auxDef_11811 T) (AuxNs3509.sheafDef_10 T aux_sym_6589) := by
  have := aux_sym_6589.charZero
  have := aux_sym_6589.smooth
  have := aux_sym_6589.fld_2769
  have h_step_37709 : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535) :=
    (inferInstance : AlgebraicGeometry.LocallyOfFiniteType
      (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535)
  intro x
  obtain ⟨i, hxi⟩ := SchemeSheafNs24.aux_mem_lem_129 T aux_sym_6589 x
  have h_step_51045 : AlgebraicGeometry.IsAffine (SchemeSheafNs24.schemeDef_264 T aux_sym_6589 i) := h_step_52168.fld_2854 i
  have h_step_32911 : IsAffineOpen (SchemeSheafNs24.auxDef_1624 T aux_sym_6589 i) :=
    isAffineOpen_opensRange (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i)
  refine ⟨SchemeSheafNs24.auxDef_1624 T aux_sym_6589 i, h_step_32911, hxi, ?_⟩
  have h_step_32927 : SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i ≫ AuxNs3509.auxDef_11962 T aux_sym_6589 =
      ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι :=
    eq_of_scheme_lem_139 T.scheme (AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i
  have hsub : ∀ y : ↥(AuxNs3509.auxDef_9862 T aux_sym_6589).scheme,
      y ∈ (↑(SchemeSheafNs24.auxDef_1624 T aux_sym_6589 i) :
        Set ↥(AuxNs3509.auxDef_9862 T aux_sym_6589).scheme) →
      (AuxNs3509.auxDef_11962 T aux_sym_6589).base y ∈
        (↑((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i) : Set ↥T.scheme) := by
    intro y hy
    have hy' : y ∈ Set.range (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i).base := hy
    obtain ⟨z, rfl⟩ := hy'
    have hz : (AuxNs3509.auxDef_11962 T aux_sym_6589).base ((SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i).base z) =
        ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι.base z := by
      rw [← h_step_32927]
      rfl
    rw [hz]
    exact subset_of_scheme_lem_10 _ ⟨z, rfl⟩
  rcases h_step_52168.dichotomy i with ⟨hdisj, htop⟩ | ⟨n, c, j, hloc, aux_sym_2239⟩
  · left
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro y hy hy2
      have h_step_40754 : y ∈ aux_sym_2398
          ((AuxNs3509.auxDef_710 T aux_sym_6589).comap (AuxNs3509.auxDef_11962 T aux_sym_6589))
          (AuxNs3509.auxDef_11811 T) := hy
      rw [aux_sym_2465 T.base T.aux_sym_535 (AuxNs3509.auxDef_11962 T aux_sym_6589)
        (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T)] at h_step_40754
      have h_step_8918 : (AuxNs3509.auxDef_11962 T aux_sym_6589).base y ∈
          aux_sym_2398 (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T) := h_step_40754
      exact (Set.disjoint_left.mp hdisj) h_step_8918 (hsub y hy2)
    · rw [comap_lem_17 T aux_sym_6589 hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
  · right
    refine ⟨n, SchemeSheafNs24.auxDef_9175 T aux_sym_6589 i c, j, ?_, ?_⟩
    · rw [comap_lem_17 T aux_sym_6589 hres i, hloc]
      exact (SchemeSheafNs24.comap_eq_of_finset_lem_4 T aux_sym_6589 i c {j}).symm
    · have h_step_43007 : c.finsetDef_119 {j} ≤
          (sheafDef_2 T.base T.aux_sym_535 (AuxNs3509.auxDef_710 T aux_sym_6589)
            (AuxNs3509.auxDef_11811 T)).comap
            ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι := aux_sym_2239
      have hmax : sheafDef_2 (AuxNs3509.auxDef_9862 T aux_sym_6589).base
            (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
            (AuxNs3509.auxDef_9862 T aux_sym_6589).ideal (AuxNs3509.auxDef_11811 T) =
          (sheafDef_2 T.base T.aux_sym_535 (AuxNs3509.auxDef_710 T aux_sym_6589)
            (AuxNs3509.auxDef_11811 T)).comap (AuxNs3509.auxDef_11962 T aux_sym_6589) :=
        comap_eq_of_scheme_sheaf_lem_13 T.base T.aux_sym_535 (AuxNs3509.auxDef_11962 T aux_sym_6589)
          (AuxNs3509.auxDef_11811 T - 1) (AuxNs3509.auxDef_710 T aux_sym_6589)
      have h1 : (SchemeSheafNs24.auxDef_9175 T aux_sym_6589 i c).finsetDef_119 {j}
          = (c.finsetDef_119 {j}).comap (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv :=
        SchemeSheafNs24.comap_eq_of_finset_lem_4 T aux_sym_6589 i c {j}
      have h2 := comap_eq_of_scheme_sheaf_lem_160 (SchemeSheafNs24.auxDef_1624 T aux_sym_6589 i).ι
        (AuxNs3509.auxDef_11962 T aux_sym_6589)
        (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι
        (SchemeSheafNs24.aux_lem_28814 T aux_sym_6589 i)
        (sheafDef_2 T.base T.aux_sym_535 (AuxNs3509.auxDef_710 T aux_sym_6589)
          (AuxNs3509.auxDef_11811 T))
      have h3 : (c.finsetDef_119 {j}).comap (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv ≤
          ((sheafDef_2 T.base T.aux_sym_535 (AuxNs3509.auxDef_710 T aux_sym_6589)
            (AuxNs3509.auxDef_11811 T)).comap
              ((AuxNs3509.auxDef_8956 T aux_sym_6589).fld_601 i).ι).comap
            (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv :=
        Scheme.IdealSheafData.comap_mono _ h_step_43007
      show (SchemeSheafNs24.auxDef_9175 T aux_sym_6589 i c).finsetDef_119 {j} ≤
        schemeSheafComapDef_13 (sheafDef_2 (AuxNs3509.auxDef_9862 T aux_sym_6589).base
          (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
          (AuxNs3509.auxDef_9862 T aux_sym_6589).ideal (AuxNs3509.auxDef_11811 T))
          (SchemeSheafNs24.auxDef_1624 T aux_sym_6589 i)
      rw [hmax]
      exact (le_of_eq h1).trans (le_of_le_of_eq h3 h2.symm)

theorem of_comap_lem_5 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h_step_52168 : AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T))
    (hres : ∀ i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx,
      (AuxNs3509.sheafDef_10 T aux_sym_6589).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) =
        (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i)
    (x : ↥(AuxNs3509.auxDef_9862 T aux_sym_6589).scheme) :
    AuxNs6368 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
      [AuxNs3509.sheafDef_10 T aux_sym_6589] x := by
  obtain ⟨i, hxi⟩ := SchemeSheafNs24.aux_mem_lem_129 T aux_sym_6589 x
  have h1 := SchemeSheafNs24.comap_eq_of_sheaf_lem_6 T aux_sym_6589 i (AuxNs3509.sheafDef_10 T aux_sym_6589)
  rcases h_step_52168.dichotomy i with ⟨h_step_1440, htop⟩ | ⟨n, c, j, hlocal, h_step_13306⟩
  · have h2 : ((AuxNs3509.sheafDef_10 T aux_sym_6589).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i)).comap
        (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv = ⊤ := by
      rw [hres i, htop]
      exact Scheme.IdealSheafData.comap_top _
    have key := h1.trans h2
    have aux_sym_4595 : AlgebraicGeometry.Smooth (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535 := by
      have := AuxNs3509.aux_lem_11847 T aux_sym_6589
      have := aux_sym_6589.smooth
      exact (inferInstance : AlgebraicGeometry.Smooth
        (AuxNs3509.auxDef_11962 T aux_sym_6589 ≫ T.aux_sym_535))
    obtain ⟨U, m, hxU, hUle, -, ⟨ch⟩⟩ :=
      le_of_scheme_lem_46 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535 x
        (SchemeSheafNs24.auxDef_1624 T aux_sym_6589 i) hxi
    have h_step_1173 : schemeSheafComapDef_13 (AuxNs3509.sheafDef_10 T aux_sym_6589) U = ⊤ := by
      apply eq_of_scheme_sheaf_lem_278 <;> assumption
    refine of_scheme_sheaf_lem_128 ⟨U, hxU, m, ch, fun _ => none, ?_, ?_, ?_⟩
    · intro r _hr s _hs t aux_sym_1417 _hst
      simp at aux_sym_1417
    · intro r hr h_step_32925
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      exact h_step_1173
    · intro r _hr t aux_sym_1417
      simp at aux_sym_1417
  · have h2 : ((AuxNs3509.sheafDef_10 T aux_sym_6589).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i)).comap
        (SchemeSheafNs24.schemeDef_23 T aux_sym_6589 i).inv = (SchemeSheafNs24.auxDef_9175 T aux_sym_6589 i c).finsetDef_119 {j} := by
      rw [hres i, hlocal, SchemeSheafNs24.comap_eq_of_finset_lem_4]
    have key := h1.trans h2
    refine of_scheme_sheaf_lem_128
      ⟨SchemeSheafNs24.auxDef_1624 T aux_sym_6589 i, hxi, n, SchemeSheafNs24.auxDef_9175 T aux_sym_6589 i c, fun _ => some j,
        ?_, ?_, ?_⟩
    · intro r hr s hs t h_step_8659 _hst
      have hr1 : r < 1 := by simpa using hr
      have hs1 : s < 1 := by simpa using hs
      omega
    · intro r _hr hnone
      simp at hnone
    · intro r hr t aux_sym_1417
      have hr1 : r < 1 := by simpa using hr
      have hr0 : r = 0 := by omega
      subst hr0
      obtain rfl : j = t := Option.some.inj aux_sym_1417
      exact key

theorem aux_lem_11991 (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91)
    (h_step_52168 : AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
      (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T))
    (hres : ∀ i : (AuxNs3509.auxDef_8956 T aux_sym_6589).idx,
      (AuxNs3509.sheafDef_10 T aux_sym_6589).comap (SchemeSheafNs24.schemeDef_98 T aux_sym_6589 i) =
        (AuxNs3509.auxDef_8956 T aux_sym_6589).aux_sym_1279 i)
    (aux_sym_4595 : schemeSheafDef_14 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
      (AuxNs3509.sheafDef_10 T aux_sym_6589)) :
    AuxNs918 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
      [AuxNs3509.sheafDef_10 T aux_sym_6589] := by
  refine (iff_of_scheme_sheaf_lem_39 _ _).mpr
    ⟨?_, fun x => of_comap_lem_5 T aux_sym_6589 h_step_52168 hres x⟩
  intro D hD
  have hD' : D = AuxNs3509.sheafDef_10 T aux_sym_6589 := List.mem_singleton.mp hD
  subst hD'
  exact aux_sym_4595

end AuxNs6572

end
