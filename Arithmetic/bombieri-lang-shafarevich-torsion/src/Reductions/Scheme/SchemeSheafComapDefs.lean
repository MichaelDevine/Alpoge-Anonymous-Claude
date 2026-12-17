import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafComap14
import Reductions.Scheme.SchemeSheafSubmodule5
import Reductions.Scheme.SchemeSheafComapEq20
import Reductions.Scheme.SchemeSheafSubmoduleMem
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafComap7
import Reductions.Scheme.SchemeSheafListDefs5
import Reductions.Scheme.SchemeSheafListDefs7
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace AuxNs6572

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {aux_sym_9633 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType aux_sym_9633]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {h_step_25553 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType h_step_25553]

structure AuxNs2897 (S : AuxNs3914 k Y aux_sym_9633) (S' : AuxNs3914 k' Y' h_step_25553) where
  fld_2001 : S'.aux_sym_2645 ⟶ S.aux_sym_2645
  fld_1754 : AlgebraicGeometry.Flat fld_2001
  aux_sym_1424 : Y' ⟶ Y
  fld_2784 : IsPullback aux_sym_1424 S'.emb S.emb fld_2001
  reindex : ℕ → ℕ
  aux_sym_7692 : ∀ j : ℕ, j ≤ S'.aux_sym_272 → (S'.aux_sym_217 j ⟶ S.aux_sym_217 (reindex j))
  fld_101 : ∀ j : ℕ, j < S'.aux_sym_272 → reindex j < S.aux_sym_272
  fld_1825 : ∀ j : ℕ, j < S'.aux_sym_272 → reindex j < reindex (j + 1)
  fld_248 : reindex S'.aux_sym_272 = S.aux_sym_272
  fld_314 : ∀ (j : ℕ) (hj : j ≤ S'.aux_sym_272),
    IsPullback (aux_sym_7692 j hj) (S'.aux_sym_5623.aux_sym_535 j)
      (S.aux_sym_5623.aux_sym_535 (reindex j)) fld_2001
  fld_2648 : ∀ (j : ℕ) (hj : j ≤ S'.aux_sym_272) (i : ℕ) (hi : i ≤ reindex j),
    (∀ m, i ≤ m → m < reindex j → ∀ j', j' < S'.aux_sym_272 → reindex j' ≠ m) →
    IsPullback (aux_sym_7692 j hj ≫ S.aux_sym_5623.aux_decl_44 hi) (S'.aux_sym_5623.aux_sym_535 j)
      (S.aux_sym_5623.aux_sym_535 i) fld_2001
  aux_sym_3721 : ∀ (j : ℕ) (hj : j < S'.aux_sym_272) (hσ : reindex j + 1 ≤ reindex (j + 1)),
    IsPullback (aux_sym_7692 (j + 1) (Nat.succ_le_of_lt hj) ≫ S.aux_sym_5623.aux_decl_44 hσ)
      (S'.aux_sym_771 j) (S.aux_sym_771 (reindex j)) (aux_sym_7692 j (Nat.le_of_lt hj))
  center_eq : ∀ (j : ℕ) (hj : j < S'.aux_sym_272),
    S'.sheafDef_18 j = (S.sheafDef_18 (reindex j)).comap (aux_sym_7692 j (Nat.le_of_lt hj))
  fld_1165 : ∀ i, i < S.aux_sym_272 → (∀ j, j < S'.aux_sym_272 → reindex j ≠ i) →
    ∀ (P : Scheme.{u}) (q : P ⟶ S.aux_sym_217 i) (p : P ⟶ S'.aux_sym_2645),
      IsPullback q p (S.aux_sym_5623.aux_sym_535 i) fld_2001 → (S.sheafDef_18 i).comap q = ⊤

namespace AuxNs2897

variable {S : AuxNs3914 k Y aux_sym_9633} {S' : AuxNs3914 k' Y' h_step_25553}

instance h_step_11571 (F : AuxNs2897 S S') :
    AlgebraicGeometry.Flat F.fld_2001 := F.fld_1754

private theorem aux_le_lem_4714
    {σ : ℕ → ℕ} {N : ℕ} (h : ∀ j, j < N → σ j < σ (j + 1)) :
    ∀ j, j ≤ N → ∀ i, i < j → σ i < σ j := by
  intro j hj i hij
  exact strictMonoOn_Iic_of_lt_succ h (Set.mem_Iic.mpr (le_trans (le_of_lt hij) hj))
    (Set.mem_Iic.mpr hj) hij

theorem aux_lt_lem_304 (F : AuxNs2897 S S') {i j : ℕ} (hij : i < j) (hj : j ≤ S'.aux_sym_272) :
    F.reindex i < F.reindex j :=
  aux_le_lem_4714 (σ := F.reindex) (N := S'.aux_sym_272)
    F.fld_1825 j hj i hij

theorem aux_le_lem_2108 (F : AuxNs2897 S S') {j : ℕ} (hj : j ≤ S'.aux_sym_272) :
    F.reindex j ≤ S.aux_sym_272 := by
  rcases eq_or_lt_of_le hj with h | h
  · subst h
    exact le_of_eq F.fld_248
  · exact le_of_lt (F.fld_101 j h)

theorem aux_lem_25540 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    AlgebraicGeometry.Flat (F.aux_sym_7692 j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.fld_314 j hj).flip F.fld_1754

theorem aux_lem_24199 (F : AuxNs2897 S S') [AlgebraicGeometry.Smooth F.fld_2001]
    (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    AlgebraicGeometry.Smooth (F.aux_sym_7692 j hj) := by
  have hsq : IsPullback (F.aux_sym_7692 j hj) (S'.aux_sym_5623.aux_sym_535 j)
      (S.aux_sym_5623.aux_sym_535 (F.reindex j)) F.fld_2001 := F.fld_314 j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) hsq.flip inferInstance

theorem aux_ne_lem_241 (F : AuxNs2897 S S') (m : ℕ)
    (hm : m < F.reindex 0) (j : ℕ) (hj : j < S'.aux_sym_272) : F.reindex j ≠ m := by
  have h : F.reindex 0 ≤ F.reindex j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact le_rfl
    · exact le_of_lt (F.aux_lt_lem_304 h0 (le_of_lt hj))
  omega

theorem aux_ne_lem_27 (F : AuxNs2897 S S') (j : ℕ) (hj : j < S'.aux_sym_272) (m : ℕ)
    (h1 : F.reindex j < m) (h2 : m < F.reindex (j + 1)) (j' : ℕ) (hj' : j' < S'.aux_sym_272) :
    F.reindex j' ≠ m := by
  intro h_step_12015
  rcases Nat.lt_or_ge j' (j + 1) with hlt | aux_sym_1561
  · have hle : F.reindex j' ≤ F.reindex j := by
      rcases Nat.lt_or_ge j' j with h | h
      · exact le_of_lt (F.aux_lt_lem_304 h (le_of_lt hj))
      · have h_step_34372 : j' = j := le_antisymm (Nat.lt_succ_iff.mp hlt) h
        subst h_step_34372
        exact le_rfl
    omega
  · have hle : F.reindex (j + 1) ≤ F.reindex j' := by
      rcases Nat.eq_or_lt_of_le aux_sym_1561 with h | h
      · exact le_of_eq (congrArg F.reindex h)
      · exact le_of_lt (F.aux_lt_lem_304 h (le_of_lt hj'))
    omega

private theorem comap_le_lem_11 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    ∀ (n i : ℕ) (hi : i ≤ F.reindex j), i + n = F.reindex j →
      (∀ m, i ≤ m → m < F.reindex j → ∀ j', j' < S'.aux_sym_272 → F.reindex j' ≠ m) →
      (S.schemeSheafDef_64 i).comap (F.aux_sym_7692 j hj ≫ S.aux_sym_5623.aux_decl_44 hi)
        = (S.schemeSheafDef_64 (F.reindex j)).comap (F.aux_sym_7692 j hj) := by
  intro n
  induction n with
  | zero =>
      intro i hi hsum _
      have h_step_15621 : i = F.reindex j := by omega
      subst h_step_15621
      rw [S.aux_sym_5623.aux_eq_lem_12019 hi, Category.comp_id]
  | succ n ih =>
      intro i hi hsum h_step_33004
      have hi1 : i + 1 ≤ F.reindex j := by omega
      have hlen : F.reindex j ≤ S.aux_sym_272 := F.aux_le_lem_2108 hj
      have hiS : i + 1 ≤ S.aux_sym_272 := le_trans hi1 hlen
      have := S.aux_lem_28306 (i + 1) hiS
      have h_step_11902 := ih (i + 1) hi1 (by omega)
        (fun m hm aux_sym_3668 j' hj' => h_step_33004 m (by omega) aux_sym_3668 j' hj')
      have h_step_7145 : S.aux_sym_5623.aux_decl_44 hi1 ≫ S.aux_sym_771 i = S.aux_sym_5623.aux_decl_44 hi := by
        have h := S.aux_sym_5623.aux_eq_lem_9867 (Nat.le_succ i) hi1
        rw [← S.aux_sym_5623.aux_eq_lem_9810] at h
        exact h
      have htop : (S.sheafDef_18 i).comap (F.aux_sym_7692 j hj ≫ S.aux_sym_5623.aux_decl_44 hi) = ⊤ :=
        F.fld_1165 i (by omega) (fun j' hj' => h_step_33004 i le_rfl (by omega) j' hj')
          (S'.aux_sym_217 j) (F.aux_sym_7692 j hj ≫ S.aux_sym_5623.aux_decl_44 hi)
          (S'.aux_sym_5623.aux_sym_535 j) (F.fld_2648 j hj i hi h_step_33004)
      have hg : ((S.sheafDef_18 i).comap (S.aux_sym_771 i)).comap
          (F.aux_sym_7692 j hj ≫ S.aux_sym_5623.aux_decl_44 hi1) = ⊤ := by
        rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, h_step_7145]
        exact htop
      have hst := comap_eq_of_scheme_sheaf_lem_157 (S.aux_sym_771 i)
        (S.sheafDef_18 i) (S.schemeSheafDef_64 i) (F.aux_sym_7692 j hj ≫ S.aux_sym_5623.aux_decl_44 hi1) hg
      rw [← h_step_11902, S.aux_lem_19058 i, hst, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
        h_step_7145]

theorem comap_eq_lem_9 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    S'.schemeSheafDef_64 j = (S.schemeSheafDef_64 (F.reindex j)).comap (F.aux_sym_7692 j hj) := by
  revert hj
  induction j with
  | zero =>
      intro hj
      have h0 : (0 : ℕ) ≤ F.reindex 0 := Nat.zero_le _
      have h_step_33004 : ∀ m, 0 ≤ m → m < F.reindex 0 → ∀ j', j' < S'.aux_sym_272 → F.reindex j' ≠ m :=
        fun m _ hm j' hj' => F.aux_ne_lem_241 m hm j' hj'
      have h_step_2030 := comap_le_lem_11 F 0 hj (F.reindex 0) 0 h0 (by omega) h_step_33004
      have h_step_21305 : IsPullback (F.aux_sym_7692 0 hj ≫ S.aux_sym_5623.aux_decl_44 h0)
          (S'.aux_sym_5623.aux_sym_535 0) (S.aux_sym_5623.aux_sym_535 0) F.fld_2001 :=
        F.fld_2648 0 hj 0 h0 h_step_33004
      have hcomm : S'.aux_sym_5623.isoZero.inv ≫ (F.aux_sym_7692 0 hj ≫ S.aux_sym_5623.aux_decl_44 h0)
          = F.fld_2001 ≫ S.aux_sym_5623.isoZero.inv := by
        have h1 := h_step_21305.w
        rw [S.aux_sym_5623.aux_eq_lem_621, S'.aux_sym_5623.aux_eq_lem_621] at h1
        have h2 : (S'.aux_sym_5623.isoZero.inv ≫ (F.aux_sym_7692 0 hj ≫ S.aux_sym_5623.aux_decl_44 h0)) ≫
            S.aux_sym_5623.isoZero.hom
            = (F.fld_2001 ≫ S.aux_sym_5623.isoZero.inv) ≫ S.aux_sym_5623.isoZero.hom := by
          simp only [Category.assoc] at h1 ⊢
          rw [h1]
          simp
        exact (cancel_mono S.aux_sym_5623.isoZero.hom).mp h2
      have hD : IsPullback F.fld_2001 S'.aux_sym_5623.isoZero.inv S.aux_sym_5623.isoZero.inv
          (F.aux_sym_7692 0 hj ≫ S.aux_sym_5623.aux_decl_44 h0) :=
        (IsPullback.of_horiz_isIso ⟨hcomm⟩).flip
      have hC : IsPullback F.aux_sym_1424 (S'.emb ≫ S'.aux_sym_5623.isoZero.inv)
          (S.emb ≫ S.aux_sym_5623.isoZero.inv) (F.aux_sym_7692 0 hj ≫ S.aux_sym_5623.aux_decl_44 h0) :=
        F.fld_2784.paste_vert hD
      have : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.aux_sym_5623.isoZero.inv) := inferInstance
      have : AlgebraicGeometry.QuasiCompact (S'.emb ≫ S'.aux_sym_5623.isoZero.inv) :=
        of_scheme_lem_446 hC
      have : AlgebraicGeometry.Flat (F.aux_sym_7692 0 hj ≫ S.aux_sym_5623.aux_decl_44 h0) :=
        MorphismProperty.IsStableUnderBaseChange.of_isPullback
          (P := @AlgebraicGeometry.Flat) h_step_21305.flip inferInstance
      rw [← h_step_2030, S'.scheme_eq_lem_71, S.scheme_eq_lem_71]
      exact comap_eq_of_scheme_lem_39 hC
  | succ n ih =>
      intro hj
      have hn : n < S'.aux_sym_272 := Nat.lt_of_succ_le hj
      have hnle : n ≤ S'.aux_sym_272 := Nat.le_of_lt hn
      have hσ : F.reindex n + 1 ≤ F.reindex (n + 1) := F.fld_1825 n hn
      have hlen : F.reindex (n + 1) ≤ S.aux_sym_272 := F.aux_le_lem_2108 hj
      have h_step_11902 := ih hnle
      have h_step_12407 : S'.sheafDef_18 n
          = (S.sheafDef_18 (F.reindex n)).comap (F.aux_sym_7692 n hnle) := F.center_eq n hn
      have : AlgebraicGeometry.Flat (F.aux_sym_7692 n hnle) := F.aux_lem_25540 n hnle
      have := S.aux_lem_28306 (F.reindex n + 1) (le_trans hσ hlen)
      have := S'.aux_lem_28306 (n + 1) hj
      have hst := comap_eq_of_scheme_sheaf_lem_159
        (S.aux_sym_771 (F.reindex n)) (F.aux_sym_7692 n hnle) (S'.aux_sym_771 n)
        (F.aux_sym_7692 (n + 1) hj ≫ S.aux_sym_5623.aux_decl_44 hσ)
        (F.aux_sym_3721 n hn hσ) (S.sheafDef_18 (F.reindex n))
        (S.schemeSheafDef_64 (F.reindex n))
        (S.aux_sym_5623.aux_lem_28122 (F.reindex n) (F.fld_101 n hn))
      have h_step_51898 : ∀ m, F.reindex n + 1 ≤ m → m < F.reindex (n + 1) →
          ∀ j', j' < S'.aux_sym_272 → F.reindex j' ≠ m :=
        fun m h1 h2 j' hj' => F.aux_ne_lem_27 n hn m (by omega) h2 j' hj'
      have h_step_2030 := comap_le_lem_11 F (n + 1) hj
        (F.reindex (n + 1) - (F.reindex n + 1)) (F.reindex n + 1) hσ (by omega) h_step_51898
      rw [← h_step_2030, S.aux_lem_19058 (F.reindex n), hst, ← h_step_11902, ← h_step_12407]
      exact S'.aux_lem_19058 n

private theorem eq_of_scheme_lem_482
    {A Z W : Scheme.{u}} (g : Z ⟶ A) (i : W ⟶ A)
    [CategoryTheory.Mono g] [CategoryTheory.Mono i] (a : W ⟶ Z) (b : Z ⟶ W)
    (ha : a ≫ g = i) (hb : b ≫ i = g) :
    ∃ u : W ≅ Z, u.hom ≫ g = i := by
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono i).mp ?_
    rw [Category.assoc, hb, ha, Category.id_comp]
  · refine (cancel_mono g).mp ?_
    rw [Category.assoc, ha, hb, Category.id_comp]

private theorem scheme_eq_lem_72
    {A Z : Scheme.{u}} (g : Z ⟶ A) [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι := by
  have aux_sym_5181 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι = Scheme.Hom.ker g :=
    AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq aux_sym_5181.symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g := le_of_eq aux_sym_5181
  exact eq_of_scheme_lem_482 g (Scheme.Hom.ker g).subschemeι
    (AlgebraicGeometry.IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1)
    (AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)
    (AlgebraicGeometry.IsClosedImmersion.lift_fac ..)

private theorem eq_of_scheme_sheaf_lem_279
    {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) (J : A.IdealSheafData)
    (aux_sym_5952 : J = Scheme.Hom.ker (pullback.fst f I.subschemeι)) :
    ∃ g : J.subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = J.subschemeι ≫ f ∧
        IsPullback g J.subschemeι I.subschemeι f := by
  subst aux_sym_5952
  have : AlgebraicGeometry.IsClosedImmersion (pullback.fst f I.subschemeι) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.IsClosedImmersion)
      (IsPullback.of_hasPullback f I.subschemeι).flip inferInstance
  obtain ⟨u, hu⟩ := scheme_eq_lem_72 (pullback.fst f I.subschemeι)
  have hfst : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f
      = u.hom ≫ pullback.snd f I.subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst]
  have hsnd : (u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.snd I.subschemeι f
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι := by
    rw [Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd, hu]
  have hcomm : ((u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f)
        ≫ I.subschemeι
      = (Scheme.Hom.ker (pullback.fst f I.subschemeι)).subschemeι ≫ f := by
    rw [hfst, Category.assoc, ← pullback.condition, ← Category.assoc, hu]
  exact ⟨(u ≪≫ pullbackSymmetry f I.subschemeι).hom ≫ pullback.fst I.subschemeι f, hcomm,
    IsPullback.of_iso_pullback ⟨hcomm⟩ (u ≪≫ pullbackSymmetry f I.subschemeι) rfl hsnd⟩

theorem aux_eq_lem_13578 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    ∃ g : S'.schemeDef_270 j ⟶ S.schemeDef_270 (F.reindex j),
      g ≫ S.auxDef_6486 (F.reindex j) = S'.auxDef_6486 j ≫ F.aux_sym_7692 j hj ∧
        IsPullback g (S'.auxDef_6486 j) (S.auxDef_6486 (F.reindex j)) (F.aux_sym_7692 j hj) := by
  have aux_sym_5952 : S'.schemeSheafDef_64 j
      = Scheme.Hom.ker (pullback.fst (F.aux_sym_7692 j hj)
          (S.schemeSheafDef_64 (F.reindex j)).subschemeι) := F.comap_eq_lem_9 j hj
  exact eq_of_scheme_sheaf_lem_279 (F.aux_sym_7692 j hj)
    (S.schemeSheafDef_64 (F.reindex j)) (S'.schemeSheafDef_64 j) aux_sym_5952

def auxDef_469 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    S'.schemeDef_270 j ⟶ S.schemeDef_270 (F.reindex j) :=
  (F.aux_eq_lem_13578 j hj).choose

theorem aux_eq_lem_6367 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    F.auxDef_469 j hj ≫ S.auxDef_6486 (F.reindex j) = S'.auxDef_6486 j ≫ F.aux_sym_7692 j hj :=
  (F.aux_eq_lem_13578 j hj).choose_spec.1

theorem aux_lem_23693 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    IsPullback (F.auxDef_469 j hj) (S'.auxDef_6486 j) (S.auxDef_6486 (F.reindex j))
      (F.aux_sym_7692 j hj) :=
  (F.aux_eq_lem_13578 j hj).choose_spec.2

theorem aux_lem_30860 (F : AuxNs2897 S S') (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    AlgebraicGeometry.Flat (F.auxDef_469 j hj) := by
  have hst : MorphismProperty.IsStableUnderBaseChange
      (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) := inferInstance
  exact hst.of_isPullback (F.aux_lem_23693 j hj).flip (F.aux_lem_25540 j hj)

theorem aux_lem_17440 (F : AuxNs2897 S S') [AlgebraicGeometry.Smooth F.fld_2001]
    (j : ℕ) (hj : j ≤ S'.aux_sym_272) :
    AlgebraicGeometry.Smooth (F.auxDef_469 j hj) := by
  have : AlgebraicGeometry.Smooth (F.aux_sym_7692 j hj) := F.aux_lem_24199 j hj
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Smooth) (F.aux_lem_23693 j hj).flip inferInstance

end AuxNs2897

def auxDef_2460 (S : AuxNs3914 k Y aux_sym_9633) (S' : AuxNs3914 k' Y' h_step_25553)
    (f : S'.aux_sym_2645 ⟶ S.aux_sym_2645) [AlgebraicGeometry.Flat f] (b : Y' ⟶ Y)
    (hb : IsPullback b S'.emb S.emb f)
    (hpb : AuxNs3978 f S'.aux_sym_5623 S.aux_sym_5623) :
    AuxNs2897 S S' where
  fld_2001 := f
  fld_1754 := inferInstance
  aux_sym_1424 := b
  fld_2784 := hb
  reindex := (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose
  aux_sym_7692 := (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose_spec.choose
  fld_101 := (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose_spec.choose_spec.1
  fld_1825 := (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose_spec.choose_spec.2.1
  fld_248 := (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose_spec.choose_spec.2.2.1
  fld_314 := (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose_spec.choose_spec.2.2.2.1
  fld_2648 := (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose_spec.choose_spec.2.2.2.2.1
  aux_sym_3721 :=
    (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose_spec.choose_spec.2.2.2.2.2.1
  center_eq :=
    (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose_spec.choose_spec.2.2.2.2.2.2.1
  fld_1165 :=
    (AuxNs3978.scheme_comap_le_lem_2 f hpb).choose_spec.choose_spec.2.2.2.2.2.2.2

end AuxNs6572

end
