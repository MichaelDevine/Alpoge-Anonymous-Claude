import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafKaehler3
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList17
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafRingHom21
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs1715

private theorem eq_of_scheme_sheaf_lem_11 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    aux_sym_2398 A m = ((sheafDef_2 k p A m).support : Set ↥P) := by
  have hlt : m - 1 < m := by omega
  have hd := eq_of_scheme_sheaf_lem_209 k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega] at hd
  ext x
  rw [← hd]
  exact iff_of_sheaf_lem_5 _ x

private theorem comap_eq_of_scheme_sheaf_lem_152 {X : Scheme.{u}} (D : X.IdealSheafData) (V : X.Opens) :
    schemeSheafComapDef_13 D V = D.comap V.ι := rfl

private theorem mem_of_scheme_sheaf_lem_34 {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs3839 p I m E) (H : X.IdealSheafData) (i : ℕ)
    (x : ↥(s.obj i))
    (hx : x ∈ ((AuxNs2495.sheafComapDef_15 s H i).support : Set ↥(s.obj i))) :
    x ∈ ((s.toAuxStruct155.aux_sym_166 i H).support : Set ↥(s.obj i)) := by
  have he := eq_of_scheme_sheaf_lem_323 s H i
  rw [← he]
  exact hx

private theorem subset_of_scheme_sheaf_lem_12 (k : Type u) [Field k]
    [CharZero k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A H : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hH : AuxNs4589 k p A μ H) :
    aux_sym_2398 A μ ⊆ (H.support : Set ↥P) := by
  intro x hx
  obtain ⟨U, _, hxU, h_step_49023⟩ := hH x
  rcases h_step_49023 with ⟨hdisj, _⟩ | ⟨_, _, _, h_step_40667, h_step_38960⟩
  · exact absurd hxU (Set.disjoint_left.1 hdisj hx)
  · have aux_sym_2239 : x ∈ ((sheafDef_2 k p A μ).support : Set ↥P) := by
      rw [← eq_of_scheme_sheaf_lem_11 k p A μ hμ]
      exact hx
    have hbase : (U.ι).base (⟨x, hxU⟩ : ↥U) = x := rfl
    have h1 : (⟨x, hxU⟩ : ↥U) ∈ ((sheafDef_2 k p A μ).comap U.ι).support := by
      refine AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.2 ?_
      rw [hbase]
      exact aux_sym_2239
    have hle : (H.comap U.ι) ≤ ((sheafDef_2 k p A μ).comap U.ι) := by
      rw [← comap_eq_of_scheme_sheaf_lem_152, ← comap_eq_of_scheme_sheaf_lem_152, h_step_40667]
      exact h_step_38960
    have h2 : (⟨x, hxU⟩ : ↥U) ∈ (H.comap U.ι).support :=
      Scheme.IdealSheafData.support_antitone hle h1
    have h3 := AlgebraicGeometry.Scheme.IdealSheafData.comap_of_sheaf_lem_21.1 h2
    rw [hbase] at h3
    exact h3

private theorem comap_eq_of_scheme_lem_24 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (aux_sym_5952 : aux_sym_2398 J n = ∅) :
    aux_sym_2398 (J.comap e.hom) n = ∅ := by
  rw [comap_eq_of_scheme_sheaf_lem_106 e J n, aux_sym_5952, Set.preimage_empty]

private theorem eq_of_scheme_sheaf_lem_136 {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : Y.IdealSheafData) (n : ℕ) (aux_sym_5952 : aux_sym_2398 (J.comap e.hom) n = ∅) :
    aux_sym_2398 J n = ∅ := by
  rw [comap_eq_of_scheme_sheaf_lem_106 e J n] at aux_sym_5952
  have hsurj : ∀ y : ↥Y, ∃ x : ↥X, e.hom x = y := by
    intro y
    refine ⟨e.inv y, ?_⟩
    simp
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨x, hx⟩ := hsurj y
  have hmem : x ∈ (⇑e.hom ⁻¹' aux_sym_2398 J n) := by
    simp only [Set.mem_preimage, hx]
    exact hy
  rw [aux_sym_5952] at hmem
  exact hmem

private theorem eq_of_scheme_sheaf_lem_163 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E)
    (t : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : SchemeSheafListStruct6.{u}) (n : ℕ)
    (ht : ∀ i : ℕ, i = t.length → aux_sym_2398 (t.ideal i) n = ∅)
    (hs : t.length = 0 → ∀ i : ℕ, i = s.length → aux_sym_2398 (s.ideal i) n = ∅) :
    aux_sym_2398 ((s.auxDef_279 t hinv).ideal (s.auxDef_279 t hinv).length) n = ∅ := by
  have key : ∀ i : ℕ, i = s.length + t.length →
      aux_sym_2398 ((s.auxDef_279 t hinv).ideal i) n = ∅ := by
    rintro i rfl
    rw [AuxNs3839.aux_eq_lem_15965]
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hle : s.length + t.length ≤ s.length := by omega
      have hobj : (s.auxDef_13977 t).obj (s.length + t.length) = s.obj (s.length + t.length) :=
        AuxNs3839.aux_eq_lem_9702 s t hle
      rw [AuxNs3839.comap_eq_lem_27 s t hle]
      exact comap_eq_of_scheme_lem_24 (eqToIso hobj) _ _                 (hs hz _ (by omega))
    · have hgt : s.length < s.length + t.length := by omega
      have hobj : (s.auxDef_13977 t).obj (s.length + t.length)
          = t.obj (s.length + t.length - s.length) :=
        AuxNs3839.aux_eq_lem_9295 s t hgt
      rw [AuxNs3839.comap_lem_44 s t hgt]
      exact comap_eq_of_scheme_lem_24 (eqToIso hobj) _ _                 (ht _ (by omega))
  exact key _ (AuxNs3839.aux_lem_27339 s t hinv)

private theorem eq_of_sheaf_lem_20 (h_step_14244 : AuxNs2545.{u}) (P : ℕ → Prop)
    (A : ℕ → AuxNs588.{u}) (B : AuxNs588.{u})
    (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (S : AuxNs6492.{u}) (h_step_52900 : S.AuxNs91) (h_step_19773 : 1 ≤ S.mult)
    (h_step_45050 : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535))
    (Hc : (s.obj s.length).IdealSheafData)
    (h_step_3871 : @AuxNs4589 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.aux_sym_535) hft (s.ideal s.length) S.mult Hc)
    (keep : ℕ)
    (hVc : (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).AuxNs91)
    (h_step_10002 : P (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).dim)
    (hN : ∀ i ≤ (AuxNs3839.aux_decl_829
          (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).toAuxStruct155.length,
        AlgebraicGeometry.IsLocallyNoetherian
          ((AuxNs3839.aux_decl_829
            (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).toAuxStruct155.obj i)) :
    ∀ i : ℕ, i = (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)).length →
      aux_sym_2398 ((A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)).ideal i)
        (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).mult = ∅ := by
  rintro i rfl
  have := hft
  have := aux_sym_4595
  have : CharZero S.base := h_step_52900.charZero
  have h_step_39395 : (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).auxDef_7325 :=
    AuxNs1396.of_sheaf_list_lem_13 h_step_14244 S h_step_52900 h_step_19773 h_step_45050 s hft [Hc] keep hVc
  have h_step_35767 : (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).auxDef_9185 hVc.fld_2769 :=
    AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S h_step_52900 h_step_19773 h_step_45050 s hft [Hc] keep hVc
  have hj : 0 < (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).boundary.length := by
    rw [AuxNs3509.eq_of_sheaf_list_lem]
    simp
  obtain ⟨aux_sym_4569, bv, _, aux_sym_2752, _, aux_sym_8179, aux_sym_6041, h_step_17493, _⟩ :=
    (hspec 0).shape (AuxNs3509.sheafListDef_2 S s hft [Hc] keep) hVc h_step_10002 h_step_39395 h_step_35767 hj
  have h_step_44906 : @AuxNs4589 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.aux_sym_535) hft (AuxNs1396.sheafDef_21 S s hft) (auxDef_11915 S.mult) Hc :=
    of_scheme_sheaf_lem_62 h_step_14244 S.base (s.proj s.length ≫ S.aux_sym_535)
      (s.ideal s.length) S.mult h_step_19773 (AuxNs1396.aux_le_lem_3601 h_step_14244 S h_step_52900 h_step_45050 s) Hc h_step_3871
  have h_step_9957 : @AuxNs4589 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).base _
      (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).scheme
      (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).aux_sym_535 hVc.fld_2769
      (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).ideal
      (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).mult Hc := by
    rw [AuxNs3509.eq_of_sheaf_list_lem_9]
    exact @of_scheme_sheaf_lem_118 S.base _ (s.obj s.length)
      (s.proj s.length ≫ S.aux_sym_535)
      (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).aux_sym_535 hft hVc.fld_2769
      (AuxNs1396.sheafDef_21 S s hft) (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).ideal Hc Hc
      (auxDef_11915 S.mult)
      (AuxNs3509.eq_of_sheaf_list_lem_12 S s hft [Hc] keep).symm
      (AuxNs1396.eq_of_sheaf_list_lem_25 S s hft [Hc] keep).symm rfl h_step_44906
  have h_step_35061 : ∀ x : ↥(AuxNs3509.sheafListDef_2 S s hft [Hc] keep).scheme,
      aux_sym_9990 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).ideal x
        ≤ (((AuxNs3509.sheafListDef_2 S s hft [Hc] keep).mult : ℕ) : ℕ∞) :=
    (AuxNs6492.aux_iff_lem_225 _).1 h_step_39395
  have : CharZero (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).base := hVc.charZero
  have h_step_14306 := aux_lem_32272 h_step_14244 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)
    hVc (AuxNs3839.aux_decl_829 (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)))
    (AuxNs3839.aux_decl_829
      (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).length (le_refl _)
  have h_step_15413 := aux_lem_25327 h_step_14244 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)
    hVc (AuxNs3839.aux_decl_829 (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)))
    (AuxNs3839.aux_decl_829
      (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).length (le_refl _)
  have h_step_30945 := of_sheaf_lem_21 h_step_14244
    (AuxNs3509.sheafListDef_2 S s hft [Hc] keep) hVc h_step_35061 Hc h_step_9957
    (AuxNs3839.aux_decl_829 (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)))
    (AuxNs3839.aux_decl_829
      (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).length (le_refl _)
  have h_step_14298 := @subset_of_scheme_sheaf_lem_12
    (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).base _ _ _
    ((AuxNs3839.aux_decl_829 (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).proj
        (AuxNs3839.aux_decl_829
          (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).length ≫
      (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).aux_sym_535) h_step_15413 h_step_14306
    ((AuxNs3839.aux_decl_829 (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).ideal
      (AuxNs3839.aux_decl_829
        (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).length)
    (AuxNs2495.sheafComapDef_15
      (AuxNs3839.aux_decl_829 (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))) Hc
      (AuxNs3839.aux_decl_829
        (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).length)
    (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).mult hVc.one_le_mult h_step_30945
  have h0 : aux_sym_4569 0 = Hc.comap (AuxNs3839.aux_decl_829
      (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).toAuxStruct155.isoZero.hom := by
    rw [aux_sym_2752]
    rfl
  have aux_sym_5024 : ∀ tt : ℕ, tt < (AuxNs3839.aux_decl_829
        (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).toAuxStruct155.length →
      aux_sym_4569 (tt + 1) = schemeSheafDef_9
               ((AuxNs3839.aux_decl_829
                 (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).toAuxStruct155.map tt)
               ((AuxNs3839.aux_decl_829
                 (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).toAuxStruct155.center tt) (aux_sym_4569 tt) ∨
        aux_sym_4569 (tt + 1) = (aux_sym_4569 tt).comap
          ((AuxNs3839.aux_decl_829
            (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).toAuxStruct155.map tt) := by
    intro tt h_step_36891
    by_cases hb : bv = true ∧ tt = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (aux_sym_8179 hb1).2.2
    · exact Or.inl (aux_sym_6041 tt h_step_36891 hb)
  have h_step_50443 := AuxStruct155.subset_of_scheme_sheaf_lem_16
    (AuxNs3839.aux_decl_829
      (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).toAuxStruct155 hN Hc aux_sym_4569 h0 aux_sym_5024
    (AuxNs3839.aux_decl_829
      (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep))).length (le_refl _)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have hx2 := mem_of_scheme_sheaf_lem_34 _ _ _ _ (h_step_14298 hx)
  have hmem : x ∈ aux_sym_2398 (AuxNs4161.sheafDef_6
        (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)))
        (AuxNs3509.sheafListDef_2 S s hft [Hc] keep).mult ∩
      (((aux_sym_4569 (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)).length).support) :
        Set ↥((A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)).auxDef_136
          (A 0 (AuxNs3509.sheafListDef_2 S s hft [Hc] keep)).length)) :=
    ⟨hx, h_step_50443 hx2⟩
  rw [h_step_17493] at hmem
  exact hmem

theorem aux_eq_lem_1986 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T) :
    aux_sym_2398
        ((AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).ideal
          (AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).length)
        (AuxNs3509.auxDef_11811 T) = ∅ := by
  obtain ⟨hft, hVc, h_step_10002, aux_sym_1068, heq, hcs⟩ := aux_le_lem_5160 h_step_14244 hinv P hmono A B hspec T h
  have h_step_18366 : (AuxNs3509.auxDef_9862 T h.valid).AuxNs91 := aux_lem_16126 h_step_14244 P T h
  have h_step_55892 := aux_le_lem_4753 h_step_14244 P T h
  have h_step_1475 : AlgebraicGeometry.Smooth
      ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535) :=
    aux_lem_25327 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) h_step_18366
      (auxDef_4966 T h.valid hinv A) (auxDef_4966 T h.valid hinv A).length (le_refl _)
  have h_step_46447 : @AuxNs4589 (AuxNs3509.auxDef_9862 T h.valid).base _
      ((auxDef_4966 T h.valid hinv A).obj (auxDef_4966 T h.valid hinv A).length)
      ((auxDef_4966 T h.valid hinv A).proj (auxDef_4966 T h.valid hinv A).length ≫
        (AuxNs3509.auxDef_9862 T h.valid).aux_sym_535) hft
      ((auxDef_4966 T h.valid hinv A).ideal (auxDef_4966 T h.valid hinv A).length)
      (AuxNs3509.auxDef_9862 T h.valid).mult
      (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)) :=
    of_sheaf_lem_21 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) h_step_18366 h_step_55892
      (AuxNs3509.sheafDef_10 T h.valid) (aux_lem_25670 h_step_14244 P T h)
      (auxDef_4966 T h.valid hinv A) (auxDef_4966 T h.valid hinv A).length (le_refl _)
  have h_step_10895 : ∀ i ≤ (AuxNs3839.aux_decl_829
        (A 0 (auxDef_13031 T h.valid hinv A hft))).toAuxStruct155.length,
      AlgebraicGeometry.IsLocallyNoetherian
        ((AuxNs3839.aux_decl_829
          (A 0 (auxDef_13031 T h.valid hinv A hft))).toAuxStruct155.obj i) := by
    intro i hi
    exact of_sheaf_list_lem_37 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) h_step_18366
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length hVc
      (A 0 (auxDef_13031 T h.valid hinv A hft)) i hi
  have aux_sym_8976 := eq_of_sheaf_lem_20 h_step_14244 P A B hspec
    (AuxNs3509.auxDef_9862 T h.valid) h_step_18366 h_step_18366.one_le_mult h_step_55892
    (auxDef_4966 T h.valid hinv A) hft h_step_1475
    (AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
      (AuxNs3509.sheafDef_10 T h.valid)) h_step_46447
    (AuxNs3509.auxDef_9862 T h.valid).boundary.length hVc h_step_10002 h_step_10895
  rw [heq, ← AuxNs3509.aux_eq_lem_7430 T h.valid]
  refine eq_of_scheme_sheaf_lem_163 (auxDef_4966 T h.valid hinv A)
    (sheafListDef_6 (AuxNs3509.auxDef_9862 T h.valid) (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length
      (A 0 (auxDef_13031 T h.valid hinv A hft)) aux_sym_1068) hinv
    (AuxNs3509.auxDef_9862 T h.valid).mult ?_ ?_
  · rintro i rfl
    refine Eq.trans (hcs (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71.length
      (le_refl _)) ?_
    rw [← AuxNs3509.eq_of_sheaf_list_lem_9 (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length]
    exact aux_sym_8976 _ rfl
  · intro hz i hi
    subst hi
    refine eq_of_scheme_sheaf_lem_136
      (AuxStruct155.auxDef_8343 (A 0 (auxDef_13031 T h.valid hinv A hft)).toAuxStruct71).isoZero
      _ _ ?_
    refine Eq.trans (hcs 0 (Nat.zero_le _)) ?_
    rw [← AuxNs3509.eq_of_sheaf_list_lem_9 (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length]
    exact aux_sym_8976 0 hz.symm

private theorem comap_ne_of_scheme_sheaf_lem_6 {X Y : Scheme.{u}} (f : Y ⟶ X)
    (hf : ∀ x : ↥X, ∃ y : ↥Y, f.base y = x) (J : X.IdealSheafData) (aux_sym_5952 : J ≠ ⊤) :
    J.comap f ≠ ⊤ := by
  intro htop
  refine aux_sym_5952 ((Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 J).2 ?_)
  have h0 : ((J.comap f).support : Set ↥Y) = ∅ :=
    (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 (J.comap f)).1 htop
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨y, hy⟩ := hf x
  have h1 : (1 : ℕ∞) ≤ aux_sym_9990 J (f.base y) := by
    rw [hy]
    exact (iff_of_sheaf_lem_11 J x).2 hx
  have h2 : y ∈ ((J.comap f).support : Set ↥Y) :=
    (iff_of_sheaf_lem_11 (J.comap f) y).1
      (le_trans h1 (comap_le_of_scheme_sheaf_lem_20 f J y))
  rw [h0] at h2
  exact (Set.mem_empty_iff_false y).1 h2

private theorem eq_of_scheme_lem_359 {X Y : Scheme.{u}} (h : X = Y) (x : ↥Y) :
    ∃ y : ↥X, (CategoryTheory.eqToHom h).base y = x := by
  subst h
  refine ⟨x, ?_⟩
  simp

private theorem eq_of_scheme_lem_527 {X Y : Scheme.{u}} (e : X ≅ Y) (x : ↥X) :
    ∃ y : ↥Y, e.inv.base y = x := by
  refine ⟨e.hom.base x, ?_⟩
  exact congrArg (fun f : X ⟶ X => f.base x) e.hom_inv_id

private theorem lt_of_list_lem_6 {α : Type*} {L : List α} {a : α} {M : List α}
    (h : L = a :: M) : 0 < L.length := by
  subst h
  exact Nat.succ_pos _

private theorem lt_of_scheme_sheaf_lem_11 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E)
    (t : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : SchemeSheafListStruct6.{u})
    (hs : ∀ i < s.length, s.center i ≠ ⊤)
    (ht : ∀ i < t.length, t.center i ≠ ⊤) :
    ∀ i < (s.auxDef_279 t hinv).length, (s.auxDef_279 t hinv).center i ≠ ⊤ := by
  intro i hi
  rw [AuxNs3839.aux_lem_27339] at hi
  rw [AuxNs3839.aux_eq_lem_3438]
  rcases lt_trichotomy i s.length with hlt | hmid | hgt
  · rw [AuxNs3839.comap_lem_16 s t hlt]
    exact comap_ne_of_scheme_sheaf_lem_6 _ (eq_of_scheme_lem_359 _) _ (hs i hlt)
  · subst hmid
    rw [AuxNs3839.comap_lem_48 s t]
    refine comap_ne_of_scheme_sheaf_lem_6 _ (eq_of_scheme_lem_359 _) _ ?_
    refine comap_ne_of_scheme_sheaf_lem_6 _ (eq_of_scheme_lem_527 _) _ ?_
    exact ht 0 (by omega)
  · rw [AuxNs3839.comap_lem_20 s t hgt]
    exact comap_ne_of_scheme_sheaf_lem_6 _ (eq_of_scheme_lem_359 _) _ (ht _ (by omega))

theorem aux_lt_lem_603 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (hspec : ∀ j : ℕ, AuxNs6162 P j (A j) B)
    (T : AuxNs6492.{u}) (h : AuxNs2242.AuxNs327 P T) :
    ∀ i < (AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).length,
      (AuxNs3509.auxDef_5696 T h.valid hinv (AuxNs2242.auxDef_658 A T)).center i
        ≠ ⊤ := by
  obtain ⟨hft, hVc, hP, aux_sym_1068, heq, _⟩ :=
    aux_le_lem_5160 h_step_14244 hinv P hmono A B hspec T h
  have hV : (AuxNs3509.auxDef_9862 T h.valid).AuxNs91 := aux_lem_16126 h_step_14244 P T h
  have hO := aux_le_lem_4753 h_step_14244 P T h
  have h_step_39395 : (auxDef_13031 T h.valid hinv A hft).auxDef_7325 :=
    AuxNs1396.of_sheaf_list_lem_13 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) hV
      hV.one_le_mult hO (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length hVc
  have h_step_35767 : (auxDef_13031 T h.valid hinv A hft).auxDef_9185 hVc.fld_2769 :=
    AuxNs1396.of_sheaf_list_lem_41 h_step_14244 (AuxNs3509.auxDef_9862 T h.valid) hV
      hV.one_le_mult hO (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length hVc
  have hb : (auxDef_13031 T h.valid hinv A hft).boundary =
      AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
          (AuxNs3509.sheafDef_10 T h.valid) ::
        ((auxDef_4966 T h.valid hinv A).boundary
          (auxDef_4966 T h.valid hinv A).length).drop
            (AuxNs3509.auxDef_9862 T h.valid).boundary.length :=
    AuxNs3509.eq_of_sheaf_list_lem (AuxNs3509.auxDef_9862 T h.valid)
      (auxDef_4966 T h.valid hinv A) hft
      [AuxNs2495.sheafDef_29 (auxDef_4966 T h.valid hinv A)
        (AuxNs3509.sheafDef_10 T h.valid)]
      (AuxNs3509.auxDef_9862 T h.valid).boundary.length
  have aux_sym_7917 : 0 < (auxDef_13031 T h.valid hinv A hft).boundary.length :=
    lt_of_list_lem_6 hb
  have aux_sym_7077 := (hspec 0).center_nonempty (auxDef_13031 T h.valid hinv A hft) hVc hP h_step_39395 h_step_35767 aux_sym_7917
  have h_step_46701 := aux_lem_10635 h_step_14244 hinv P hmono A B hspec T h
    (AuxNs3509.auxDef_9862 T h.valid).boundary.length (le_refl _)
  rw [heq]
  refine lt_of_scheme_sheaf_lem_11 _ _ _ (And.left (And.right h_step_46701)) ?_
  intro i hi htop
  have hi' : i < (A 0 (auxDef_13031 T h.valid hinv A hft)).length := hi
  exact (aux_sym_7077 i hi').ne_empty
    ((Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 _).1 htop)

end AuxNs1715

end AuxNs6572

end
