import Mathlib
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafComapEq16
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafList51
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.Scheme.SchemeSheafListEq3
import Reductions.Scheme.SchemeSheafComapEq13
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafRingHomLe
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListEq17
import Reductions.Scheme.SchemeSheafList30
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace SchemeSheafNs19

private theorem apply_congr {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (x : ↥A) : f x = g x := by
  subst h; rfl

private theorem mem_of_scheme_sheaf_lem_26 {A : Scheme.{u}} {M : A.IdealSheafData} {x y : ↥A} (h : x = y)
    (hx : y ∈ M.support) : x ∈ M.support := by
  subst h; exact hx

private theorem eq_of_scheme_lem_208 {W : Scheme.{u}} (n : AuxNs6572.AuxStruct155 W) (w : ↥W) :
    (n.proj 0) (n.isoZero.inv w) = w := by
  have h1 := apply_congr (AuxNs6572.AuxStruct155.aux_eq_lem_45 n) (n.isoZero.inv w)
  exact h1.trans (Scheme.inv_hom_apply n.isoZero w)

private theorem of_scheme_sheaf_lem_32 {A : Scheme.{u}} {M : A.IdealSheafData} (h : M = ⊤)
    (x : ↥A) : x ∉ M.support := by
  have h2 : (↑M.support : Set ↥A) = ∅ :=
    (AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 M).mp h
  intro hx
  have hx' : x ∈ (↑M.support : Set ↥A) := hx
  rw [h2] at hx'
  exact hx'

private theorem of_scheme_sheaf_lem_214 {X' Y W Z : Scheme.{u}} (q : X' ⟶ Y) (pr : W ⟶ Y)
    (M : W.IdealSheafData)
    (aux_sym_4376 : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ pr) z)
    (hz : g z ∈ M.support) : False :=
  aux_sym_4376 (g z) hz x hx

private theorem of_scheme_sheaf_lem_308 {X' Y W Z Z' : Scheme.{u}} (q : X' ⟶ Y)
    (pr : W ⟶ Y) (M : W.IdealSheafData)
    (aux_sym_4376 : ∀ y : ↥W, y ∈ M.support → ∀ x : ↥X', q x ≠ pr y)
    (g : Z ⟶ Z') (h : Z' ⟶ W) (z : ↥Z) (x : ↥X') (hx : q x = (g ≫ (h ≫ pr)) z)
    (hz : h (g z) ∈ M.support) : False :=
  aux_sym_4376 (h (g z)) hz x hx

theorem nonempty_of_scheme_comap_lem
    (P : ℕ → Prop) (h_step_927 : ℕ → AuxNs588.{u}) (h_step_37487 : AuxNs588.{u}) (j₁ : ℕ)
    (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (s' : AuxNs3839 (AuxNs3921.schemeComapDef S q).aux_sym_535
      (AuxNs3921.schemeComapDef S q).ideal (AuxNs3921.schemeComapDef S q).mult
      (AuxNs3921.schemeComapDef S q).boundary)
    (D : AuxNs4672 q s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_14244 : AuxNs2545.{u}) (hspec : AuxNs6162 P j₁ (h_step_927 j₁) h_step_37487)
    (hV : S.AuxNs91) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (AuxNs3509.sheafListDef_2 S s hft [] 0).dim)
    (hVc : (AuxNs3509.sheafListDef_2 S s hft [] 0).AuxNs91)
    (hj : j₁ < (s.boundary s.length).length)
    (h_step_55447 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.auxDef_109 = ⊤)
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (hdim : (AuxNs3509.sheafListDef_2 S s hft [] 0).dim ≤ T.dim) :
    Nonempty (AuxNs4672 q s'.auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T (fun S' _ i => h_step_927 i S') S s [] 0
        j₁).auxDef_2183.toAuxStruct71) := by
  classical
  set h_step_41203 := (s.boundary s.length).get ⟨j₁, hj⟩ with h_step_3244
  have h_step_51265 : s.auxDef_2183.aux_sym_535 s.auxDef_2183.length = s.toAuxStruct155.proj s.length :=
    AuxNs6572.AuxStruct155.aux_eq_lem_9420 s.toAuxStruct155 s.length
  have aux_sym_4376 : ∀ y : ↥(s.obj s.length), y ∈ h_step_41203.support →
      ∀ x'' : ↥X', q x'' ≠ (s.toAuxStruct155.proj s.length) y := by
    intro y hy x'' hxy
    have hpb := D.aux_lem_13384
    have hcomm : (s.auxDef_2183.aux_sym_535 s.auxDef_2183.length) y = q x'' :=
      (apply_congr h_step_51265 y).trans hxy.symm
    obtain ⟨w, hw1, -⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback y x'' hcomm
    have h3 := apply_congr hpb.isoPullback_inv_fst w
    have h1 : D.auxDef_109 (hpb.isoPullback.inv w) = y := h3.trans hw1
    have h4 : (hpb.isoPullback.inv w) ∈ (h_step_41203.comap D.auxDef_109).support :=
      Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr (mem_of_scheme_sheaf_lem_26 h1 hy)
    exact of_scheme_sheaf_lem_32 h_step_55447 _ h4
  have hb : (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0).boundary = s.boundary s.length := by
    rw [AuxNs6572.AuxNs3509.eq_of_sheaf_list_lem]
    simp
  have hj' : j₁ < (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0).boundary.length := by
    rw [hb]; exact hj
  have h_step_29053 : (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0).boundary.get ⟨j₁, hj'⟩ = h_step_41203 := by
    rw [h_step_3244]
    have hgen : ∀ (L L' : List (s.obj s.length).IdealSheafData), L = L' →
        ∀ (h1 : j₁ < L.length) (h2 : j₁ < L'.length), L.get ⟨j₁, h1⟩ = L'.get ⟨j₁, h2⟩ := by
      rintro L L' rfl h1 h2
      rfl
    exact hgen _ _ hb hj' hj
  have h_step_39395 := AuxNs6572.AuxNs1396.of_sheaf_list_lem_13 h_step_14244 S hV hm hO s hft [] 0 hVc
  have h_step_35767 := AuxNs6572.AuxNs1396.of_sheaf_list_lem_41 h_step_14244 S hV hm hO s hft [] 0 hVc
  obtain ⟨aux_sym_4569, aux_sym_1749, -, hD0, aux_sym_4296, h_step_45816, h_step_3848, -, -⟩ :=
    hspec.shape (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0) hVc hP h_step_39395 h_step_35767 hj'
  have aux_sym_2454 : ∀ r : ℕ,
      r ≤ (h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).length →
      ∀ z : ↥((h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).auxDef_136 r),
        z ∈ (aux_sym_4569 r).support →
        ((h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).aux_sym_535 r) z
          ∈ h_step_41203.support := by
    intro r
    induction r with
    | zero =>
      intro _ z hz
      rw [hD0, h_step_29053] at hz
      exact mem_of_scheme_sheaf_lem_26 (apply_congr (AuxNs6572.AuxStruct71.aux_eq_lem_621 _) z)
        (Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hz)
    | succ r ih =>
      intro hr z hz
      have h_step_32803 : r < (h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).length := hr
      have hmem : ((h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).aux_sym_1013 r) z
          ∈ (aux_sym_4569 r).support := by
        by_cases hc : aux_sym_1749 = true ∧ r = 0
        · obtain ⟨hb1, hb2⟩ := hc
          subst hb2
          obtain ⟨-, -, hD1⟩ := h_step_45816 hb1
          have hz' : z ∈ (aux_sym_4569 1).support := hz
          rw [hD1] at hz'
          exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hz'
        · rw [h_step_3848 r h_step_32803 hc] at hz
          exact AuxNs6572.subset_of_scheme_sheaf_lem_28 _ _ _ hz
      have hnext := ih (le_of_lt h_step_32803) _ hmem
      exact mem_of_scheme_sheaf_lem_26 (apply_congr (AuxNs6572.AuxStruct71.aux_eq_lem_14680 _ r) z) hnext
  have h_step_53513 : ∀ nn : AuxNs6572.AuxStruct155 (s.obj s.length),
      nn = AuxNs6572.AuxStruct155.auxDef_8343
        (h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).toAuxStruct71 →
      ∀ (r : ℕ) (z : ↥(nn.obj r)), z ∈ (nn.center r).support → r < nn.length →
        (nn.proj r) z ∈ h_step_41203.support := by
    rintro nn rfl r z hz hr
    have hr' : r < (h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).length := hr
    have hz2 : z ∈ ((h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).center r).support :=
      hz
    have hmem := aux_sym_2454 r (le_of_lt hr') z (aux_sym_4296 r hr' hz2)
    exact mem_of_scheme_sheaf_lem_26 (apply_congr (AuxNs6572.AuxStruct155.aux_eq_lem_5169
      (h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).toAuxStruct71 r) z) hmem
  have c : AuxNs6572.AuxNs4672 q s'.auxDef_203 s.auxDef_203 := by
    rw [← AuxNs6572.AuxNs3839.aux_eq_lem_1731 s,
        ← AuxNs6572.AuxNs3839.aux_eq_lem_1731 s']
    exact D
  have hcd : ∀ (tt : AuxNs6572.AuxNs3839 (s.proj s.length ≫ S.aux_sym_535)
      (s.ideal s.length) S.mult (s.boundary s.length)),
      (s.auxDef_279 tt hinv).auxDef_203 = (s.toAuxStruct155.auxDef_279 tt.toAuxStruct155).auxDef_203 := fun tt =>
    congrArg AuxNs6572.AuxStruct155.auxDef_203
      ((AuxNs6572.AuxNs3839.aux_eq_lem_3438 s tt hinv).trans rfl)
  have main : ∀ (tt : AuxNs6572.AuxNs3839 (s.proj s.length ≫ S.aux_sym_535)
        (s.ideal s.length) S.mult (s.boundary s.length)),
      tt.toAuxStruct155 = AuxNs6572.AuxStruct155.auxDef_8343
        (h_step_927 j₁ (AuxNs6572.AuxNs3509.sheafListDef_2 S s hft [] 0)).toAuxStruct71 →
      Nonempty (AuxNs6572.AuxNs4672 q s'.auxDef_2183.toAuxStruct71
        (s.auxDef_279 tt hinv).auxDef_2183.toAuxStruct71) := by
    intro tt h_step_36891
    have aux_sym_7077 := h_step_53513 tt.toAuxStruct155 h_step_36891
    rw [AuxNs6572.AuxNs3839.aux_eq_lem_1731 s',
        AuxNs6572.AuxNs3839.aux_eq_lem_1731 (s.auxDef_279 tt hinv), hcd tt]
    refine AuxNs6572.AuxNs4672.nonempty_of_scheme_lem_5 q s'.toAuxStruct155 s.toAuxStruct155
      tt.toAuxStruct155 c ?_
    intro i hi1 aux_sym_3241 z hz x'' hx
    rcases eq_or_lt_of_le hi1 with he | hlt
    · subst he
      rw [AuxNs6572.AuxStruct155.comap_lem_33] at hz
      rw [AuxNs6572.AuxStruct155.aux_eq_lem_1094 _ _ (le_refl _)] at hx
      have aux_sym_10234 := Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hz
      have hz2 := Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp aux_sym_10234
      have hy := aux_sym_7077 0 _ hz2 (by omega)
      exact of_scheme_sheaf_lem_214 q (s.toAuxStruct155.proj s.length) h_step_41203 aux_sym_4376 _ z x'' hx
        (mem_of_scheme_sheaf_lem_26 (eq_of_scheme_lem_208 _ _).symm hy)
    · rw [AuxNs6572.AuxStruct155.comap_lem_29 _ _ hlt] at hz
      rw [AuxNs6572.AuxStruct155.aux_lem_6845 _ _ hlt] at hx
      have aux_sym_10234 := Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hz
      have hy := aux_sym_7077 (i - s.toAuxStruct155.length) _ aux_sym_10234 (by omega)
      exact of_scheme_sheaf_lem_308 q (s.toAuxStruct155.proj s.length) h_step_41203 aux_sym_4376 _
        (tt.toAuxStruct155.proj (i - s.toAuxStruct155.length)) z x'' hx hy
  obtain ⟨aux_sym_1068, heq, -⟩ := AuxNs6572.AuxNs1396.of_sheaf_lem_4 h_step_14244 hinv T P h_step_927 h_step_37487 j₁ hspec
      (fun S' _ i => h_step_927 i S') (fun _ _ _ => rfl) S hV hm hO s [] 0 hft hdim hP hVc
      (by simpa using hj) (fun aux_sym_2727 h_step_14152 => AuxNs6572.SchemeSheafNs17.aux_eq_lem_2588 S s aux_sym_2727 h_step_14152)
  rw [heq]
  exact main _ (AuxNs6572.AuxStruct155.aux_eq_lem_12917 _ _ _ _ _ _)

def schemeComapDef_10
    (P : ℕ → Prop) (h_step_927 : ℕ → AuxNs588.{u}) (h_step_37487 : AuxNs588.{u}) (j₁ : ℕ)
    (S : AuxNs6492.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (s' : AuxNs3839 (AuxNs3921.schemeComapDef S q).aux_sym_535
      (AuxNs3921.schemeComapDef S q).ideal (AuxNs3921.schemeComapDef S q).mult
      (AuxNs3921.schemeComapDef S q).boundary)
    (D : AuxNs4672 q s'.auxDef_2183.toAuxStruct71 s.auxDef_2183.toAuxStruct71)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (h_step_14244 : AuxNs2545.{u}) (hspec : AuxNs6162 P j₁ (h_step_927 j₁) h_step_37487)
    (hV : S.AuxNs91) (hm : 1 ≤ S.mult)
    (hO : ∀ x : S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (hP : P (AuxNs3509.sheafListDef_2 S s hft [] 0).dim)
    (hVc : (AuxNs3509.sheafListDef_2 S s hft [] 0).AuxNs91)
    (hj : j₁ < (s.boundary s.length).length)
    (h_step_55447 : ((s.boundary s.length).get ⟨j₁, hj⟩).comap D.auxDef_109 = ⊤)
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (hdim : (AuxNs3509.sheafListDef_2 S s hft [] 0).dim ≤ T.dim) :
    AuxNs4672 q s'.auxDef_2183.toAuxStruct71
      (AuxNs2495.sheafDef_19 hinv T (fun S' _ i => h_step_927 i S') S s [] 0
        j₁).auxDef_2183.toAuxStruct71 :=
  (nonempty_of_scheme_comap_lem P h_step_927 h_step_37487 j₁ S q s s' D hft h_step_14244 hspec hV hm hO hP hVc hj h_step_55447
    hinv T hdim).some

end SchemeSheafNs19

end AuxNs6572

end
