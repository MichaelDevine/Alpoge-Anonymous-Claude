import Mathlib
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdeal28
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

structure AuxNs2545 : Prop where
  h_step_23494 :
    ∀ (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.IsLocallyNoetherian P₁]
      (π : P₁ ⟶ P) [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
      (Z : P.IdealSheafData) (E : List P.IdealSheafData),
      AuxNs3933 p Z E → AuxNs5124 π Z →
      ∀ (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ), 1 ≤ μ →
        (∀ x : ↥P, aux_sym_9990 A x ≤ (μ : ℕ∞)) →
        (Z.support : Set ↥P) ⊆ aux_sym_2398 A μ →
        schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π →
        ∀ H : P.IdealSheafData, AuxNs4589 k p A μ H →
          AuxNs4589 k (π ≫ p) A₁ μ (schemeSheafDef_9 π Z H)
  h_step_4648 :
    ∀ {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData), AuxNs5124 π Z →
      ∀ (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData) (μ : ℕ),
        schemeSheafComapDef_21 π Z ^ μ * A₁ = A.comap π →
        (Z.support : Set ↥X) ⊆ aux_sym_2398 A μ →
        aux_sym_2398 A₁ μ ⊆ (⇑π.base) ⁻¹' aux_sym_2398 A μ
  h_step_36805 :
    ∀ T : AuxNs6492.{u}, T.AuxNs91 → ∀ (s : T.AuxNs274) (i : ℕ), i ≤ s.toAuxStruct71.length →
      schemeDef_59 (s.toAuxStruct71.auxDef_136 i) ≤ T.dim
  h_step_53125 :
    ∀ (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91),
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∃ D : AuxNs2495.AuxNs2538 T,
        AuxNs2495.SheafISupStruct T D aux_sym_6589.fld_2769
          (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T)
  h_step_32853 :
    ∀ (k : Type u) [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] (Z H : P.IdealSheafData) (N : List P.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      AuxNs918 p (H :: N) → AuxNs3933 p Z N → H ≤ Z →
      AuxNs3933 p Z (H :: N)
  h_step_16567 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 → ∀ (s : T.AuxNs274) (i : ℕ), i ≤ s.toAuxStruct71.length →
      (T.aux_sym_217 s i).AuxNs91
  aux_le_lem_2157 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (s : T.AuxNs274) (i : ℕ), i ≤ s.toAuxStruct71.length →
        ∀ x : ↥(s.toAuxStruct71.auxDef_136 i), aux_sym_9990 (s.ideal i) x ≤ (T.mult : ℕ∞)
  aux_le_lem_6586 :
    ∀ (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91),
      schemeDef_59 (AuxNs3509.auxDef_9862 T aux_sym_6589).scheme ≤ T.dim
  h_step_42130 :
    ∀ (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91),
      (∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞)) →
      AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
        (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T) →
      (AuxNs3509.auxDef_9862 T aux_sym_6589).AuxNs91
  h_step_28568 :
    ∀ (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91),
      AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
        (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T) →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535],
        AuxNs4589 (AuxNs3509.auxDef_9862 T aux_sym_6589).base
          (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
          (AuxNs3509.auxDef_9862 T aux_sym_6589).ideal (AuxNs3509.auxDef_11811 T)
          (AuxNs3509.sheafDef_10 T aux_sym_6589)
  h_step_37650 :
    ∀ (T : AuxNs6492.{u}) (aux_sym_6589 : T.AuxNs91),
      AuxNs2495.SheafISupStruct T (AuxNs3509.auxDef_8956 T aux_sym_6589) aux_sym_6589.fld_2769
        (AuxNs3509.auxDef_710 T aux_sym_6589) (AuxNs3509.auxDef_11811 T) →
      AuxNs918 (AuxNs3509.auxDef_9862 T aux_sym_6589).aux_sym_535
        [AuxNs3509.sheafDef_10 T aux_sym_6589]
  fld_2868 : AuxStruct39.{u}

theorem AuxNs2545.aux_le_lem_7979 (hf : AuxNs2545.{u}) {S : AuxNs6492.{u}} (aux_sym_6589 : S.AuxNs91)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    schemeDef_59 (s.obj i) ≤ S.dim :=
  hf.h_step_36805 S aux_sym_6589 s.auxDef_2183 i (by simpa using hi)

theorem AuxNs2545.le_of_sheaf_list_lem_5 (hf : AuxNs2545.{u}) {T S : AuxNs6492.{u}} (aux_sym_6589 : S.AuxNs91)
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (hdim : S.dim ≤ T.dim) :
    (AuxNs3509.sheafListDef_2 S s hft extra keep).dim ≤ T.dim :=
  le_trans (hf.aux_le_lem_7979 aux_sym_6589 s s.length le_rfl) hdim

private theorem of_scheme_sheaf_lem_177 {k : Type u} [Field k] {X : Scheme.{u}}
    {p q : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType q] (h : p = q) {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (hH : AuxNs4589 k p A m H) :
    AuxNs4589 k q A m H := by
  subst h
  exact hH

theorem AuxNs2545.of_sheaf_lem_34 (hf : AuxNs2545.{u}) {T : AuxNs6492.{u}}
    (aux_sym_6589 : T.AuxNs91) (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.AuxNs274) (i : ℕ) (hi : i < s.toAuxStruct71.length)
    [AlgebraicGeometry.LocallyOfFiniteType (s.schemeDef_142 i)]
    [AlgebraicGeometry.LocallyOfFiniteType (s.schemeDef_142 (i + 1))]
    (H : (s.toAuxStruct71.auxDef_136 i).IdealSheafData)
    (hH : AuxNs4589 T.base (s.schemeDef_142 i) (s.ideal i) T.mult H) :
    AuxNs4589 T.base (s.schemeDef_142 (i + 1)) (s.ideal (i + 1)) T.mult
      (schemeSheafDef_9 (s.toAuxStruct71.aux_sym_1013 i) (s.toAuxStruct71.center i) H) := by
  have hi' : i ≤ s.toAuxStruct71.length := le_of_lt hi
  have h_step_41242 := hf.h_step_16567 T aux_sym_6589 s i hi'
  have h_step_23081 := hf.h_step_16567 T aux_sym_6589 s (i + 1) hi
  have : CharZero T.base := aux_sym_6589.charZero
  have : AlgebraicGeometry.Smooth (s.schemeDef_142 i) := h_step_41242.smooth
  have hno : AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 (i + 1)) := h_step_23081.aux_lem_606
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toAuxStruct71.auxDef_136 (i + 1)) := inferInstance
  have : AlgebraicGeometry.LocallyOfFiniteType
      (s.toAuxStruct71.aux_sym_1013 i ≫ s.schemeDef_142 i) := by
    rw [← AuxNs4161.aux_eq_lem_1192]
    infer_instance
  have h_step_52795 : AuxNs3933 (s.schemeDef_142 i) (s.toAuxStruct71.center i) (s.boundary i) := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact s.aux_sym_2162 i hi
  have key := hf.h_step_23494 T.base (s.schemeDef_142 i)
    (s.toAuxStruct71.aux_sym_1013 i) (s.toAuxStruct71.center i) (s.boundary i) h_step_52795
    (s.toAuxStruct71.aux_lem_28122 i hi) (s.ideal i) (s.ideal (i + 1)) T.mult
    aux_sym_6589.one_le_mult (hf.aux_le_lem_2157 T aux_sym_6589 h_step_26621 s i hi') (s.fld_1330 i hi)
    (s.fld_2193 i hi) H hH
  exact of_scheme_sheaf_lem_177 (AuxNs4161.aux_eq_lem_1192 s i).symm key

theorem AuxNs2545.of_sheaf_list_lem_38 (hf : AuxNs2545.{u}) {T : AuxNs6492.{u}}
    (s : T.AuxNs274) (i : ℕ) (hi : i < s.toAuxStruct71.length)
    [AlgebraicGeometry.Smooth (s.schemeDef_142 i)]
    (H : (s.toAuxStruct71.auxDef_136 i).IdealSheafData)
    (N : List (s.toAuxStruct71.auxDef_136 i).IdealSheafData)
    (h_step_52795 : AuxNs918 (s.schemeDef_142 i) (H :: N))
    (h_step_45072 : AuxNs3933 (s.schemeDef_142 i) (s.toAuxStruct71.center i) N)
    (h_step_29535 : H ≤ s.toAuxStruct71.center i) :
    AuxNs3933 (s.schemeDef_142 i) (s.toAuxStruct71.center i) (H :: N) := by
  have aux_sym_4595 : AlgebraicGeometry.Smooth
      ((s.toAuxStruct71.center i).subschemeι ≫ s.schemeDef_142 i) := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact s.aux_sym_4760 i hi
  exact hf.h_step_32853 T.base (s.schemeDef_142 i) (s.toAuxStruct71.center i) H N aux_sym_4595 h_step_52795 h_step_45072 h_step_29535

theorem le_of_scheme_sheaf_lem_16 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z J : P.IdealSheafData)
    (aux_sym_5944 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsupp : (Z.support : Set ↥P) ⊆ (J.support : Set ↥P)) :
    J ≤ Z := by
  have hZ' : Scheme.IdealSheafData.vanishingIdeal Z.support = Z :=
    scheme_sheaf_eq_lem_25 p Z aux_sym_5944
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsupp
  have aux_sym_8786 := Scheme.IdealSheafData.gc (X := P) J Z.support
  have h2 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := aux_sym_8786.mp hle
  rw [hZ'] at h2
  exact h2

theorem AuxNs2545.le_of_sheaf_lem_9 (hf : AuxNs2545.{u}) {T : AuxNs6492.{u}}
    (aux_sym_6589 : T.AuxNs91) (s : T.AuxNs274) (i : ℕ) (hi : i < s.toAuxStruct71.length)
    (J : (s.toAuxStruct71.auxDef_136 i).IdealSheafData)
    (hsupp : ((s.toAuxStruct71.center i).support : Set ↥(s.toAuxStruct71.auxDef_136 i))
      ⊆ (J.support : Set ↥(s.toAuxStruct71.auxDef_136 i))) :
    J ≤ s.toAuxStruct71.center i := by
  have : CharZero T.base := aux_sym_6589.charZero
  have aux_sym_4595 : AlgebraicGeometry.Smooth (s.schemeDef_142 i) :=
    (hf.h_step_16567 T aux_sym_6589 s i (le_of_lt hi)).smooth
  have hc : AlgebraicGeometry.Smooth
      ((s.toAuxStruct71.center i).subschemeι ≫ s.schemeDef_142 i) := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact s.aux_sym_4760 i hi
  exact le_of_scheme_sheaf_lem_16 (s.schemeDef_142 i) (s.toAuxStruct71.center i) J hc hsupp

theorem AuxNs2545.aux_lem_8147 (hf : AuxNs2545.{u}) {T : AuxNs6492.{u}}
    (aux_sym_6589 : T.AuxNs91) (s : T.AuxNs274) : sheafDef_4 s := by
  intro i hi
  exact fun J hsupp => hf.le_of_sheaf_lem_9 aux_sym_6589 s i hi J hsupp

theorem AuxNs2545.aux_lem_4316 (hf : AuxNs2545.{u}) {S : AuxNs6492.{u}}
    (aux_sym_6589 : S.AuxNs91) (u : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) :
    sheafDef_4 u.auxDef_2183 :=
  hf.aux_lem_8147 aux_sym_6589 u.auxDef_2183

end AuxNs6572
