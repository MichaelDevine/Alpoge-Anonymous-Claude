import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafDerivationSubset
import Reductions.Scheme.SchemeSheafKaehlerLe
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafKaehler
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListLe4
import Reductions.Scheme.SchemeSheafListEq11
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafListLe
import Reductions.Scheme.SchemeSheafListLe5
import Reductions.Scheme.SchemeSheafComapMem
import Reductions.Scheme.SchemeSheafListEq
import Reductions.Scheme.SchemeSheafList59
import Reductions.Scheme.SchemeSheafComapEq8
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList31
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeSheafListDef_18 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (H : P.IdealSheafData) (N : List P.IdealSheafData),
    AuxNs918 p (H :: N) →
    ∀ Z : H.subscheme.IdealSheafData,
      AuxNs3933 (H.subschemeι ≫ p) Z (N.map (fun D => D.comap H.subschemeι)) →
      AuxNs3933 p (schemeSheafDef_75 H.subschemeι Z) (H :: N)

theorem eq_of_scheme_sheaf_lem_376 {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (r : ℕ) (J : Y.IdealSheafData) :
    schemeSheafDef_58 k p r J = schemeSheafDef_58 k q r J := by
  subst h
  rfl

theorem eq_of_scheme_sheaf_lem_169 {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (P : Y.IdealSheafData) (r : ℕ) (J : Y.IdealSheafData) :
    schemeSheafDef_30 k p P r J = schemeSheafDef_30 k q P r J := by
  subst h
  rfl

theorem comap_eq_of_scheme_sheaf_lem_175 {A B : Scheme.{u}} (e : A ≅ B) (J : A.IdealSheafData) :
    schemeSheafDef_75 e.hom J = J.comap e.inv := by
  rw [AuxNs6572.comap_eq_of_scheme_sheaf_lem_161 e.hom J,
    CategoryTheory.IsIso.Iso.inv_hom]

namespace aux_sym_694

theorem eq_of_sheaf_list_lem_19 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    schemeDef_52 hres hno T j hj I₀ E₀ s hpr 0 = T.aux_sym_535 := by
  have h0 : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.aux_sym_535 = T.aux_sym_535 := by
    rw [AuxStruct155.aux_eq_lem_45]
    exact Category.id_comp T.aux_sym_535
  exact h0

private theorem sheaf_list_eq_of_scheme_lem {X : Scheme.{u}} (E : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap (CategoryTheory.CategoryStruct.id X)) E = E := by
  simp

theorem eq_of_sheaf_list_lem_32 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ 0 = E₀ := by
  rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88]
  show List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (CategoryTheory.CategoryStruct.id T.scheme)) E₀ = E₀
  exact sheaf_list_eq_of_scheme_lem E₀

theorem scheme_eq_of_sheaf_list_lem (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0) = T.boundary.get ⟨j, hj⟩ := by
  rw [aux_lem_17211 hres hno T j hj I₀ E₀ s hpr]
  exact (Scheme.Hom.ker_comp_of_isIso s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι).trans
    (Scheme.IdealSheafData.ker_subschemeι _)

private theorem le_of_sheaf_list_lem_2
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    t ≤ s.length →
      AlgebraicGeometry.IsNoetherian ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t) := by
  induction t with
  | zero =>
      intro _
      exact of_scheme_lem_251 (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.symm
  | succ n ih =>
      intro ht
      have hn : n < s.length := ht
      have : AlgebraicGeometry.IsNoetherian ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj n) :=
        ih (le_of_lt hn)
      have hlen : n < (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).length := by
        rw [eq_of_sheaf_list_lem_15 hres hno T j hj I₀ E₀ s hpr]
        exact hn
      exact of_scheme_sheaf_lem_34 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).fld_1324 n hlen)

theorem of_sheaf_list_lem_12 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (t : ℕ) (ht : t ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t) :=
  le_of_sheaf_list_lem_2 hres hno T j hj I₀ E₀ s hpr t ht

theorem scheme_le_of_sheaf_list_lem (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ≤
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t := by
  have key : Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ≤
      Scheme.Hom.ker ((s.center t).subschemeι ≫
        sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) := by
    apply Scheme.Hom.le_ker_comp
  have h2 := (scheme_eq_of_sheaf_lem
    (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) (s.center t)).symm
  have h3 := (of_sheaf_list_lem_49 hres hno T j hj I₀ E₀ s hpr t).symm
  exact le_of_le_of_eq key (h2.trans h3)

theorem of_sheaf_list_lem_58 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (l : ℕ) :
    sheafDef_30 hres hno T j hj I₀ E₀ s hpr l 0 =
      schemeSheafDef_58 T.base T.aux_sym_535 l I₀ := by
  unfold sheafDef_30
  rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220]
  show (schemeSheafDef_58 T.base T.aux_sym_535 l I₀).comap
      (CategoryTheory.CategoryStruct.id T.scheme) =
    schemeSheafDef_58 T.base T.aux_sym_535 l I₀
  simp

theorem of_sheaf_list_lem_45 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    sheafDef_30 hres hno T j hj I₀ E₀ s hpr 0 t =
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t := by
  rfl

structure AuxNs871 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) : Prop where
  fld_932 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l i).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
  fld_1214 : j < ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).length
  aux_sym_3780 : ∀ [h_step_10335 : AlgebraicGeometry.Smooth
        (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)]
      [h_step_43877 : AlgebraicGeometry.LocallyOfFiniteType
        (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      schemeSheafDef_58 T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) n
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t) ≤
        ⨆ l ≤ n, schemeSheafDef_30 T.base
          (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)) (n - l)
          (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t)
  h_step_26412 :
    List.map (fun D => D.comap (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t))
        (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) = s.boundary t
  fld_1306 : AuxNs918 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t)
  fld_2965 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t)[j]'fld_1214 =
      Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)
  aux_lem_11369 :
    AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)

namespace AuxNs871

theorem sheaf_comap_lt_of_list_lem {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140} {t : ℕ}
    (h_step_10591 : AuxNs871 hres hno T j hj I₀ E₀ s hpr t) :
    ∀ i < t, ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult i).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := h_step_10591.fld_932 0 (Nat.zero_le T.mult) i hi
  refine ⟨B, ?_⟩
  rw [← of_sheaf_list_lem_45 hres hno T j hj I₀ E₀ s hpr i, ← hB, Nat.sub_zero]

theorem comap_eq_of_sheaf_list_lem {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140} {t : ℕ}
    (h_step_10591 : AuxNs871 hres hno T j hj I₀ E₀ s hpr t) (ht : t ≤ s.length) :
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  AuxNs6572.aux_sym_694.comap_of_sheaf_lem_7 hres hno T j hj I₀ E₀ s hpr t ht h_step_10591.sheaf_comap_lt_of_list_lem

private theorem of_scheme_lem_280 {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

theorem subset_of_sheaf_list_lem {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140} {t : ℕ}
    (h_step_10591 : AuxNs871 hres hno T j hj I₀ E₀ s hpr t)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (ht : t < s.length) :
    (↑((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      aux_sym_2398 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t) T.mult := by
  have h_step_51568 : AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    h_step_10591.aux_lem_11369
  have h_step_42653 : AlgebraicGeometry.LocallyOfFiniteType
      (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) := inferInstance
  have h_step_31760 : sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t
      = (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.aux_sym_535 :=
    (Category.assoc _ _ _).symm
  have h_step_48856 : (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.aux_sym_535
      = (s.aux_sym_535 t ≫ auxDef_10328 T j hj I₀ E₀) ≫ T.aux_sym_535 :=
    congrArg (fun f : (AuxNs3839.aux_decl_829 s).obj t ⟶ T.scheme => f ≫ T.aux_sym_535)
      (aux_lem_3307 hres hno T j hj I₀ E₀ s hpr t)
  have h_step_40778 : (s.aux_sym_535 t ≫ auxDef_10328 T j hj I₀ E₀) ≫ T.aux_sym_535 = s.schemeDef_142 t :=
    (Category.assoc _ _ _).trans (AuxNs4161.aux_eq_lem_10800 s t).symm
  have hcomp := h_step_31760.trans (h_step_48856.trans h_step_40778)
  have h_step_30602 : AlgebraicGeometry.Smooth (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
      schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    of_scheme_lem_280 hcomp
      (AuxNs4161.aux_lem_15163 aux_lem_22218 hV s t (le_of_lt ht))
  have hdom := h_step_10591.aux_sym_3780 (T.mult - 1) (by omega)
  have h_step_10417 : ∀ l < T.mult,
      sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact le_of_sheaf_list_lem_3 hres hno T j hj I₀ E₀ s hpr h_step_43223 l hl t
      (le_of_lt ht) h_step_10591.sheaf_comap_lt_of_list_lem (fun i hi => h_step_10591.fld_932 l (le_of_lt hl) i hi)
  intro x hx
  rw [of_sheaf_list_lem_47 hres hno T j hj I₀ E₀ s hpr t] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy1 : y ∈ aux_sym_2398 (s.ideal t) T.mult := by
    have aux_sym_8282 := s.fld_1330 t ht
    exact aux_sym_8282 hy
  have hy2 : y ∈ aux_sym_2398
      (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)) T.mult := by
    rw [h_step_10591.comap_eq_of_sheaf_list_lem (le_of_lt ht)]
    exact hy1
  exact mem_of_sheaf_comap_lem_2 T.base
    (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
    (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) T.mult hm
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t)
    (fun l => sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t) hdom h_step_10417 y hy2

private theorem scheme_eq_lem_88 {S X : Scheme.{u}} (f : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : S ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f :=
  ⟨asIso f.toImage, f.toImage_imageι⟩

private theorem eq_of_scheme_sheaf_lem_382 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (J : A.IdealSheafData) :
    schemeSheafDef_75 g (schemeSheafDef_75 f J) = schemeSheafDef_75 (f ≫ g) J :=
  (Scheme.IdealSheafData.map_comp J f g).symm

private theorem scheme_of_sheaf_list_lem {k : Type u} [Field k] [CharZero k]
    {P S : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ P) [AlgebraicGeometry.IsClosedImmersion ι]
    (q : S ⟶ Spec (CommRingCat.of k)) (hq : ι ≫ p = q)
    (aux_sym_4529 : S.IdealSheafData) (AuxStruct50 : List S.IdealSheafData) (N : List P.IdealSheafData)
    (hN : List.map (fun D : P.IdealSheafData => D.comap ι) N = AuxStruct50)
    (h_step_52795 : AuxNs918 p (Scheme.Hom.ker ι :: N))
    (aux_sym_8976 : AuxNs3933 q aux_sym_4529 AuxStruct50)
    (hlift : schemeSheafListDef_18.{u}) :
    AuxNs3933 p (schemeSheafDef_75 ι aux_sym_4529) (Scheme.Hom.ker ι :: N) := by
  obtain ⟨e, he⟩ := scheme_eq_lem_88 ι
  have hinv : e.inv ≫ ι = (Scheme.Hom.ker ι).subschemeι := by
    have h := congrArg (fun m => e.inv ≫ m) he.symm
    simpa using h
  have hq' : e.inv ≫ q = (Scheme.Hom.ker ι).subschemeι ≫ p := by
    rw [← hq, ← Category.assoc, hinv]
  have hlist : List.map (fun D : S.IdealSheafData => D.comap e.inv) AuxStruct50
      = List.map (fun D : P.IdealSheafData =>
          D.comap (Scheme.Hom.ker ι).subschemeι) N := by
    rw [← hN, List.map_map]
    refine List.map_congr_left ?_
    intro D _
    show (D.comap ι).comap e.inv = D.comap (Scheme.Hom.ker ι).subschemeι
    rw [← hinv]
    simp
  have aux_sym_5944 : AuxNs3933 ((Scheme.Hom.ker ι).subschemeι ≫ p) (aux_sym_4529.comap e.inv)
      (List.map (fun D : P.IdealSheafData =>
        D.comap (Scheme.Hom.ker ι).subschemeι) N) := by
    have h := comap_of_scheme_sheaf_lem_31 q e.symm aux_sym_4529 AuxStruct50 aux_sym_8976
    simp only [Iso.symm_hom] at h
    rw [hq', hlist] at h
    exact h
  have hfin := hlift k P p (Scheme.Hom.ker ι) N h_step_52795 (aux_sym_4529.comap e.inv) aux_sym_5944
  have h_step_5657 : schemeSheafDef_75 (Scheme.Hom.ker ι).subschemeι (aux_sym_4529.comap e.inv)
      = schemeSheafDef_75 ι aux_sym_4529 := by
    rw [← comap_eq_of_scheme_sheaf_lem_175 e aux_sym_4529, eq_of_scheme_sheaf_lem_382 e.hom _ aux_sym_4529, he]
  rwa [h_step_5657] at hfin

theorem scheme_of_sheaf_list_lem_2 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140} {t : ℕ}
    (h_step_10591 : AuxNs871 hres hno T j hj I₀ E₀ s hpr t)
    (hlift : schemeSheafListDef_18.{u}) (ht : t < s.length) :
    AuxNs3933 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ::
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) := by
  have hsmooth : AlgebraicGeometry.Smooth (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) :=
    h_step_10591.aux_lem_11369
  have h_step_35257 : AuxNs918 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ::
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j) := by
    have h1 := of_scheme_sheaf_lem_183 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) j h_step_10591.fld_1214 h_step_10591.fld_1306
    rwa [eq_of_list_lem_90 _ _ h_step_10591.fld_1214, h_step_10591.fld_2965] at h1
  have h_step_31760 : sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t
      = (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.aux_sym_535 :=
    (Category.assoc _ _ _).symm
  have h_step_48856 : (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.aux_sym_535
      = (s.aux_sym_535 t ≫ auxDef_10328 T j hj I₀ E₀) ≫ T.aux_sym_535 :=
    congrArg (fun f : (AuxNs3839.aux_decl_829 s).obj t ⟶ T.scheme => f ≫ T.aux_sym_535)
      (aux_lem_3307 hres hno T j hj I₀ E₀ s hpr t)
  have h_step_40778 : (s.aux_sym_535 t ≫ auxDef_10328 T j hj I₀ E₀) ≫ T.aux_sym_535 = s.schemeDef_142 t :=
    (Category.assoc _ _ _).trans (AuxNs4161.aux_eq_lem_10800 s t).symm
  have hq : sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
      schemeDef_52 hres hno T j hj I₀ E₀ s hpr t = s.schemeDef_142 t :=
    h_step_31760.trans (h_step_48856.trans h_step_40778)
  have aux_sym_8976 : AuxNs3933 (s.schemeDef_142 t) (s.center t) (s.boundary t) := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact s.aux_sym_2162 t ht
  rw [of_sheaf_list_lem_49 hres hno T j hj I₀ E₀ s hpr t]
  exact scheme_of_sheaf_list_lem (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
    (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) (s.schemeDef_142 t) hq (s.center t)
    (s.boundary t) (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t).eraseIdx j)
    h_step_10591.h_step_26412 h_step_35257 aux_sym_8976 hlift

theorem of_sheaf_list_lem_18 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140} {t : ℕ}
    (h_step_10591 : AuxNs871 hres hno T j hj I₀ E₀ s hpr t)
    (hlift : schemeSheafListDef_18.{u}) (ht : t < s.length) :
    AuxNs3933 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) := by
  have hcons := scheme_of_sheaf_list_lem_2 h_step_10591 hlift ht
  refine of_scheme_sheaf_lem_289 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) j h_step_10591.fld_1214 ?_
  rw [eq_of_list_lem_90 _ j h_step_10591.fld_1214, h_step_10591.fld_2965]
  exact hcons

theorem sheaf_comap_exists_of_list_lem
    {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140} {t : ℕ}
    (h_step_10591 : AuxNs871 hres hno T j hj I₀ E₀ s hpr t)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t).comap
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) := by
  rcases hl.lt_or_eq with hlt | h
  · have h_step_17292 : AlgebraicGeometry.Smooth
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.aux_sym_535) := h_step_10591.aux_lem_11369
    have h_step_27135 : AlgebraicGeometry.IsNoetherian
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      of_sheaf_list_lem_12 hres hno T j hj I₀ E₀ s hpr (t + 1) ht
    have aux_sym_5406 := le_of_sheaf_list_lem_3 hres hno T j hj I₀ E₀ s hpr h_step_43223 l hlt t
      (le_of_lt ht) h_step_10591.sheaf_comap_lt_of_list_lem (h_step_10591.fld_932 l hl)
    have hcos := subset_of_scheme_sheaf_lem_9 T.base
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.aux_sym_535)
      (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t) l T.mult hlt aux_sym_5406
    have h_step_26621 := (subset_of_sheaf_list_lem h_step_10591 h_step_43223 hm hV ht).trans hcos
    have hlen : t < (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).length := by
      rw [eq_of_sheaf_list_lem_15 hres hno T j hj I₀ E₀ s hpr]
      exact ht
    exact AuxStruct155.sheaf_comap_eq_of_scheme_lem_5 (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr)
      T.aux_sym_535 (schemeSheafDef_58 T.base T.aux_sym_535 l I₀) (T.mult - l) t hlen
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) (of_sheaf_list_lem_18 h_step_10591 hlift ht) h_step_26621
  · refine ⟨(sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t).comap
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    rw [h, Nat.sub_self, pow_zero, one_mul]

theorem le_of_sheaf_list_lem_6 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} {T : AuxNs6492.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (sheafListComapDef T j hj I₀ E₀).AuxNs274}
    {hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140} {t : ℕ}
    (h_step_10591 : AuxNs871 hres hno T j hj I₀ E₀ s hpr t)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t ≤
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  rcases hl.lt_or_eq with hlt | h
  · have h_step_17292 : AlgebraicGeometry.Smooth
        (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) := h_step_10591.aux_lem_11369
    have aux_sym_5406 := le_of_sheaf_list_lem_3 hres hno T j hj I₀ E₀ s hpr h_step_43223 l hlt t
      (le_of_lt ht) h_step_10591.sheaf_comap_lt_of_list_lem (h_step_10591.fld_932 l hl)
    have hcos := subset_of_scheme_sheaf_lem_9 T.base
      (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t) l T.mult hlt aux_sym_5406
    exact le_of_scheme_sheaf_lem_56 (schemeDef_52 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      (sheafDef_30 hres hno T j hj I₀ E₀ s hpr l t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) (of_sheaf_list_lem_18 h_step_10591 hlift ht)
      (T.mult - l) ((subset_of_sheaf_list_lem h_step_10591 h_step_43223 hm hV ht).trans hcos)
  · rw [h, Nat.sub_self, pow_zero]
    exact le_top

end AuxNs871

private theorem sheaf_list_eq_of_scheme_lem_5 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap f)
        (List.map (fun D : C.IdealSheafData => D.comap g) L)
      = List.map (fun D : C.IdealSheafData => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  refine List.map_congr_left ?_
  intro D _
  simp

theorem of_sheaf_list_lem_11 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (h_step_35869 : AuxNs918 T.aux_sym_535 E₀) (h_step_34832 : j < E₀.length)
    (h_step_29053 : E₀[j]'h_step_34832 = T.boundary[j]'hj)
    (h_step_49925 : (E₀.eraseIdx j).take (T.boundary.length - 1) = E₀.eraseIdx j) :
    AuxNs871 hres hno T j hj I₀ E₀ s hpr 0 := by
  have aux_sym_7917 : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ 0 = E₀ :=
    eq_of_sheaf_list_lem_32 hres hno T j hj I₀ E₀ s hpr
  have aux_sym_4595 : schemeDef_52 hres hno T j hj I₀ E₀ s hpr 0 = T.aux_sym_535 :=
    eq_of_sheaf_list_lem_19 hres hno T j hj I₀ E₀ s hpr
  have : @AlgebraicGeometry.LocallyOfFiniteType
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj 0)
      (Spec (CommRingCat.of T.base)) T.aux_sym_535 :=
    ‹AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535›
  have h_step_30569 : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult 0 = I₀ := by
    rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220]
    show I₀.comap (CategoryTheory.CategoryStruct.id T.scheme) = I₀
    simp
  have h_step_54573 : (sheafListComapDef T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          ((E₀.eraseIdx j).take (T.boundary.length - 1)) := rfl
  have aux_sym_8976 : (sheafListComapDef T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (E₀.eraseIdx j) :=
    h_step_54573.trans (congrArg (List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)) h_step_49925)
  have h_step_33604 : List.map (fun D : (sheafListComapDef T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom) (sheafListComapDef T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
        D.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) (E₀.eraseIdx j) :=
    (congrArg (List.map (fun D : (sheafListComapDef T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom)) aux_sym_8976).trans
      (sheaf_list_eq_of_scheme_lem_5 s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι (E₀.eraseIdx j))
  refine
    { fld_932 := ?_
      fld_1214 := by rw [aux_sym_7917]; exact h_step_34832
      aux_sym_3780 := ?_
      h_step_26412 := ?_
      fld_1306 := ?_
      fld_2965 := ?_
      aux_lem_11369 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro _ _ n _
    have h1 : schemeSheafDef_58 T.base (schemeDef_52 hres hno T j hj I₀ E₀ s hpr 0) n
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult 0)
        = schemeSheafDef_58 T.base T.aux_sym_535 n
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult 0) :=
      eq_of_scheme_sheaf_lem_376 _ _ aux_sym_4595 n _
    have h2 : schemeSheafDef_58 T.base T.aux_sym_535 n
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult 0)
        = schemeSheafDef_58 T.base T.aux_sym_535 n I₀ := by
      rw [h_step_30569]
    have h3 : schemeSheafDef_58 T.base T.aux_sym_535 n I₀
        = sheafDef_30 hres hno T j hj I₀ E₀ s hpr n 0 :=
      (of_sheaf_list_lem_58 hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_iSup₂_of_le n le_rfl ?_
    rw [Nat.sub_self, eq_of_scheme_sheaf_lem_139]
    exact le_of_eq (h1.trans (h2.trans h3))
  · rw [aux_sym_7917, aux_lem_17211 hres hno T j hj I₀ E₀ s hpr,
      AuxNs4161.boundary_zero s]
    exact h_step_33604.symm
  · rw [aux_sym_7917, aux_sym_4595]
    exact h_step_35869
  · rw [scheme_eq_of_sheaf_list_lem hres hno T j hj I₀ E₀ s hpr]
    simp only [aux_sym_7917]
    exact h_step_29053
  · rw [aux_sym_4595]
    exact ‹AlgebraicGeometry.Smooth T.aux_sym_535›

end aux_sym_694

end AuxNs6572

end
