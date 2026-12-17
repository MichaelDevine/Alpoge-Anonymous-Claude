import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq11
import Reductions.Scheme.SchemeSheafList32
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafListEq
import Reductions.Scheme.SchemeSheafListEq24
import Reductions.Scheme.SchemeSheafList15
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

private theorem eq_of_scheme_sheaf_lem_93 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : AuxStruct155 X) (h : d.AuxNs5738 p I m E) (n : ℕ) :
    ((d.schemeSheafListDef_44 p I m E h).auxDef_2183).aux_sym_535 n = d.proj n :=
  AuxStruct155.aux_eq_lem_9420 d n

private theorem of_scheme_lem_126 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (d : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i < d.length, ∀ W ∈ irreducibleComponents ↥(d.obj i), ¬W ⊆ ↑(d.center i).support)
    (n : ℕ) :
    schemeDef_104 ι d hres hno aux_sym_4296 n ≫ (schemeDef_43 ι d hres hno aux_sym_4296).proj n =
      d.proj n ≫ ι := by
  induction n with
  | zero =>
    have hiso : (schemeDef_43 ι d hres hno aux_sym_4296).isoZero.hom = 𝟙 X :=
      congrArg (fun e => Iso.hom e) (eq_of_scheme_lem_290 ι d hres hno aux_sym_4296)
    rw [AuxStruct155.aux_eq_lem_45, AuxStruct155.aux_eq_lem_45, eq_of_scheme_lem_436, hiso]
    exact Category.comp_id _
  | succ m ih =>
    rw [AuxStruct155.aux_sym_4439, AuxStruct155.aux_sym_4439, ← Category.assoc,
      of_scheme_lem_102 ι d hres hno aux_sym_4296 m, Category.assoc, ih, ← Category.assoc]

theorem of_sheaf_list_lem_25
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t =
      (AuxNs3839.aux_decl_829 s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := of_scheme_lem_126 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr t
  have hconv : (AuxNs3839.aux_decl_829 s).proj t
      = (AuxNs3839.aux_decl_829 s).toAuxStruct155.proj t :=
    AuxNs3839.eq_of_scheme_sheaf_lem_25 (AuxNs3839.aux_decl_829 s) t
  rw [hconv]
  exact h

theorem aux_lem_25633 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    AuxNs4161.schemeDef_142 s t =
      sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr t ≫
        AuxNs4161.schemeDef_142 (auxDef_6590 hres hno T j hj s hpr aux_sym_1068) t := by
  have aux_sym_10106 := of_sheaf_list_lem_25 hres hno T j hj
    (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr t
  rw [AuxNs3839.aux_eq_lem_16395] at aux_sym_10106
  have hB : (auxDef_6590 hres hno T j hj s hpr aux_sym_1068).aux_sym_535 t =
      (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).proj t :=
    eq_of_scheme_sheaf_lem_93 _ aux_sym_1068 t
  have h_step_9727 : AuxNs4161.schemeDef_142 (auxDef_6590 hres hno T j hj s hpr aux_sym_1068) t =
      (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).proj t ≫ T.aux_sym_535 := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact congrArg (fun f => f ≫ T.aux_sym_535) hB
  have e1 : sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr t ≫
        ((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).proj t ≫ T.aux_sym_535)
      = (sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr t ≫
          (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).proj t) ≫
            T.aux_sym_535 := (Category.assoc _ _ _).symm
  have e2 : (sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr t ≫
          (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).proj t) ≫ T.aux_sym_535
      = (s.aux_sym_535 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.aux_sym_535 :=
    congrArg (fun f => f ≫ T.aux_sym_535) aux_sym_10106
  have aux_sym_7858 : (s.aux_sym_535 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.aux_sym_535
      = s.aux_sym_535 t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) :=
    Category.assoc _ _ _
  rw [h_step_9727, AuxNs4161.aux_eq_lem_10800]
  exact ((e1.trans e2).trans aux_sym_7858).symm

theorem aux_lem_5408 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    AuxNs4161.schemeDef_142 s t =
      sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t ≫
        AuxNs4161.schemeDef_142 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) (t + 1) := by
  have aux_sym_10106 := of_sheaf_list_lem_25 hres hno T j hj
    (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t
  rw [AuxNs3839.aux_eq_lem_16395] at aux_sym_10106
  have hA : (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).aux_sym_535 (t + 1) =
      (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj)
          (sheafListComapDef_6 T j hj) s hpr)).proj (t + 1) :=
    eq_of_scheme_sheaf_lem_93 _ aux_sym_1068 (t + 1)
  have hB : (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).aux_sym_535 (t + 1) =
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj t :=
    hA.trans (AuxStruct155.eq_of_scheme_sheaf_lem_250 (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr) t)
  have h_step_9727 : AuxNs4161.schemeDef_142 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) (t + 1) =
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj t ≫
        T.aux_sym_535 := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact congrArg (fun f => f ≫ T.aux_sym_535) hB
  have e1 : sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t ≫
        ((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj t ≫
          T.aux_sym_535)
      = (sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t ≫
          (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj t) ≫
            T.aux_sym_535 := (Category.assoc _ _ _).symm
  have e2 : (sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t ≫
          (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).proj t) ≫
            T.aux_sym_535
      = (s.aux_sym_535 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.aux_sym_535 :=
    congrArg (fun f => f ≫ T.aux_sym_535) aux_sym_10106
  have aux_sym_7858 : (s.aux_sym_535 t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.aux_sym_535
      = s.aux_sym_535 t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) :=
    Category.assoc _ _ _
  rw [h_step_9727, AuxNs4161.aux_eq_lem_10800]
  exact ((e1.trans e2).trans aux_sym_7858).symm

private def schemeSheafListDef_6 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) : Set ↥Y :=
  ⋃ i : Fin L.length, ⋃ (_ : (i : ℕ) ≠ j), ((L.get i).support : Set ↥Y)

private theorem subset_of_scheme_sheaf_lem {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j i : ℕ)
    (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ schemeSheafListDef_6 L j := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, Set.mem_iUnion.2 ⟨hij, hx⟩⟩

private theorem lt_of_scheme_sheaf_lem_4 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ)
    {x : ↥Y} (hx : x ∈ schemeSheafListDef_6 L j) :
    ∃ i : ℕ, ∃ h : i < L.length, i ≠ j ∧ x ∈ ((L[i].support : Set ↥Y)) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨h1, h2⟩ := Set.mem_iUnion.1 hi
  exact ⟨i.1, i.2, h1, h2⟩

private theorem i_union_lem_2 {α : Type u} [TopologicalSpace α] {p : Prop} {A : Set α}
    (h : IsClosed A) : IsClosed (⋃ _ : p, A) :=
  isClosed_iUnion_of_finite fun _ => h

private theorem of_scheme_sheaf_lem_28 {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) :
    IsClosed (schemeSheafListDef_6 L j) := by
  refine isClosed_iUnion_of_finite ?_
  intro i
  exact i_union_lem_2 ((L.get i).support).2

private theorem eq_of_scheme_lem_235 {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A ⟶ D) (g' : D ⟶ C) (e : f ≫ g = f' ≫ g') (x : ↥A) : ⇑g (⇑f x) = ⇑g' (⇑f' x) :=
  congrArg (fun m : A ⟶ C => ⇑m x) e

private theorem iff_of_scheme_sheaf_lem_19 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : AuxNs4161 p I m E) (t : ℕ) (x : ↥(s.auxDef_136 t)) :
    x ∈ AuxNs4161.iUnionDef_4 s t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.auxDef_136 t))) := by
  constructor
  · intro hx
    unfold AuxNs4161.iUnionDef_4 at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    unfold AuxNs4161.iUnionDef_4
    exact Set.mem_iUnion₂.2 ⟨D, hD, hxD⟩

private theorem eq_of_scheme_sheaf_lem_367 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : AuxNs4161 p I m E) (j t : ℕ) :
    AuxNs4161.iUnionDef_6 S j t = schemeSheafListDef_6 (S.boundary t) j := rfl

private theorem subset_of_scheme_sheaf_lem_5 {Y : Scheme.{u}} (L M : List Y.IdealSheafData)
    (j i : ℕ) (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ schemeSheafListDef_6 (L ++ M) j := by
  have h1 : i < (L ++ M).length := by
    rw [List.length_append]
    omega
  have h2 := subset_of_scheme_sheaf_lem (L ++ M) j i h1 hij
  rwa [List.getElem_append_left hi] at h2

private theorem subset_of_scheme_sheaf_lem_26 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (e : Y.IdealSheafData) (j : ℕ) (hj : j < L.length) :
    ((e.support : Set ↥Y)) ⊆ schemeSheafListDef_6 (L ++ [e]) j := by
  have h1 : L.length < (L ++ [e]).length := by
    rw [List.length_append]
    simp
  have h2 := subset_of_scheme_sheaf_lem (L ++ [e]) j L.length h1 (by omega)
  have h3 : (L ++ [e])[L.length]'h1 = e := by simp
  rwa [h3] at h2

private theorem eq_of_sheaf_list_lem_16 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
  eq_of_scheme_lem_290 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr

private theorem of_sheaf_list_lem_19 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0 ≫
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := of_sheaf_list_lem_25 hres hno T j hj I₀ E₀ s hpr 0
  rw [AuxNs3839.aux_eq_lem_16395, AuxNs4161.aux_eq_lem_621,
    AuxStruct155.aux_eq_lem_45] at h
  exact h

private theorem comap_eq_of_sheaf_list_lem_4 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
  have := h_step_45289 hres hno T j hj I₀ E₀ s hpr t
  rw [of_sheaf_list_lem_49]
  exact comap_eq_of_scheme_sheaf_lem_69 (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) (s.center t)

private theorem of_sheaf_list_lem_2 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
        ((((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).support : Set _)) =
      (((s.center t).support : Set ↥(s.auxDef_136 t))) := by
  ext x
  have h : x ∈ (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)).support ↔
      ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) x ∈
        ((((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t).support) : Set _) :=
    Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..
  rw [comap_eq_of_sheaf_list_lem_4] at h
  exact h.symm

private theorem aux_lem_9908 (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    AlgebraicGeometry.IsNoetherian (T.boundary.get ⟨j, hj⟩).subscheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType (T.boundary.get ⟨j, hj⟩).subschemeι :=
    inferInstance
  have : AlgebraicGeometry.QuasiCompact (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
  exact of_scheme_lem_429 (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem of_sheaf_list_lem_28 (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsNoetherian (s.auxDef_136 i) :=
  @of_scheme_lem_512 _ s.toAuxStruct71 (aux_lem_9908 T j hj) i hi

private theorem le_of_sheaf_list_lem_4 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (h_step_34832 : j < E₀.length) :
    ∀ t, t ≤ s.length →
      AuxNs4161.iUnionDef_4 s t ⊆
        ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
          schemeSheafListDef_6 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ t) j := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      obtain ⟨D, hD, hxD⟩ := (iff_of_scheme_sheaf_lem_19 s 0 x).1 hx
      rw [AuxNs4161.boundary_zero] at hD
      obtain ⟨D₀, h_step_19176, rfl⟩ := List.mem_map.1 hD
      have h_step_9065 : D₀ ∈ List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)) := h_step_19176
      obtain ⟨D₁, h_step_41229, rfl⟩ := List.mem_map.1 h_step_9065
      have h_step_9364 : D₁ ∈ E₀.eraseIdx j := List.mem_of_mem_take h_step_41229
      obtain ⟨i, hi, hij, h_step_29053⟩ := List.mem_eraseIdx_iff_getElem.1 h_step_9364
      subst h_step_29053
      have hlen0 : i < ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ 0).length := by
        rw [AuxStruct155.eq_of_scheme_sheaf_lem_80]
        omega
      have h_step_25174 : ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ 0)[i]'hlen0
          = (E₀[i]'hi).comap (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.hom := by
        simp [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88]
      have h_step_55783 : x ∈ ((((E₀[i]'hi).comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
          s.isoZero.hom).support : Set _) := hxD
      have h_step_35617 := Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp h_step_55783
      have h_step_8116 := Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp h_step_35617
      have h_step_2030 := eq_of_scheme_lem_235 (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0)
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.hom s.isoZero.hom
        (T.boundary.get ⟨j, hj⟩).subschemeι
        (of_sheaf_list_lem_19 hres hno T j hj I₀ E₀ s hpr) x
      have h_step_48092 : ⇑(sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).isoZero.hom
          (⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0) x) ∈ (E₀[i]'hi).support := by
        rw [h_step_2030]
        exact h_step_8116
      show ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr 0) x ∈
        schemeSheafListDef_6 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ 0) j
      refine subset_of_scheme_sheaf_lem _ j i hlen0 hij ?_
      rw [h_step_25174]
      exact Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr h_step_48092
  | succ n ih =>
      intro ht x hx
      have hn : n < s.length := ht
      have ihn := ih (Nat.le_of_lt hn)
      have : AlgebraicGeometry.IsNoetherian (s.auxDef_136 (n + 1)) :=
        of_sheaf_list_lem_28 T j hj I₀ E₀ s (n + 1) hn
      have : AlgebraicGeometry.IsNoetherian
          ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (n + 1)) :=
        of_sheaf_list_lem_12 hres hno T j hj I₀ E₀ s hpr (n + 1) hn
      have h_step_51265 : ∀ y : ↥(s.auxDef_136 (n + 1)),
          ⇑((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map n)
              (⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (n + 1)) y)
            = ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.aux_sym_1013 n) y) := by
        intro y
        exact eq_of_scheme_lem_235 _ _ _ _
          (aux_lem_6069 hres hno T j hj I₀ E₀ s hpr n) y
      have h_step_12407 := of_sheaf_list_lem_2 hres hno T j hj I₀ E₀ s hpr n
      obtain ⟨D, hD, hxD⟩ := (iff_of_scheme_sheaf_lem_19 s (n + 1) x).1 hx
      rw [AuxNs4161.fld_44 s n hn] at hD
      rcases List.mem_append.1 hD with hD' | hD'
      · obtain ⟨D₀, h_step_19176, rfl⟩ := List.mem_map.1 hD'
        have h_step_36440 : IsClosed (⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (n + 1)) ⁻¹'
            schemeSheafListDef_6 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (n + 1)) j) :=
          (of_scheme_sheaf_lem_28 _ _).preimage
            (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (n + 1)).continuous
        rw [comap_of_scheme_sheaf_lem_16 (s.aux_sym_1013 n) (s.center n) D₀] at hxD
        refine h_step_36440.closure_subset_iff.2 ?_ hxD
        intro y hy
        have hy1 : ⇑(s.aux_sym_1013 n) y ∈ (D₀.support : Set _) :=
          (Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).1 hy.1
        have hy2 : ⇑(s.aux_sym_1013 n) y ∉ (((s.center n).support) : Set _) := fun hcon =>
          hy.2 ((Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).2 hcon)
        have h_step_31785 := ihn ((iff_of_scheme_sheaf_lem_19 s n _).2 ⟨D₀, h_step_19176, hy1⟩)
        have h_step_11902 : ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.aux_sym_1013 n) y)
            ∈ schemeSheafListDef_6 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ n) j := h_step_31785
        obtain ⟨i, hi, hij, hmem⟩ :=
          lt_of_scheme_sheaf_lem_4 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ n) j h_step_11902
        have h_step_5064 : ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.aux_sym_1013 n) y)
            ∉ ((((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n).support : Set _)) := by
          intro hcon
          exact hy2 ((Set.ext_iff.1 h_step_12407 (⇑(s.aux_sym_1013 n) y)).1 hcon)
        have aux_sym_5024 : ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
            ((schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map n)
                ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n)
                (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ n)[i]'hi)).support : Set _) := by
          rw [comap_of_scheme_sheaf_lem_16]
          refine subset_closure ?_
          refine ⟨?_, ?_⟩
          · refine (Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).2 ?_
            rw [h_step_51265 y]
            exact hmem
          · intro hcon
            have h_step_30065 := (Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).1 hcon
            rw [h_step_51265 y] at h_step_30065
            exact h_step_5064 h_step_30065
        have hlen : i < (List.map
            (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map n)
              ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n))
            ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ n)).length := by
          rw [List.length_map]
          exact hi
        have hentry : (List.map
              (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map n)
                ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n))
              ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ n))[i]'hlen
            = schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map n)
                ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n)
                (((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ n)[i]'hi) := by
          simp
        have hfin := subset_of_scheme_sheaf_lem_5
          (List.map (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map n)
            ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n))
            ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ n))
          [schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map n)
            ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n)] j i hlen hij
        rw [hentry] at hfin
        show ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
          schemeSheafListDef_6 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (n + 1)) j
        rw [AuxStruct155.of_scheme_sheaf_lem_39]
        exact hfin aux_sym_5024
      · have h_step_41706 : D = schemeSheafComapDef_21 (s.aux_sym_1013 n) (s.center n) := by
          simpa using hD'
        subst h_step_41706
        rw [comap_eq_of_scheme_sheaf_lem_77] at hxD
        have h_step_36541 : ⇑(s.aux_sym_1013 n) x ∈ (((s.center n).support) : Set _) :=
          (Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).1 hxD
        have h_step_55806 : j < (List.map
            (schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map n)
              ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n))
            ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ n)).length := by
          rw [List.length_map, AuxStruct155.eq_of_scheme_sheaf_lem_80]
          omega
        have hmem : ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
            ((schemeSheafComapDef_21 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map n)
              ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n)).support : Set _) := by
          rw [comap_eq_of_scheme_sheaf_lem_77]
          refine (Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).2 ?_
          rw [h_step_51265 x]
          exact (Set.ext_iff.1 h_step_12407 (⇑(s.aux_sym_1013 n) x)).2 h_step_36541
        show ⇑(sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
          schemeSheafListDef_6 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).aux_sym_5934 E₀ (n + 1)) j
        rw [AuxStruct155.of_scheme_sheaf_lem_39]
        exact subset_of_scheme_sheaf_lem_26 _ _ j h_step_55806 hmem

private theorem aux_lem_14884 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    (auxDef_6590 hres hno T j hj s hpr aux_sym_1068).boundary t =
      (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).aux_sym_5934 T.boundary t :=
  AuxStruct155.aux_eq_lem_11184 _ _ _ _ _ aux_sym_1068 t

private theorem aux_lem_31373 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) :
    (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).boundary t =
      (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj)
          (sheafListComapDef_6 T j hj) s hpr)).aux_sym_5934 T.boundary t :=
  AuxStruct155.aux_eq_lem_11184 _ _ _ _ _ aux_sym_1068 t

private theorem aux_lem_10142 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj)
          (sheafListComapDef_6 T j hj) s hpr)).aux_sym_5934 T.boundary (t + 1) =
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj)
        (sheafListComapDef_6 T j hj) s hpr).aux_sym_5934 (sheafListComapDef_6 T j hj) t := by
  induction t with
  | zero =>
      rw [list_comap_lem_8, AuxStruct155.comap_eq_of_scheme_sheaf_lem_88]
  | succ m ih =>
      rw [AuxStruct155.of_scheme_sheaf_lem_39, ih, AuxStruct155.of_scheme_sheaf_lem_39, AuxStruct155.aux_eq_lem_8395,
        AuxStruct155.aux_eq_lem_362]
      rfl

theorem aux_subset_lem_128 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    AuxNs4161.iUnionDef_4 s t ⊆
      ⇑(sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr t) ⁻¹'
        AuxNs4161.iUnionDef_6 (auxDef_6590 hres hno T j hj s hpr aux_sym_1068) j t := by
  have h_step_27821 : sheafListComapDef_2 T = T.boundary := by simp [aux_eq_lem_6321]
  have h_step_34832 : j < (sheafListComapDef_2 T).length := by
    rw [h_step_27821]
    exact hj
  have h_step_7688 := le_of_sheaf_list_lem_4 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T)
    s hpr h_step_34832 t (le_of_lt ht)
  have h1 : (auxDef_6590 hres hno T j hj s hpr aux_sym_1068).boundary t =
      (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).aux_sym_5934
        (sheafListComapDef_2 T) t := by
    rw [aux_lem_14884]
    exact congrArg
      (fun E => (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).aux_sym_5934 E t)
      h_step_27821.symm
  have h_step_10179 : AuxNs4161.iUnionDef_6 (auxDef_6590 hres hno T j hj s hpr aux_sym_1068) j t
      = schemeSheafListDef_6 ((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).aux_sym_5934
          (sheafListComapDef_2 T) t) j :=
    (eq_of_scheme_sheaf_lem_367 _ j t).trans (congrArg (fun L => schemeSheafListDef_6 L j) h1)
  rw [h_step_10179]
  exact h_step_7688

theorem aux_subset_lem_135 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    AuxNs4161.iUnionDef_4 s t ⊆
      ⇑(sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t) ⁻¹'
        AuxNs4161.iUnionDef_6 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) j (t + 1) := by
  have h_step_34832 : j < (sheafListComapDef_6 T j hj).length := by
    show j < (List.map (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
      (List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary) ++
      [schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)]).length
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have h_step_7688 := le_of_sheaf_list_lem_4 hres hno T j hj (sheafComapDef T j hj)
    (sheafListComapDef_6 T j hj) s hpr h_step_34832 t (le_of_lt ht)
  have h1 : (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).boundary (t + 1) =
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).aux_sym_5934
        (sheafListComapDef_6 T j hj) t := by
    rw [aux_lem_31373, aux_lem_10142]
  have h_step_10179 : AuxNs4161.iUnionDef_6 (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068) j (t + 1)
      = schemeSheafListDef_6 ((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)
          s hpr).aux_sym_5934 (sheafListComapDef_6 T j hj) t) j :=
    (eq_of_scheme_sheaf_lem_367 _ j (t + 1)).trans (congrArg (fun L => schemeSheafListDef_6 L j) h1)
  rw [h_step_10179]
  exact h_step_7688

end aux_sym_694

end AuxNs6572

end
