import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafListEq21
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafList42
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafSubmoduleEq2
import Reductions.Scheme.SchemeSheafListEq11
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafList39
import Reductions.Scheme.SchemeSheafListLe
import Reductions.Scheme.SchemeSheafIdealEq12
import Reductions.Scheme.SchemeSheafListIff
import Reductions.Scheme.SchemeSheafListEq19
import Reductions.Scheme.SchemeSheafList41
import Reductions.Scheme.SchemeSheafList34
import Reductions.Scheme.SchemeSheafListEq
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

private theorem eq_of_scheme_sheaf_lem_322 {X : Scheme.{u}} (L : List X.IdealSheafData)
    (D : X.IdealSheafData) (hD : D = ⊤) : sheafListDef_4 (L ++ [D]) = sheafListDef_4 L := by
  subst hD
  unfold sheafListDef_4
  simp [List.filter_append]

private theorem comap_eq_of_scheme_sheaf_lem_108 {X : Scheme.{u}} (I : X.IdealSheafData) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) : I.comap g = I := by
  subst hg
  exact Scheme.IdealSheafData.comap_id I

private theorem comap_eq_of_scheme_sheaf_lem_166 {X : Scheme.{u}} (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id X)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, ih]
      exact congrArg (fun D => D :: l) (Scheme.IdealSheafData.comap_id a)

private theorem comap_eq_of_scheme_sheaf_lem_188 {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (D : E.IdealSheafData) :
    D.comap (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp g h))
      = ((D.comap h).comap g).comap f := by
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem list_comap_eq_of_scheme_lem_4 {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (L : List E.IdealSheafData) :
    List.map (fun D => D.comap f)
        (List.map (fun D => D.comap g) (List.map (fun D => D.comap h) L))
      = List.map (fun D => ((D.comap h).comap g).comap f) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

private theorem scheme_eq_lem_90 {A B C : Scheme.{u}} (e : A ≅ B) (V : B.Opens)
    (g : B ⟶ C) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
        (CategoryTheory.CategoryStruct.comp e.hom g))
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
  have : IsIso (e.hom ∣_ V) := inferInstance
  have h1 : CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
      (CategoryTheory.CategoryStruct.comp e.hom g)
      = CategoryTheory.CategoryStruct.comp (e.hom ∣_ V)
        (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
    rw [← CategoryTheory.Category.assoc (e.hom ∣_ V) (Scheme.Opens.ι V) g, morphismRestrict_ι,
      CategoryTheory.Category.assoc]
  rw [h1]
  exact Scheme.Hom.ker_comp_of_isIso ..

private theorem scheme_eq_of_sheaf_lem_6 {X : Scheme.{u}} (Z J Z' J' : X.IdealSheafData)
    (aux_sym_5944 : Z' = Z) (aux_sym_5952 : J' = J) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J'.subschemeι.base).obj Z'.support.compl))
        J'.subschemeι)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J.subschemeι.base).obj Z.support.compl))
        J.subschemeι) := by
  subst aux_sym_5944
  subst aux_sym_5952
  rfl

private def auxDef_7140 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (auxDef_6088 T j hj).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem comap_lem_8 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    sheafComapDef T j hj =
      aux_decl_96 ((T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
          (CategoryTheory.CategoryStruct.id T.scheme))
        (schemeSheafComapDef_21 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj)) T.mult :=
  rfl

private theorem list_comap_lem_2 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    sheafListComapDef_6 T j hj =
      List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj))
          (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) ++
        [schemeSheafComapDef_21 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj)] :=
  rfl

private theorem list_comap_lem_6 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (auxDef_6088 T j hj).boundary =
      List.map (fun D => D.comap (auxDef_7140 T j hj))
        (List.take (T.boundary.length - 1) ((sheafListComapDef_6 T j hj).eraseIdx j)) :=
  rfl

private theorem comap_eq_of_scheme_sheaf_lem_91 {X : Scheme.{u}} (I Z J : X.IdealSheafData)
    (m : ℕ) (aux_sym_5952 : Z ^ m * J = I) (f g : X ⟶ X)
    (hf : f = CategoryTheory.CategoryStruct.id X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    schemeSheafComapDef_21 f Z ^ m * J = (I.comap g).comap f := by
  have h1 : schemeSheafComapDef_21 f Z = Z := by
    rw [comap_eq_of_scheme_sheaf_lem_77]
    exact comap_eq_of_scheme_sheaf_lem_108 Z f hf
  have h2 : (I.comap g).comap f = I := by
    rw [comap_eq_of_scheme_sheaf_lem_108 I g hg]
    exact comap_eq_of_scheme_sheaf_lem_108 I f hf
  rw [h1, h2]
  exact aux_sym_5952

private theorem comap_subset_of_scheme_sheaf_lem_10 {X : Scheme.{u}} (I Z : X.IdealSheafData)
    (m : ℕ) (h : ((Z.support : Set ↥X)) ⊆ aux_sym_2398 I m) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    ((Z.support : Set ↥X)) ⊆ aux_sym_2398 (I.comap g) m := by
  rw [comap_eq_of_scheme_sheaf_lem_108 I g hg]
  exact h

private theorem aux_eq_lem_7923 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    sheafComapDef T j hj = aux_decl_96 T.ideal (schemeSheafDef_33 T j hj) T.mult := by
  have h1 : (T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
      (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal := by
    rw [comap_eq_of_scheme_sheaf_lem_108 T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl]
    exact comap_eq_of_scheme_sheaf_lem_108 T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl
  have h2 : schemeSheafComapDef_21 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj)
      = schemeSheafDef_33 T j hj := by
    rw [comap_eq_of_scheme_sheaf_lem_77]
    exact comap_eq_of_scheme_sheaf_lem_108 (schemeSheafDef_33 T j hj) (CategoryTheory.CategoryStruct.id T.scheme) rfl
  rw [comap_lem_8, h1, h2]

private theorem aux_eq_lem_3488 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal) :
    schemeSheafDef_33 T j hj ^ T.mult * sheafComapDef T j hj = T.ideal := by
  rw [aux_eq_lem_7923]
  exact eq_of_scheme_sheaf_lem_369 T.ideal (schemeSheafDef_33 T j hj) T.mult hfac

private theorem aux_lem_21769 (T : AuxNs6492.{u})
    [AlgebraicGeometry.Smooth T.aux_sym_535] [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal) :
    AuxNs2537 T.base T.aux_sym_535 (sheafComapDef T j hj) T.mult :=
  of_scheme_sheaf_lem_263 T.base T.aux_sym_535 (schemeSheafDef_33 T j hj) T.ideal (sheafComapDef T j hj) T.mult
    (aux_eq_lem_3488 T j hj hfac).symm h_step_26621 h_step_43223

private theorem of_sheaf_list_lem_32 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (t : ℕ) :
    schemeDef_52 hres hno T j hj I₀ E₀ s hpr t =
      CategoryTheory.CategoryStruct.comp ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t)
        T.aux_sym_535 :=
  rfl

private def auxDef_3060 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ((auxDef_6088 T j hj).scheme).Opens :=
  (TopologicalSpace.Opens.map (auxDef_7140 T j hj).base).obj (schemeSheafDef_33 T j hj).support.compl

private def auxDef_14170 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_6088 T j hj).AuxNs274) : (s.toAuxStruct71.auxDef_136 0).Opens :=
  s.isoZero.hom ⁻¹ᵁ auxDef_3060 T j hj

private theorem aux_iff_lem_458 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_6088 T j hj).AuxNs274) (x : ↥(s.toAuxStruct71.auxDef_136 0)) :
    x ∈ (auxDef_14170 T j hj s : Set ↥(s.toAuxStruct71.auxDef_136 0)) ↔
      (auxDef_7140 T j hj (s.isoZero.hom x)) ∉ ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme) :=
  Iff.rfl

private theorem aux_lem_7138 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (auxDef_6088 T j hj).AuxNs274)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme))) :
    IsClosed ((auxDef_14170 T j hj s : Set ↥(s.toAuxStruct71.auxDef_136 0))) := by
  have h1 : ((auxDef_14170 T j hj s : Set ↥(s.toAuxStruct71.auxDef_136 0)))
      = (⇑s.isoZero.hom ⁻¹' (⇑(auxDef_7140 T j hj) ⁻¹'
          ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme)))ᶜ := rfl
  rw [h1]
  exact (hopen.preimage (Scheme.Hom.continuous s.isoZero.hom)).isClosed_compl

private theorem aux_subset_lem_133 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (auxDef_6088 T j hj).AuxNs274)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (hfac : ∃ J, schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal) :
    (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      ((auxDef_14170 T j hj s : Set ↥(s.toAuxStruct71.auxDef_136 0))) := by
  intro x hx
  have h_step_35204 : T.ideal = schemeSheafDef_33 T j hj ^ T.mult * sheafComapDef T j hj :=
    (aux_eq_lem_3488 T j hj hfac).symm
  have h1 : s.ideal 0 = ((auxDef_6088 T j hj).ideal).comap s.isoZero.hom := s.aux_sym_3230
  rw [h1] at hx
  have h2 : s.isoZero.hom x ∈ (((auxDef_6088 T j hj).ideal).support : Set _) :=
    (Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).1 hx
  have h3 : auxDef_7140 T j hj (s.isoZero.hom x) ∈ ((sheafComapDef T j hj).support : Set _) :=
    (Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).1 h2
  have hfin : (auxDef_7140 T j hj (s.isoZero.hom x))
      ∉ ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme) := by
    intro hmem
    exact of_scheme_sheaf_lem_150 (schemeSheafDef_33 T j hj) T.ideal
      (sheafComapDef T j hj) T.mult h_step_35204 h_step_26621 hmem h3
  exact (aux_iff_lem_458 T j hj s x).mpr hfin

private theorem aux_lem_12827 (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj))
    (h_step_31281 : AuxNs918 T.aux_sym_535 T.boundary)
    (h_step_52795 : AuxNs3933 T.aux_sym_535 (schemeSheafDef_33 T j hj) T.boundary) :
    AuxNs918 T.aux_sym_535 (sheafListComapDef_6 T j hj) := by
  have hE : AuxNs918 T.aux_sym_535
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [comap_eq_of_scheme_sheaf_lem_166]
    exact h_step_31281
  have h_step_25909 : AuxNs3933 T.aux_sym_535 (schemeSheafDef_33 T j hj)
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [comap_eq_of_scheme_sheaf_lem_166]
    exact h_step_52795
  have h := of_scheme_sheaf_lem_56 T.aux_sym_535
    (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj)
    (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) hb hE h_step_25909
  rw [CategoryTheory.Category.id_comp] at h
  rw [list_comap_lem_2]
  exact h

private theorem aux_lt_lem_199 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (sheafListComapDef_6 T j hj).length := by
  rw [list_comap_lem_2, List.length_append, List.length_map, List.length_map,
    List.length_singleton]
  omega

private theorem list_lem_19 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    sheafListComapDef_6 T j hj =
      List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj))
          T.boundary ++
        [schemeSheafComapDef_21 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj)] := by
  rw [list_comap_lem_2, comap_eq_of_scheme_sheaf_lem_166]

private theorem list_lt_lem_4 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme)
      (schemeSheafDef_33 T j hj)) T.boundary).length := by
  rw [List.length_map]
  exact hj

private theorem scheme_lem_92 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    schemeDef_145 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hres hno hpr
        (auxDef_14170 T j hj s) 0 =
      CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (auxDef_14170 T j hj s))
        (CategoryTheory.CategoryStruct.comp s.isoZero.hom (auxDef_7140 T j hj)) := by
  have e0 := aux_lem_17211 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr
  rw [aux_lem_16299]
  exact congrArg (fun g => CategoryTheory.CategoryStruct.comp
    (Scheme.Opens.ι (auxDef_14170 T j hj s)) g) e0

private theorem scheme_comap_of_sheaf_lem_9 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (D : T.scheme.IdealSheafData) :
    D.comap (schemeDef_145 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hres hno hpr
        (auxDef_14170 T j hj s) 0) =
      ((D.comap (auxDef_7140 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (auxDef_14170 T j hj s)) := by
  refine Eq.trans (congrArg (fun f => D.comap f)
    (scheme_lem_92 hres hno T j hj s hpr)) ?_
  exact comap_eq_of_scheme_sheaf_lem_188 (Scheme.Opens.ι (auxDef_14170 T j hj s)) s.isoZero.hom (auxDef_7140 T j hj) D

private theorem scheme_lem_31 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (sheafListComapDef_6 T j hj)[j]'(aux_lt_lem_199 T j hj) =
      Scheme.Hom.ker (schemeDef_145 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hres hno
        hpr (auxDef_14170 T j hj s) 0) := by
  have hL : (sheafListComapDef_6 T j hj)[j]'(aux_lt_lem_199 T j hj)
      = schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj)
          (T.boundary.get ⟨j, hj⟩) := by
    simp only [list_lem_19 T j hj, List.get_eq_getElem]
    rw [List.getElem_append_left (list_lt_lem_4 T j hj), List.getElem_map]
  have hA : schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj)
        (T.boundary.get ⟨j, hj⟩)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (auxDef_3060 T j hj)) (auxDef_7140 T j hj)) := by
    rw [eq_of_scheme_sheaf_lem_95, comap_of_scheme_sheaf_lem_108, comap_of_scheme_sheaf_lem_27]
    exact scheme_eq_of_sheaf_lem_6 (schemeSheafDef_33 T j hj) (T.boundary.get ⟨j, hj⟩)
      ((schemeSheafDef_33 T j hj).comap (CategoryTheory.CategoryStruct.id T.scheme))
      ((T.boundary.get ⟨j, hj⟩).comap (CategoryTheory.CategoryStruct.id T.scheme))
      (Scheme.IdealSheafData.comap_id _) (Scheme.IdealSheafData.comap_id _)
  have aux_sym_5181 : Scheme.Hom.ker (schemeDef_145 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s
        hres hno hpr (auxDef_14170 T j hj s) 0)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (auxDef_3060 T j hj)) (auxDef_7140 T j hj)) := by
    refine Eq.trans (congrArg (fun f => Scheme.Hom.ker f)
      (scheme_lem_92 hres hno T j hj s hpr)) ?_
    exact scheme_eq_lem_90 s.isoZero (auxDef_3060 T j hj) (auxDef_7140 T j hj)
  rw [hL, hA]
  exact aux_sym_5181.symm

private theorem scheme_list_lem (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    sheafListDef_4 (List.map (fun D => D.comap (schemeDef_145 T j hj (sheafComapDef T j hj)
          (sheafListComapDef_6 T j hj) s hres hno hpr (auxDef_14170 T j hj s) 0))
        ((sheafListComapDef_6 T j hj).eraseIdx j)) =
      sheafListDef_4 (List.map (fun D => D.comap (Scheme.Opens.ι (auxDef_14170 T j hj s)))
        (s.boundary 0)) := by
  have hsplit : (sheafListComapDef_6 T j hj).eraseIdx j
      = (List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme)
            (schemeSheafDef_33 T j hj)) T.boundary).eraseIdx j ++
        [schemeSheafComapDef_21 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj)] := by
    rw [list_lem_19 T j hj,
      List.eraseIdx_append_of_lt_length (list_lt_lem_4 T j hj)]
  have hlen : ((List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme)
      (schemeSheafDef_33 T j hj)) T.boundary).eraseIdx j).length = T.boundary.length - 1 := by
    rw [List.length_eraseIdx_of_lt (list_lt_lem_4 T j hj), List.length_map]
  have h_step_54454 : List.take (T.boundary.length - 1) ((sheafListComapDef_6 T j hj).eraseIdx j)
      = (List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme)
          (schemeSheafDef_33 T j hj)) T.boundary).eraseIdx j := by
    rw [hsplit]
    exact List.take_left' hlen
  have hb : (auxDef_6088 T j hj).boundary =
      List.map (fun D => D.comap (auxDef_7140 T j hj))
        ((List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme)
          (schemeSheafDef_33 T j hj)) T.boundary).eraseIdx j) := by
    rw [list_comap_lem_6, h_step_54454]
  have hB0 : s.boundary 0 = List.map (fun D => D.comap s.isoZero.hom)
      (List.map (fun D => D.comap (auxDef_7140 T j hj))
        ((List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme)
          (schemeSheafDef_33 T j hj)) T.boundary).eraseIdx j)) := by
    have h0 : s.boundary 0
        = List.map (fun D => D.comap s.isoZero.hom) (auxDef_6088 T j hj).boundary := s.boundary_zero
    rw [h0]
    exact congrArg (fun L => List.map (fun D => D.comap s.isoZero.hom) L) hb
  have h_step_35633 : List.map (fun D => D.comap (Scheme.Opens.ι (auxDef_14170 T j hj s)))
        (s.boundary 0)
      = List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (auxDef_7140 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (auxDef_14170 T j hj s)))
          ((List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme)
            (schemeSheafDef_33 T j hj)) T.boundary).eraseIdx j) := by
    rw [hB0]
    exact list_comap_eq_of_scheme_lem_4 (Scheme.Opens.ι (auxDef_14170 T j hj s)) s.isoZero.hom
      (auxDef_7140 T j hj) _
  have h_step_32622 : (((schemeSheafComapDef_21 (CategoryTheory.CategoryStruct.id T.scheme)
        (schemeSheafDef_33 T j hj)).comap (auxDef_7140 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (auxDef_14170 T j hj s)) = ⊤ := by
    rw [comap_eq_of_scheme_sheaf_lem_77, Scheme.IdealSheafData.comap_id]
    exact (AuxNs6572.iff_of_scheme_sheaf_lem_37
      (((schemeSheafDef_33 T j hj).comap (auxDef_7140 T j hj)).comap s.isoZero.hom)
      (auxDef_14170 T j hj s)).mpr
      (fun x hx hmem => ((aux_iff_lem_458 T j hj s x).mp hx)
        ((Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).1
          ((Scheme.IdealSheafData.comap_of_sheaf_lem_21 ..).1 hmem)))
  have h_step_55675 : (fun D : T.scheme.IdealSheafData =>
        D.comap (schemeDef_145 T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hres hno hpr
          (auxDef_14170 T j hj s) 0))
      = (fun D : T.scheme.IdealSheafData =>
        ((D.comap (auxDef_7140 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (auxDef_14170 T j hj s))) :=
    funext (fun D => scheme_comap_of_sheaf_lem_9 hres hno T j hj s hpr D)
  have key : sheafListDef_4 (List.map (fun D : T.scheme.IdealSheafData =>
        ((D.comap (auxDef_7140 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (auxDef_14170 T j hj s)))
        ((sheafListComapDef_6 T j hj).eraseIdx j))
      = sheafListDef_4 (List.map (fun D => D.comap (Scheme.Opens.ι (auxDef_14170 T j hj s)))
          (s.boundary 0)) := by
    have h1 : List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (auxDef_7140 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (auxDef_14170 T j hj s)))
          ((sheafListComapDef_6 T j hj).eraseIdx j)
        = List.map (fun D : T.scheme.IdealSheafData =>
            ((D.comap (auxDef_7140 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (auxDef_14170 T j hj s)))
            ((List.map (schemeSheafDef_9 (CategoryTheory.CategoryStruct.id T.scheme)
              (schemeSheafDef_33 T j hj)) T.boundary).eraseIdx j)
          ++ [(((schemeSheafComapDef_21 (CategoryTheory.CategoryStruct.id T.scheme)
              (schemeSheafDef_33 T j hj)).comap (auxDef_7140 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (auxDef_14170 T j hj s))] := by
      simp only [hsplit, List.map_append, List.map_cons, List.map_nil]
    rw [h1, eq_of_scheme_sheaf_lem_322 _ _ h_step_32622]
    exact congrArg sheafListDef_4 h_step_35633.symm
  refine Eq.trans (congrArg (fun f => sheafListDef_4
    (List.map f ((sheafListComapDef_6 T j hj).eraseIdx j))) h_step_55675) ?_
  exact key

theorem of_scheme_sheaf_lem_115 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (h_step_35869 : AuxNs918 T.aux_sym_535 E₀) (h_step_34832 : j < E₀.length)
    (h_step_29053 : E₀[j] = Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : sheafListDef_4
        (List.map (fun D => D.comap (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
      sheafListDef_4 (List.map (fun D => D.comap U₀.ι) (s.boundary 0)))
    (t : ℕ) (ht : t ≤ s.length) :
    AuxNs5299 hres hno T j hj I₀ E₀ s hpr U₀ t := by
  induction t with
  | zero => exact of_scheme_sheaf_lem_23 hres hno T j hj I₀ E₀ s hpr U₀ h_step_35869 h_step_34832 h_step_29053 hcmp
  | succ n ih =>
      exact AuxNs5299.aux_decl_289 (ih (Nat.le_of_succ_le ht)) h_step_43223 hm hV hlift hU hsupp
        (Nat.lt_of_succ_le ht)

theorem aux_le_lem_8641 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (hlift : schemeSheafListDef_18.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_43223 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (h_step_49590 : schemeSheafDef_33 T j hj ≠ ⊤)
    (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj))
    (h_step_18980 : (auxDef_6088 T j hj).AuxNs91)
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (h_step_12129 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (schemeSheafDef_33 T j hj).subschemeι T.aux_sym_535))
    (h_step_52795 : AuxNs3933 T.aux_sym_535 (schemeSheafDef_33 T j hj) T.boundary)
    (h_step_10438 : ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme) ⊆ aux_sym_2398 T.ideal T.mult)
    (hfac : ∃ J, schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme))) :
    ∃ U₀ : (s.toAuxStruct71.auxDef_136 0).Opens,
      IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))) ∧
      (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0)) ⊆
        (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))) ∧
      (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
        AuxNs2537 T.base T.aux_sym_535 (sheafComapDef T j hj) T.mult) ∧
      (∀ [h_step_10335 : AlgebraicGeometry.Smooth T.aux_sym_535]
         [h_step_43877 : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535]
         [h_step_47970 : CharZero T.base],
        ∀ t ≤ s.length,
          AuxNs5299 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr U₀ t) := by
  obtain ⟨_, _, _, hm, _, h_step_45398, h_step_31281⟩ := id hV
  refine ⟨auxDef_14170 T j hj s, aux_lem_7138 T j hj s hopen,
    aux_subset_lem_133 T j hj s h_step_26621 hfac, ?_, ?_⟩
  · intro h_step_29360
    have : AlgebraicGeometry.Smooth T.aux_sym_535 := h_step_45398
    exact aux_lem_21769 T h_step_26621 h_step_43223 j hj hfac
  · intro h_step_21343 h_step_29360 h_step_14150 t ht
    have : AlgebraicGeometry.Smooth T.aux_sym_535 := h_step_21343
    have : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := h_step_29360
    have : CharZero T.base := h_step_14150
    exact of_scheme_sheaf_lem_115 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr
      (auxDef_14170 T j hj s) (aux_lem_21769 T h_step_26621 h_step_43223 j hj hfac) hm h_step_18980 hlift
      (aux_lem_7138 T j hj s hopen) (aux_subset_lem_133 T j hj s h_step_26621 hfac)
      (aux_lem_12827 T j hj hb h_step_31281 h_step_52795) (aux_lt_lem_199 T j hj)
      (scheme_lem_31 hres hno T j hj s hpr)
      (scheme_list_lem hres hno T j hj s hpr) t ht

theorem comap_lem_50 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
          (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4
        T.ideal T.mult 1 =
      (sheafComapDef T j hj).comap
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)
          s hpr).isoZero.hom := by
  rw [AuxStruct155.comap_of_scheme_sheaf_lem_99, AuxStruct155.comap_eq_of_scheme_sheaf_lem_220, AuxStruct155.aux_eq_lem_14726,
    AuxStruct155.aux_eq_lem_16526, AuxStruct155.aux_eq_lem_579]
  exact (Scheme.IdealSheafData.comap_id (sheafComapDef T j hj)).symm

theorem list_comap_lem_8 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
          (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).aux_sym_5934
        T.boundary 1 =
      List.map
        (fun D => D.comap
          (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).isoZero.hom)
        (sheafListComapDef_6 T j hj) := by
  rw [AuxStruct155.of_scheme_sheaf_lem_39, AuxStruct155.comap_eq_of_scheme_sheaf_lem_88, AuxStruct155.aux_eq_lem_14726,
    AuxStruct155.aux_eq_lem_16526, AuxStruct155.aux_eq_lem_579]
  exact (comap_eq_of_scheme_sheaf_lem_166 (sheafListComapDef_6 T j hj)).symm

theorem aux_lem_22074 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (hlift : schemeSheafListDef_18.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_43223 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (aux_sym_5944 : schemeSheafDef_33 T j hj ≠ ⊤)
    (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj))
    (h_step_18980 : (auxDef_6088 T j hj).AuxNs91)
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_4595 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (schemeSheafDef_33 T j hj).subschemeι T.aux_sym_535))
    (h_step_52795 : AuxNs3933 T.aux_sym_535 (schemeSheafDef_33 T j hj) T.boundary)
    (hsup : ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme) ⊆ aux_sym_2398 T.ideal T.mult)
    (hfac : ∃ J, schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme))) :
    (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj)
          (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary := by
  obtain ⟨U₀, h_step_14618, h_step_47225, h_step_26167, hinv⟩ :=
    aux_le_lem_8641 hres hno hlift T hV h_step_26621 h_step_43223 j hj aux_sym_5944 hb h_step_18980 s hpr aux_sym_4595 h_step_52795
      hsup hfac hopen
  obtain ⟨hch, hft, _, hm, _, h_step_45398, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := hft
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := h_step_45398
  obtain ⟨h_step_20416, h_step_48305⟩ := hfac
  have h_step_2849 := comap_lem_50 hres hno T j hj hb s hpr
  have h_step_38153 := list_comap_lem_8 hres hno T j hj hb s hpr
  have h0 : CategoryTheory.CategoryStruct.comp
      ((AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).proj 0)
      T.aux_sym_535 = T.aux_sym_535 := by
    rw [AuxStruct155.eq_of_scheme_sheaf_lem_205]
    exact CategoryTheory.Category.id_comp T.aux_sym_535
  have hlen : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).length
      = s.length + 1 := by
    rw [AuxStruct155.aux_eq_lem_6169, eq_of_sheaf_list_lem_15]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        refine ⟨h_step_20416, ?_⟩
        rw [AuxStruct155.aux_eq_lem_16526, AuxStruct155.aux_eq_lem_579,
          AuxStruct155.comap_eq_of_scheme_sheaf_lem_220, AuxStruct155.aux_eq_lem_14726]
        exact comap_eq_of_scheme_sheaf_lem_91 T.ideal (schemeSheafDef_33 T j hj) h_step_20416 T.mult h_step_48305 _ _
          rfl rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [AuxStruct155.aux_eq_lem_8395, AuxStruct155.aux_eq_lem_362,
          AuxStruct155.eq_of_scheme_sheaf_lem_293 (schemeSheafDef_33 T j hj) hb
            (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
            T.ideal (sheafComapDef T j hj) T.mult h_step_2849 n]
        exact (hinv (n + 1) hn).sheaf_comap_lt_of_list_lem n (Nat.lt_succ_self n)
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [AuxStruct155.aux_eq_lem_579, AuxStruct155.comap_eq_of_scheme_sheaf_lem_220,
          AuxStruct155.aux_eq_lem_14726]
        exact comap_subset_of_scheme_sheaf_lem_10 T.ideal (schemeSheafDef_33 T j hj) T.mult hsup _ rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [AuxStruct155.aux_eq_lem_362,
          AuxStruct155.eq_of_scheme_sheaf_lem_293 (schemeSheafDef_33 T j hj) hb
            (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
            T.ideal (sheafComapDef T j hj) T.mult h_step_2849 n]
        exact (hinv n (Nat.le_of_lt hn)).subset_of_sheaf_list_lem h_step_26167 hm h_step_18980 h_step_14618
          h_step_47225 hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [h0]
        exact aux_sym_4595
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [AuxStruct155.aux_eq_lem_362, AuxStruct155.eq_of_scheme_sheaf_lem_250]
        exact of_sheaf_list_lem_53 hres hno T j hj (sheafComapDef T j hj)
          (sheafListComapDef_6 T j hj) s hpr n hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        have aux_sym_989 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
            (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).aux_sym_5934
            T.boundary 0 = T.boundary := by
          rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88, AuxStruct155.aux_eq_lem_14726]
          exact comap_eq_of_scheme_sheaf_lem_166 T.boundary
        rw [h0, aux_sym_989]
        exact h_step_52795
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        have h4 := (hinv n (Nat.le_of_lt hn)).of_sheaf_list_lem_18 hlift hm h_step_18980 h_step_14618 h_step_47225 hn
        rw [of_sheaf_list_lem_32] at h4
        rw [AuxStruct155.aux_eq_lem_362, AuxStruct155.eq_of_scheme_sheaf_lem_250,
          AuxStruct155.eq_of_scheme_sheaf_lem_119 (schemeSheafDef_33 T j hj) hb
            (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
            T.boundary (sheafListComapDef_6 T j hj) h_step_38153 n]
        exact h4

theorem comap_lem_42 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (hlift : schemeSheafListDef_18.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.AuxNs91)
    (h_step_26621 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_43223 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (aux_sym_5944 : schemeSheafDef_33 T j hj ≠ ⊤)
    (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj))
    (h_step_18980 : (auxDef_6088 T j hj).AuxNs91)
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_4595 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (schemeSheafDef_33 T j hj).subschemeι T.aux_sym_535))
    (h_step_52795 : AuxNs3933 T.aux_sym_535 (schemeSheafDef_33 T j hj) T.boundary)
    (hsup : ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme) ⊆ aux_sym_2398 T.ideal T.mult)
    (hfac : ∃ J, schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((schemeSheafDef_33 T j hj).support : Set ↥T.scheme)))
    (t : ℕ) (ht : t ≤ s.length) :
    ((AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
            (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj)
              (sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4 T.ideal T.mult (t + 1)).comap
        (sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr t) =
      s.ideal t := by
  obtain ⟨_, _, _, _, hinv⟩ :=
    aux_le_lem_8641 hres hno hlift T hV h_step_26621 h_step_43223 j hj aux_sym_5944 hb h_step_18980 s hpr aux_sym_4595 h_step_52795
      hsup hfac hopen
  obtain ⟨hch, hft, _, _, _, h_step_45398, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535 := hft
  have : AlgebraicGeometry.Smooth T.aux_sym_535 := h_step_45398
  rw [AuxStruct155.eq_of_scheme_sheaf_lem_293 (schemeSheafDef_33 T j hj) hb
      (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
      T.ideal (sheafComapDef T j hj) T.mult
      (comap_lem_50 hres hno T j hj hb s hpr) t]
  exact (hinv t ht).comap_eq_of_sheaf_list_lem ht

end aux_sym_694

end AuxNs6572

end
