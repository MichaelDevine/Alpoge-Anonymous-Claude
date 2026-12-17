import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafSubmoduleEq2
import Reductions.Scheme.SchemeSheafListEq11
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafListLe
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

variable (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)

def aux_sym_2433 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) :
    (t : ℕ) → (s.toAuxStruct71.auxDef_136 t).Opens
  | 0 => U₀
  | t + 1 => s.toAuxStruct71.aux_sym_1013 t ⁻¹ᵁ aux_sym_2433 U₀ t

@[simp]
theorem aux_eq_lem_11826 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) :
    aux_sym_2433 T j hj I₀ E₀ s U₀ 0 = U₀ := rfl

theorem aux_lem_22120 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) (t : ℕ) :
    aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1) =
      s.toAuxStruct71.aux_sym_1013 t ⁻¹ᵁ aux_sym_2433 T j hj I₀ E₀ s U₀ t := rfl

def schemeDef_180 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) (t : ℕ) :
    (↑(aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)) : Scheme.{u}) ⟶
      (↑(aux_sym_2433 T j hj I₀ E₀ s U₀ t) : Scheme.{u}) :=
  s.toAuxStruct71.aux_sym_1013 t ∣_ aux_sym_2433 T j hj I₀ E₀ s U₀ t

theorem aux_lem_27143 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) (t : ℕ) :
    schemeDef_180 T j hj I₀ E₀ s U₀ t ≫ (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι =
      (aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toAuxStruct71.aux_sym_1013 t :=
  AlgebraicGeometry.morphismRestrict_ι (s.toAuxStruct71.aux_sym_1013 t)
    (aux_sym_2433 T j hj I₀ E₀ s U₀ t)

theorem aux_lem_31789 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))) (t : ℕ) :
    IsClosed ((aux_sym_2433 T j hj I₀ E₀ s U₀ t : Set ↥(s.toAuxStruct71.auxDef_136 t))) := by
  induction t with
  | zero => exact hU
  | succ n ih =>
      have hV : IsOpen ((aux_sym_2433 T j hj I₀ E₀ s U₀ n : Set ↥(s.toAuxStruct71.auxDef_136 n))ᶜ) :=
        ih.isOpen_compl
      have h2 : IsOpen
          (((s.toAuxStruct71.aux_sym_1013 n ⁻¹ᵁ
              (⟨(aux_sym_2433 T j hj I₀ E₀ s U₀ n : Set ↥(s.toAuxStruct71.auxDef_136 n))ᶜ, hV⟩ :
                (s.toAuxStruct71.auxDef_136 n).Opens)) : (s.toAuxStruct71.auxDef_136 (n + 1)).Opens) :
            Set ↥(s.toAuxStruct71.auxDef_136 (n + 1))) :=
        TopologicalSpace.Opens.isOpen _
      have aux_sym_9255 : IsOpen ((aux_sym_2433 T j hj I₀ E₀ s U₀ (n + 1) :
          Set ↥(s.toAuxStruct71.auxDef_136 (n + 1)))ᶜ) := h2
      exact isOpen_compl_iff.mp aux_sym_9255

theorem aux_lem_16272 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (t : ℕ) (ht : t ≤ s.toAuxStruct71.length) :
    AlgebraicGeometry.Smooth ((aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι ≫ s.schemeDef_142 t) := by
  have : AlgebraicGeometry.Smooth (s.schemeDef_142 t) :=
    AuxNs4161.aux_lem_15163 aux_lem_22218 hV s t ht
  infer_instance

theorem comap_subset_lem_2 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (_hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (t : ℕ) (ht : t < s.toAuxStruct71.length) :
    (((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι).support : Set _) ⊆
      aux_sym_2398 ((s.ideal t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) T.mult := by
  intro y hy
  have hy0 : y ∈ ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι).support := hy
  have hy1 : (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι.base y ∈ (s.toAuxStruct71.center t).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy0
    exact hy0
  have hy2 : (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι.base y ∈
      ((s.toAuxStruct71.center t).support : Set ↥(s.toAuxStruct71.auxDef_136 t)) := hy1
  have hc : (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι.base y ∈ aux_sym_2398 (s.ideal t) T.mult :=
    s.fld_1330 t ht hy2
  have h_step_26621 : (T.mult : ℕ∞) ≤
      aux_sym_9990 (s.ideal t) ((aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι.base y) :=
    (iff_of_sheaf_lem_16 _ _ _).1 hc
  refine (iff_of_sheaf_lem_16 _ _ _).2 ?_
  rw [comap_eq_of_scheme_sheaf_lem_133]
  exact h_step_26621

theorem list_comap_lem (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (t : ℕ) (ht : t < s.toAuxStruct71.length) :
    AuxNs3933 ((aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι ≫ s.schemeDef_142 t)
      ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι)
      (List.map (fun D => D.comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) := by
  have : AlgebraicGeometry.Smooth (s.schemeDef_142 t) :=
    AuxNs4161.aux_lem_15163 aux_lem_22218 hV s t (le_of_lt ht)
  have h_step_25909 : AuxNs3933 (s.schemeDef_142 t) (s.toAuxStruct71.center t) (s.boundary t) := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact s.aux_sym_2162 t ht
  exact aux_sym_5408 (s.schemeDef_142 t) (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι
    (s.toAuxStruct71.center t) (s.boundary t) h_step_25909

theorem list_comap_lem_4 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (t : ℕ) (ht : t < s.toAuxStruct71.length) :
    List.map (fun D => D.comap (aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι) (s.boundary (t + 1)) =
      List.map
          (schemeSheafDef_9 (schemeDef_180 T j hj I₀ E₀ s U₀ t)
            ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι))
          (List.map (fun D => D.comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) (s.boundary t)) ++
        [schemeSheafComapDef_21 (schemeDef_180 T j hj I₀ E₀ s U₀ t)
            ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι)] := by
  have : AlgebraicGeometry.IsNoetherian (s.toAuxStruct71.auxDef_136 (t + 1)) :=
    AuxNs4161.aux_lem_2317 aux_lem_22218 hV s (t + 1) ht
  have : AlgebraicGeometry.IsLocallyNoetherian (s.toAuxStruct71.auxDef_136 (t + 1)) := inferInstance
  have hex : (schemeSheafComapDef_21 (s.toAuxStruct71.aux_sym_1013 t) (s.toAuxStruct71.center t)).comap
        (aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι =
      schemeSheafComapDef_21 (schemeDef_180 T j hj I₀ E₀ s U₀ t)
        ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) :=
    eq_of_sheaf_lem_3 (s.toAuxStruct71.aux_sym_1013 t) (s.toAuxStruct71.center t)
      (aux_sym_2433 T j hj I₀ E₀ s U₀ t)
  have hst : ∀ D : (s.toAuxStruct71.auxDef_136 t).IdealSheafData,
      (schemeSheafDef_9 (s.toAuxStruct71.aux_sym_1013 t) (s.toAuxStruct71.center t) D).comap
          (aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι =
        schemeSheafDef_9 (schemeDef_180 T j hj I₀ E₀ s U₀ t)
          ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι)
          (D.comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) := fun D =>
    eq_of_scheme_sheaf_lem_96 (s.toAuxStruct71.aux_sym_1013 t) (s.toAuxStruct71.center t) D
      (aux_sym_2433 T j hj I₀ E₀ s U₀ t)
  rw [s.fld_44 t ht]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, hex]
  congr 1
  exact List.map_congr_left fun D _ => hst D

section h_step_7492

variable (hres : AuxNs5746.{u}) (hno : schemeSheafDef_62.{u})

def schemeDef_145 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) (t : ℕ) :
    (↑(aux_sym_2433 T j hj I₀ E₀ s U₀ t) : Scheme.{u}) ⟶ (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj t :=
  (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι ≫ sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t

theorem aux_lem_16299 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) (t : ℕ) :
    schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t =
      (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι ≫ sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t := rfl

theorem aux_lem_26392 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))) (t : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t) := by
  have hι : AlgebraicGeometry.IsClosedImmersion (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.of_scheme_lem_499 (aux_sym_2433 T j hj I₀ E₀ s U₀ t)
      (aux_lem_31789 T j hj I₀ E₀ s U₀ hU t)
  have h_step_13798 : AlgebraicGeometry.IsClosedImmersion (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) :=
    of_sheaf_list_lem_9 hres hno T j hj I₀ E₀ s hpr t
  rw [aux_lem_16299]
  exact @IsClosedImmersion.comp _ _ _ _ _ hι h_step_13798

theorem aux_lem_1997 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) (t : ℕ) :
    schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t =
      schemeDef_180 T j hj I₀ E₀ s U₀ t ≫ schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t := by
  have h1 := aux_lem_6069 hres hno T j hj I₀ E₀ s hpr t
  have h2 := aux_lem_27143 T j hj I₀ E₀ s U₀ t
  have e1 : schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1) ≫
        (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t =
      (aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) := by
    rw [aux_lem_16299]
    exact Category.assoc _ _ _
  have e2 : (aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t) =
      (aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toAuxStruct71.aux_sym_1013 t ≫ sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) :=
    congrArg (fun g => (aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ g) h1
  have aux_sym_7858 : (aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫
        (s.toAuxStruct71.aux_sym_1013 t ≫ sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) =
      ((aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toAuxStruct71.aux_sym_1013 t) ≫
        sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t := (Category.assoc _ _ _).symm
  have aux_sym_755 : ((aux_sym_2433 T j hj I₀ E₀ s U₀ (t + 1)).ι ≫ s.toAuxStruct71.aux_sym_1013 t) ≫
        sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t =
      (schemeDef_180 T j hj I₀ E₀ s U₀ t ≫ (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) ≫
        sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t :=
    congrArg (fun f => f ≫ sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) h2.symm
  have aux_sym_6595 : (schemeDef_180 T j hj I₀ E₀ s U₀ t ≫ (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) ≫
        sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t =
      schemeDef_180 T j hj I₀ E₀ s U₀ t ≫ schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t := by
    rw [aux_lem_16299]
    exact Category.assoc _ _ _
  exact e1.trans (e2.trans (aux_sym_7858.trans (aux_sym_755.trans aux_sym_6595)))

theorem aux_lem_6030 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) (t : ℕ) :
    schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t =
      (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι ≫ s.schemeDef_142 t := by
  have h1 : sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t =
      s.toAuxStruct71.aux_sym_535 t ≫ auxDef_10328 T j hj I₀ E₀ :=
    aux_lem_3307 hres hno T j hj I₀ E₀ s hpr t
  have h2 : (s.toAuxStruct71.aux_sym_535 t ≫ auxDef_10328 T j hj I₀ E₀) ≫ T.aux_sym_535 = s.schemeDef_142 t :=
    (Category.assoc (s.toAuxStruct71.aux_sym_535 t) (auxDef_10328 T j hj I₀ E₀) T.aux_sym_535).trans
      (AuxNs4161.aux_eq_lem_10800 s t).symm
  have h3 : (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.aux_sym_535 = s.schemeDef_142 t := by
    rw [h1]
    exact h2
  have key : sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
      schemeDef_52 hres hno T j hj I₀ E₀ s hpr t = s.schemeDef_142 t :=
    (Category.assoc (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).proj t) T.aux_sym_535).symm.trans h3
  have e1 : schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t ≫
        schemeDef_52 hres hno T j hj I₀ E₀ s hpr t =
      (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι ≫
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t ≫
          schemeDef_52 hres hno T j hj I₀ E₀ s hpr t) := by
    rw [aux_lem_16299]
    exact Category.assoc _ _ _
  exact e1.trans (congrArg (fun g => (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι ≫ g) key)

theorem scheme_lem_69 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))) (t : ℕ)
    (ht : t < s.toAuxStruct71.length) :
    Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ (t + 1)) =
      schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)) := by
  have hlen : (AuxNs3839.aux_decl_829 s).toAuxStruct155.length = s.toAuxStruct71.length := by
    rw [AuxNs3839.aux_eq_lem_9281, AuxStruct155.aux_eq_lem_3588]
  have h_step_40283 : t < (AuxNs3839.aux_decl_829 s).toAuxStruct155.length := by
    rw [hlen]; exact ht
  have h_step_37723 : t + 1 ≤ (AuxNs3839.aux_decl_829 s).toAuxStruct155.length := h_step_40283
  have : AlgebraicGeometry.IsNoetherian
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    of_scheme_lem_423 (T.boundary.get ⟨j, hj⟩).subschemeι
      (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr (t + 1) h_step_37723
  have : AlgebraicGeometry.IsLocallyNoetherian
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have aux_sym_5181 : Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      schemeSheafDef_9 ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
        ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)) :=
    of_scheme_lem_81 (T.boundary.get ⟨j, hj⟩).subschemeι
      (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr t h_step_40283
  have h := scheme_eq_of_sheaf_lem_3
      (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)
      (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr (t + 1))
      (s.toAuxStruct71.aux_sym_1013 t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).map t)
      (aux_lem_6069 hres hno T j hj I₀ E₀ s hpr t)
      ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t)
      (aux_sym_2433 T j hj I₀ E₀ s U₀ t) (aux_lem_31789 T j hj I₀ E₀ s U₀ hU t) aux_sym_5181
  rw [aux_lem_16299, aux_lem_16299, aux_lem_22120]
  exact h

private theorem aux_le_lem_9538 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0))) :
    ∀ t : ℕ, t ≤ s.toAuxStruct71.length →
      (((s.ideal t).support : Set ↥(s.toAuxStruct71.auxDef_136 t))) ⊆
        ((aux_sym_2433 T j hj I₀ E₀ s U₀ t : Set ↥(s.toAuxStruct71.auxDef_136 t))) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact hsupp
  | succ n ih =>
      intro hn
      have hn' : n < s.toAuxStruct71.length := hn
      have h1 := s.aux_subset_lem_13 n hn'
      have h2 := ih (le_of_lt hn')
      intro x hx
      have hx1 : (s.toAuxStruct71.aux_sym_1013 n).base x ∈
          (((s.ideal n).support : Set ↥(s.toAuxStruct71.auxDef_136 n))) := h1 hx
      exact h2 hx1

private theorem aux_subset_lem_39 (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (t : ℕ) (ht : t < s.toAuxStruct71.length) :
    (((s.toAuxStruct71.center t).support : Set ↥(s.toAuxStruct71.auxDef_136 t))) ⊆
      ((aux_sym_2433 T j hj I₀ E₀ s U₀ t : Set ↥(s.toAuxStruct71.auxDef_136 t))) := by
  intro x hx
  have h1 : x ∈ aux_sym_2398 (s.ideal t) T.mult := s.fld_1330 t ht hx
  have h2 : x ∈ aux_sym_2398 (s.ideal t) 1 :=
    subset_of_sheaf_lem_2 (s.ideal t) hm h1
  have h3 : x ∈ (s.ideal t).support := (iff_of_sheaf_lem_5 _ _).1 h2
  have h4 : x ∈ (((s.ideal t).support : Set ↥(s.toAuxStruct71.auxDef_136 t))) := h3
  exact aux_le_lem_9538 T j hj I₀ E₀ s U₀ hsupp t (le_of_lt ht) h4

private theorem eq_of_scheme_sheaf_lem_129 {S X P : Scheme.{u}} (ι : S ⟶ X) (emb : X ⟶ P)
    (J : S.IdealSheafData) (Z : X.IdealSheafData) (aux_sym_5952 : schemeSheafDef_75 ι J = Z) :
    schemeSheafDef_75 (ι ≫ emb) J = schemeSheafDef_75 emb Z := by
  subst aux_sym_5952
  exact Scheme.IdealSheafData.map_comp J ι emb

theorem comap_lem_40 [AlgebraicGeometry.IsNoetherian T.scheme]
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (U₀ : (s.toAuxStruct71.auxDef_136 0).Opens)
    (hU : IsClosed ((U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))) (hm : 1 ≤ T.mult)
    (hsupp : (((s.ideal 0).support : Set ↥(s.toAuxStruct71.auxDef_136 0))) ⊆
      (U₀ : Set ↥(s.toAuxStruct71.auxDef_136 0)))
    (t : ℕ) (ht : t < s.toAuxStruct71.length) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center t =
      schemeSheafDef_75 (schemeDef_145 T j hj I₀ E₀ s hres hno hpr U₀ t)
        ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι) := by
  have aux_sym_446 : IsClosed ((aux_sym_2433 T j hj I₀ E₀ s U₀ t : Set ↥(s.toAuxStruct71.auxDef_136 t))) :=
    aux_lem_31789 T j hj I₀ E₀ s U₀ hU t
  have : AlgebraicGeometry.IsClosedImmersion (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι :=
    Scheme.Opens.of_scheme_lem_499 _ aux_sym_446
  have hsub : (((s.toAuxStruct71.center t).support : Set ↥(s.toAuxStruct71.auxDef_136 t))) ⊆
      ((aux_sym_2433 T j hj I₀ E₀ s U₀ t : Set ↥(s.toAuxStruct71.auxDef_136 t))) :=
    aux_subset_lem_39 T j hj I₀ E₀ s U₀ hm hsupp t ht
  have h1 : schemeSheafDef_75 (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι
        ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι)
      = s.toAuxStruct71.center t :=
    comap_eq_of_scheme_sheaf_lem_125 (s.toAuxStruct71.center t)
      (aux_sym_2433 T j hj I₀ E₀ s U₀ t) aux_sym_446 hsub
  rw [of_sheaf_list_lem_49, aux_lem_16299]
  exact (eq_of_scheme_sheaf_lem_129 (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι
    (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t)
    ((s.toAuxStruct71.center t).comap (aux_sym_2433 T j hj I₀ E₀ s U₀ t).ι)
    (s.toAuxStruct71.center t) h1).symm

end h_step_7492

end aux_sym_694

end AuxNs6572

end
