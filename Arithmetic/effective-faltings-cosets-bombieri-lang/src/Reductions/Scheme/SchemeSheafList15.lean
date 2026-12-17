import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList32
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList56
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem scheme_comap_lem_7 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support) :
    AlgebraicGeometry.Scheme.Hom.ker (schemeDef_104 ι s hres hno aux_sym_4296 0) =
      (AlgebraicGeometry.Scheme.Hom.ker ι).comap
        (schemeDef_43 ι s hres hno aux_sym_4296).isoZero.hom := by
  have h1 : schemeDef_104 ι s hres hno aux_sym_4296 0 = s.isoZero.hom ≫ ι :=
    eq_of_scheme_lem_436 ι s hres hno aux_sym_4296
  have h2 : (AlgebraicGeometry.Scheme.Hom.ker ι).comap
      (schemeDef_43 ι s hres hno aux_sym_4296).isoZero.hom
      = AlgebraicGeometry.Scheme.Hom.ker ι := by
    rw [eq_of_scheme_lem_290]
    exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  rw [h1, h2]
  exact Scheme.Hom.ker_comp_of_isIso s.isoZero.hom ι

private theorem scheme_le_of_sheaf_list_lem_2 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι) :
    ∀ t : ℕ, t ≤ s.length →
      ∀ h_step_15035 : j < ((schemeDef_43 ι s hres hno aux_sym_4296).aux_sym_5934 E t).length,
        AlgebraicGeometry.Scheme.Hom.ker (schemeDef_104 ι s hres hno aux_sym_4296 t) =
          ((schemeDef_43 ι s hres hno aux_sym_4296).aux_sym_5934 E t).get ⟨j, h_step_15035⟩ := by
  intro t
  induction t with
  | zero =>
      intro _ h_step_15035
      simp only [List.get_eq_getElem] at hE ⊢
      rw [scheme_comap_lem_7]
      simp only [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88, List.getElem_map, hE]
  | succ n ih =>
      intro hn h_step_15035
      have hn' : n < s.length := hn
      have hjn : j < ((schemeDef_43 ι s hres hno aux_sym_4296).aux_sym_5934 E n).length := by
        rw [AuxStruct155.eq_of_scheme_sheaf_lem_80]; omega
      rw [of_scheme_lem_81 ι s hres hno aux_sym_4296 n hn', ih (le_of_lt hn') hjn]
      simp only [List.get_eq_getElem, AuxStruct155.of_scheme_sheaf_lem_39]
      rw [List.getElem_append_left (by simpa using hjn), List.getElem_map]

theorem scheme_of_sheaf_list_lem_3 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i < s.length, ∀ T ∈ irreducibleComponents ↥(s.obj i), ¬T ⊆ ↑(s.center i).support)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (hE : E.get ⟨j, hj⟩ = AlgebraicGeometry.Scheme.Hom.ker ι)
    (t : ℕ) (ht : t ≤ s.length)
    (h_step_15035 : j < ((schemeDef_43 ι s hres hno aux_sym_4296).aux_sym_5934 E t).length) :
    AlgebraicGeometry.Scheme.Hom.ker (schemeDef_104 ι s hres hno aux_sym_4296 t) =
      ((schemeDef_43 ι s hres hno aux_sym_4296).aux_sym_5934 E t).get ⟨j, h_step_15035⟩ :=
  scheme_le_of_sheaf_list_lem_2 ι s hres hno aux_sym_4296 E j hj hE t ht h_step_15035

namespace aux_sym_694

variable (hres : AuxNs5746.{u}) (hno : schemeSheafDef_62.{u})

theorem scheme_comap_lem_11 (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr 0) =
      (T.boundary.get ⟨j, hj⟩).comap (auxDef_6590 hres hno T j hj s hpr aux_sym_1068).isoZero.hom := by
  have h0 := scheme_comap_lem_7 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  exact h0

theorem scheme_comap_lem_4 (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    AlgebraicGeometry.Scheme.Hom.ker
        (sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr 0) =
      ((T.boundary.get ⟨j, hj⟩).comap
          (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).isoZero.hom).comap
        ((auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).aux_sym_1013 0) := by
  have h0 := scheme_comap_lem_7 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr
  rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι] at h0
  have hA : (T.boundary.get ⟨j, hj⟩).comap
      (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).isoZero.hom = T.boundary.get ⟨j, hj⟩ :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id _
  have hB : (auxDef_1994 hres hno T j hj hb s hpr aux_sym_1068).aux_sym_1013 0
      = (schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr).isoZero.hom := by
    rw [AuxNs3839.aux_eq_lem_12104, AuxStruct155.aux_eq_lem_9301,
      AuxStruct155.aux_eq_lem_16526]
    exact rfl
  rw [hA, hB]
  exact h0

theorem scheme_lem_101 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (h_step_5242 : T.auxDef_7325) (h_step_18273 : T.auxDef_9185 hV.fld_2769)
    (j : ℕ) (hj : j < T.boundary.length) (h_step_54319 : schemeSheafDef_33 T j hj = ⊤)
    (h_step_34709 : (auxDef_12070 T j hj).AuxNs91)
    [AlgebraicGeometry.IsNoetherian T.scheme] (s : (auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary)
    (t : ℕ) (ht : t ≤ s.length) :
    schemeSheafDef_14 ((auxDef_6590 hres hno T j hj s hpr aux_sym_1068).schemeDef_142 t)
      (AlgebraicGeometry.Scheme.Hom.ker
        (sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr t)) := by
  have h_step_15035 : j < ((schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
      (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr).aux_sym_5934 T.boundary t).length := by
    rw [AuxStruct155.eq_of_scheme_sheaf_lem_80]; omega
  have htS : t ≤ (AuxNs3839.aux_decl_829 s).toAuxStruct155.length := by
    rw [AuxNs3839.aux_eq_lem_11218]; exact ht
  have aux_sym_5181 : AlgebraicGeometry.Scheme.Hom.ker
      (schemeDef_104 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr t) =
      ((schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr).aux_sym_5934 T.boundary t).get
          ⟨j, h_step_15035⟩ :=
    scheme_of_sheaf_list_lem_3 (T.boundary.get ⟨j, hj⟩).subschemeι
      (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr T.boundary j hj
      (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _).symm t htS h_step_15035
  have aux_sym_7917 : (auxDef_6590 hres hno T j hj s hpr aux_sym_1068).boundary t =
      (schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr).aux_sym_5934 T.boundary t := by
    rw [AuxNs3839.aux_eq_lem_1314, AuxStruct155.aux_eq_lem_11184]
    exact rfl
  have aux_sym_7039 : (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).length =
      s.toAuxStruct71.length := by
    have hh := eq_of_scheme_lem_520 (T.boundary.get ⟨j, hj⟩).subschemeι
      (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr
    rw [AuxNs3839.aux_eq_lem_11218] at hh
    exact hh
  have h_step_6761 : t ≤ (auxDef_6590 hres hno T j hj s hpr aux_sym_1068).toAuxStruct71.length := by
    rw [AuxNs3839.aux_eq_lem_10399, AuxStruct155.aux_eq_lem_13671, aux_sym_7039]
    exact ht
  have h_step_52795 := AuxNs4161.aux_lem_32185 aux_lem_22218 hV
    (auxDef_6590 hres hno T j hj s hpr aux_sym_1068) t h_step_6761
  have key : AlgebraicGeometry.Scheme.Hom.ker
      (schemeDef_104 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr t) ∈
      (schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr).aux_sym_5934 T.boundary t := by
    rw [aux_sym_5181]
    exact List.getElem_mem _
  have aux_sym_4295 : AlgebraicGeometry.Scheme.Hom.ker
      (schemeDef_104 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr t) ∈
      (auxDef_6590 hres hno T j hj s hpr aux_sym_1068).boundary t := by
    rw [aux_sym_7917]
    exact key
  exact ((iff_of_scheme_sheaf_lem_39 _ _).mp h_step_52795).1 _ aux_sym_4295

end aux_sym_694

end AuxNs6572

end
