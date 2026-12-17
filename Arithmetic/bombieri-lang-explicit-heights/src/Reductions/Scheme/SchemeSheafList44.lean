import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Classical

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

noncomputable abbrev sheafComapDef_5 (T : AuxNs6492.{u}) : T.scheme.IdealSheafData :=
  T.ideal.comap (𝟙 T.scheme)

noncomputable abbrev sheafListComapDef_2 (T : AuxNs6492.{u}) : List T.scheme.IdealSheafData :=
  T.boundary.map (fun D => D.comap (𝟙 T.scheme))

@[simp]
theorem aux_eq_lem_6321 (T : AuxNs6492.{u}) : sheafListComapDef_2 T = T.boundary := by
  simp [sheafListComapDef_2]

noncomputable abbrev sheafComapDef (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  aux_decl_96 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
    (schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) T.mult

noncomputable abbrev sheafListComapDef_6 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List T.scheme.IdealSheafData :=
  (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
      (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) ++
    [schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)]

noncomputable def sheafListDef (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (hdn : (sheafListComapDef T j hj I₀ E₀).dim < T.dim ∧ AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (AuxNs3839.aux_decl_829
      (alg (sheafListComapDef T j hj I₀ E₀) hdn.1)).toAuxStruct155.schemeDef_140) :
    AuxStruct155 T.scheme :=
  letI := hdn.2
  schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 (alg (sheafListComapDef T j hj I₀ E₀) hdn.1)).toAuxStruct155
    hres hno hpr

theorem scheme_subset_lem_2 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}) :
    schemeSheafDef_33 T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) :=
  scheme_subset_lem_3 T j hj h

theorem aux_eq_lem_8789 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}) :
    schemeSheafDef_33 T j hj = ⊤ :=
  aux_eq_lem_3235 T j hj h

theorem aux_lem_29102 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : aux_sym_2398 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (aux_sym_5944 : schemeSheafDef_33 T j hj = ⊤)
    (hdn : (sheafListComapDef T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (AuxNs3839.aux_decl_829 (alg (sheafListComapDef T j hj (sheafComapDef_5 T)
      (sheafListComapDef_2 T)) hdn.1)).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (sheafListDef hres hno T alg j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) hdn hpr).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary) :
    aux_sym_302 hres hno T alg j =
      ((sheafListDef hres hno T alg j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) hdn hpr).schemeSheafListDef_44
        T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183 := by
  have := hdn.2
  refine (comap_lem_22 hres hno T alg j hj hcs aux_sym_5944).trans ?_
  exact of_sheaf_list_lem_31 hres hno T alg j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) id
    hdn.1 hpr aux_sym_1068

theorem aux_lem_23825 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) (hj : j < T.boundary.length)
    (hcs : aux_sym_2398 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (aux_sym_5944 : schemeSheafDef_33 T j hj ≠ ⊤)
    (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj))
    (hdn : (sheafListComapDef T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)
    (hpr : (AuxNs3839.aux_decl_829
      (alg (sheafListComapDef T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj))
        hdn.1)).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
        (sheafListDef hres hno T alg j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)
          hdn hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    aux_sym_302 hres hno T alg j =
      ((AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
          (sheafListDef hres hno T alg j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)
            hdn hpr)).schemeSheafListDef_44
        T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183 := by
  have := hdn.2
  refine (comap_lem_26 hres hno T alg j hj hcs aux_sym_5944 hb).trans ?_
  exact of_sheaf_list_lem_31 hres hno T alg j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)
    (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb) hdn.1 hpr aux_sym_1068

end aux_sym_694

end AuxNs6572
