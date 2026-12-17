import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq11
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafListEq
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace aux_sym_694

theorem scheme_eq_of_sheaf_comap_lem
    {S X : Scheme.{u}} (ι : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion ι]
    (J : X.IdealSheafData) (m : ℕ) (h : aux_sym_2398 (J.comap ι) m = ∅) :
    aux_sym_2398 J m ∩ (↑(Scheme.Hom.ker ι).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx aux_sym_5181
  have aux_sym_446 : IsClosed (Set.range ⇑ι.base) :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding ι).isClosed_range
  have hx1 : x ∈ closure (Set.range ⇑ι.base) := by
    rw [Scheme.Hom.support_ker ι] at aux_sym_5181
    exact aux_sym_5181
  rw [aux_sym_446.closure_eq] at hx1
  obtain ⟨y, hy⟩ := hx1
  have hxo : (m : ℕ∞) ≤ aux_sym_9990 J x := hx
  have h3 : (m : ℕ∞) ≤ aux_sym_9990 (J.comap ι) y := by
    refine le_trans ?_ (comap_le_of_scheme_sheaf_lem_20 ι J y)
    rw [hy]
    exact hxo
  have h4 : y ∈ aux_sym_2398 (J.comap ι) m := h3
  rw [h] at h4
  exact h4

theorem aux_sym_8913
    (hres : AuxNs5746.{u}) (hno : schemeSheafDef_62.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (s : (auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_2075 : ∀ i < s.length,
      ∃ B : ((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).obj
          (i + 1)).IdealSheafData,
        schemeSheafComapDef_21
            ((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).map i)
            ((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).center i) ^ T.mult *
            B =
          (((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4
              (sheafComapDef_5 T) T.mult i).comap
            ((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).map i)))
    (hempty : aux_sym_2398 (s.ideal s.length) T.mult = ∅) :
    aux_sym_2398
          ((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4
            T.ideal T.mult s.length)
          T.mult ∩
        (↑(Scheme.Hom.ker
              (sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr
                s.length)).support :
          Set ↥((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).obj s.length)) =
      ∅ := by
  have aux_sym_8526 : sheafComapDef_5 T = T.ideal := by
    show T.ideal.comap (CategoryStruct.id T.scheme) = T.ideal
    simp
  have hcomap := comap_of_sheaf_lem_7 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T)
    s hpr s.length le_rfl aux_sym_2075
  have h_step_30569 :
      (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4
          T.ideal T.mult s.length =
        (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4
          (sheafComapDef_5 T) T.mult s.length :=
    congrArg
      (fun I => (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4
        I T.mult s.length) aux_sym_8526.symm
  refine scheme_eq_of_sheaf_comap_lem
    (sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr s.length) _ T.mult ?_
  rw [h_step_30569, hcomap]
  exact hempty

theorem aux_sym_9831
    (hres : AuxNs5746.{u}) (hno : schemeSheafDef_62.{u})
    (T : AuxNs6492.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length)
    (hb : AuxNs5124 (CategoryStruct.id T.scheme) (schemeSheafDef_33 T j hj))
    (s : (auxDef_6088 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (aux_sym_2075 : ∀ i < s.length,
      ∃ B : ((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).obj
          (i + 1)).IdealSheafData,
        schemeSheafComapDef_21
            ((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).map i)
            ((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).center i) ^
              T.mult * B =
          (((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).schemeSheafComapDef_4
              (sheafComapDef T j hj) T.mult i).comap
            ((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).map i)))
    (aux_sym_3753 :
      (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
            (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4
          T.ideal T.mult 1 =
        (sheafComapDef T j hj).comap
          (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).isoZero.hom)
    (hempty : aux_sym_2398 (s.ideal s.length) T.mult = ∅) :
    aux_sym_2398
          ((AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb
                (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s
                  hpr)).schemeSheafComapDef_4
            T.ideal T.mult (s.length + 1))
          T.mult ∩
        (↑(Scheme.Hom.ker
              (sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr
                s.length)).support :
          Set ↥((sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr).obj
            s.length)) =
      ∅ := by
  have h1 := AuxStruct155.eq_of_scheme_sheaf_lem_293 (schemeSheafDef_33 T j hj) hb
    (sheafListDef_11 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr)
    T.ideal (sheafComapDef T j hj) T.mult aux_sym_3753 s.length
  have h2 := comap_of_sheaf_lem_7 hres hno T j hj (sheafComapDef T j hj)
    (sheafListComapDef_6 T j hj) s hpr s.length le_rfl aux_sym_2075
  refine scheme_eq_of_sheaf_comap_lem
    (sheafListDef_3 hres hno T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj) s hpr s.length)
    _ T.mult ?_
  rw [h1, h2]
  exact hempty

end aux_sym_694

end AuxNs6572
