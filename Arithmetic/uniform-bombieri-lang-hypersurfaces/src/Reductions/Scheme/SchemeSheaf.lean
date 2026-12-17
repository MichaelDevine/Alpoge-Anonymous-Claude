import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem aux_lem_4901 (hres : AuxNs5746.{u})
    (L : AuxNs588.{u}) (j : ℕ) (T : AuxNs6492.{u}) :
    (auxDef_8794 hres).auxDef_9332 L j T =
      aux_sym_694.aux_sym_302 hres aux_lem_30184 T (fun S _ => L S) j := by
  rw [AuxNs4980.aux_eq_lem_16137]
  rfl

private theorem nonempty_of_scheme_sheaf_lem_8 {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsClosedImmersion f) (J : X.IdealSheafData)
    (h : ((J.support : Set ↥X)).Nonempty) :
    (((schemeSheafDef_75 f J).support : Set ↥Y)).Nonempty := by
  have := hf
  obtain ⟨x, hx⟩ := h
  have hmem : x ∈ Set.range ⇑J.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact hx
  obtain ⟨z, -⟩ := hmem
  refine ⟨(J.subschemeι ≫ f) z, ?_⟩
  rw [eq_of_scheme_sheaf_lem_244, Scheme.Hom.support_ker]
  exact subset_closure (Set.mem_range_self z)

theorem aux_sym_694.aux_sym_8044 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (L : AuxNs588.{u}) (j : ℕ) (T : AuxNs6492.{u})
    [IsNoetherian T.scheme]
    (hV : T.AuxNs91) (hj : j < T.boundary.length) (hO : T.auxDef_7325)
    (hD : T.auxDef_9185 hV.fld_2769)
    (hcs : aux_sym_2398 T.ideal T.mult ≠ (∅ : Set ↥T.scheme)) :
    (aux_sym_694.schemeSheafDef_33 T j hj = ⊤ ∧
        ∃ hpr : (AuxNs3839.aux_decl_829
            (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155.schemeDef_140,
          ∃ h_step_15528 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)
                (L (aux_sym_694.auxDef_12070 T j hj)) hpr).AuxNs5738
              T.aux_sym_535 T.ideal T.mult T.boundary,
            ∀ aux_sym_1068 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)
                (L (aux_sym_694.auxDef_12070 T j hj)) hpr).AuxNs5738
              T.aux_sym_535 T.ideal T.mult T.boundary,
              aux_sym_694.aux_sym_302 hres aux_lem_30184 T (fun S _ => L S) j =
                ((aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                    (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)
                    (L (aux_sym_694.auxDef_12070 T j hj)) hpr).schemeSheafListDef_44
                  T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183) ∨
      (aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ ∧
        ∃ hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj),
          ∃ hpr : (AuxNs3839.aux_decl_829
              (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155.schemeDef_140,
            ∃ h_step_15528 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                  (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)
                  (L (aux_sym_694.auxDef_6088 T j hj)) hpr)).AuxNs5738
                T.aux_sym_535 T.ideal T.mult T.boundary,
              ∀ aux_sym_1068 : (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                  (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)
                  (L (aux_sym_694.auxDef_6088 T j hj)) hpr)).AuxNs5738
                T.aux_sym_535 T.ideal T.mult T.boundary,
                aux_sym_694.aux_sym_302 hres aux_lem_30184 T (fun S _ => L S) j =
                  ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                      (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
                        (aux_sym_694.sheafComapDef T j hj)
                        (aux_sym_694.sheafListComapDef_6 T j hj)
                        (L (aux_sym_694.auxDef_6088 T j hj)) hpr)).schemeSheafListDef_44
                    T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183) := by
  have h_step_22841 : (aux_sym_2398 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
  by_cases aux_sym_5944 : aux_sym_694.schemeSheafDef_33 T j hj = ⊤
  · have hvalid := h_step_46701.fld_2452 T hV hO hD j hj aux_sym_5944
    have hpr : (AuxNs3839.aux_decl_829
        (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155.schemeDef_140 :=
      h_step_46701.fld_1606 (aux_sym_694.auxDef_12070 T j hj) hvalid hvalid.one_le_mult
        (L (aux_sym_694.auxDef_12070 T j hj))
    refine Or.inl ⟨aux_sym_5944, hpr,
      h_step_46701.fld_1028 T hV hO hD j hj aux_sym_5944 hvalid
        (L (aux_sym_694.auxDef_12070 T j hj)) hpr, ?_⟩
    intro aux_sym_1068
    exact aux_sym_694.aux_lem_29102 hres
      aux_lem_30184 T (fun S _ => L S) j hj hcs aux_sym_5944
      ⟨h_step_46701.aux_sym_2603 T hV h_step_22841 j hj (aux_sym_694.sheafComapDef_5 T)
        (aux_sym_694.sheafListComapDef_2 T), inferInstance⟩ hpr aux_sym_1068
  · have hb := h_step_46701.aux_sym_7963 T hV j hj
    have hvalid := h_step_46701.fld_1679 T hV hO hD j hj aux_sym_5944
    have hpr : (AuxNs3839.aux_decl_829
        (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155.schemeDef_140 :=
      h_step_46701.fld_1606 (aux_sym_694.auxDef_6088 T j hj) hvalid hvalid.one_le_mult
        (L (aux_sym_694.auxDef_6088 T j hj))
    refine Or.inr ⟨aux_sym_5944, hb, hpr,
      h_step_46701.fld_2722 T hV hO hD j hj aux_sym_5944 hb hvalid
        (L (aux_sym_694.auxDef_6088 T j hj)) hpr, ?_⟩
    intro aux_sym_1068
    exact aux_sym_694.aux_lem_23825 hres
      aux_lem_30184 T (fun S _ => L S) j hj hcs aux_sym_5944 hb
      ⟨h_step_46701.aux_sym_2603 T hV h_step_22841 j hj (aux_sym_694.sheafComapDef T j hj)
        (aux_sym_694.sheafListComapDef_6 T j hj), inferInstance⟩ hpr aux_sym_1068

theorem aux_sym_694.aux_lt_lem_145 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (hD : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length) :
    ∀ i < (aux_sym_694.aux_sym_302 hres aux_lem_30184 T
        (fun S _ => L S) j).length,
      (((aux_sym_694.aux_sym_302 hres aux_lem_30184 T
          (fun S _ => L S) j).center i).support :
        Set ↥((aux_sym_694.aux_sym_302 hres aux_lem_30184 T
          (fun S _ => L S) j).auxDef_136 i)).Nonempty := by
  have := aux_sym_694.aux_lem_10426 T hV
  by_cases hcs : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [aux_sym_694.aux_eq_lem_8611 hres aux_lem_30184 T
      (fun S _ => L S) j hj hcs]
    intro i hi
    rw [eq_zero_of_scheme_sheaf_lem_3] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · have h_step_22841 : (aux_sym_2398 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hcs
    rcases aux_sym_694.aux_sym_8044 hres h_step_46701 L j T hV hj hO hD hcs with
      ⟨aux_sym_5944, hpr, aux_sym_1068, heq⟩ | ⟨aux_sym_5944, hb, hpr, aux_sym_1068, heq⟩
    · have hvalid := h_step_46701.fld_2452 T hV hO hD j hj aux_sym_5944
      have h_step_12620 : (aux_sym_694.auxDef_12070 T j hj).dim < n :=
        lt_of_lt_of_le (h_step_46701.aux_sym_2603 T hV h_step_22841 j hj
          (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)) hdim
      have hlen : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)
          (L (aux_sym_694.auxDef_12070 T j hj)) hpr).length
          = (L (aux_sym_694.auxDef_12070 T j hj)).length := by
        have h := eq_of_scheme_lem_520 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155
          hres aux_lem_30184 hpr
        calc (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
              (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)
              (L (aux_sym_694.auxDef_12070 T j hj)) hpr).length
            = (AuxNs3839.aux_decl_829
                (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155.length := h
          _ = (L (aux_sym_694.auxDef_12070 T j hj)).length :=
              AuxNs3839.aux_eq_lem_11218 _
      rw [heq aux_sym_1068]
      intro i hi
      rw [AuxNs3839.aux_eq_lem_10399, AuxStruct155.aux_eq_lem_13671, hlen] at hi
      have h_step_12407 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
            (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)
            (L (aux_sym_694.auxDef_12070 T j hj)) hpr).center i
          = schemeSheafDef_75 (schemeDef_104 (T.boundary.get ⟨j, hj⟩).subschemeι
              (AuxNs3839.aux_decl_829
                (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155
              hres aux_lem_30184 hpr i)
            ((L (aux_sym_694.auxDef_12070 T j hj)).center i) := by
        have h := of_scheme_lem_295 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155
          hres aux_lem_30184 hpr i
        simp only [AuxNs3839.aux_eq_lem_11563] at h
        exact h
      simp only [AuxNs3839.aux_eq_lem_8556, AuxStruct155.aux_eq_lem_13487, h_step_12407]
      exact nonempty_of_scheme_sheaf_lem_8 _
        (of_scheme_lem_12 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155
          hres aux_lem_30184 hpr i) _
        (hL.center_nonempty (aux_sym_694.auxDef_12070 T j hj) hvalid h_step_12620 i hi)
    · have hvalid := h_step_46701.fld_1679 T hV hO hD j hj aux_sym_5944
      have h_step_12620 : (aux_sym_694.auxDef_6088 T j hj).dim < n :=
        lt_of_lt_of_le (h_step_46701.aux_sym_2603 T hV h_step_22841 j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)) hdim
      have hlen : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)
          (L (aux_sym_694.auxDef_6088 T j hj)) hpr).length
          = (L (aux_sym_694.auxDef_6088 T j hj)).length := by
        have h := eq_of_scheme_lem_520 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155
          hres aux_lem_30184 hpr
        calc (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
              (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)
              (L (aux_sym_694.auxDef_6088 T j hj)) hpr).length
            = (AuxNs3839.aux_decl_829
                (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155.length := h
          _ = (L (aux_sym_694.auxDef_6088 T j hj)).length :=
              AuxNs3839.aux_eq_lem_11218 _
      rw [heq aux_sym_1068]
      intro i hi
      rw [AuxNs3839.aux_eq_lem_10399, AuxStruct155.aux_eq_lem_13671,
        AuxStruct155.aux_eq_lem_6169, hlen] at hi
      simp only [AuxNs3839.aux_eq_lem_8556, AuxStruct155.aux_eq_lem_13487]
      cases i with
      | zero =>
        rw [AuxStruct155.aux_eq_lem_579]
        refine Set.nonempty_iff_ne_empty.mpr ?_
        intro hE
        exact aux_sym_5944 ((Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 _).mpr hE)
      | succ k =>
        rw [AuxStruct155.aux_eq_lem_362]
        have hk : k < (L (aux_sym_694.auxDef_6088 T j hj)).length := Nat.lt_of_succ_lt_succ hi
        have h_step_12407 : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
              (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)
              (L (aux_sym_694.auxDef_6088 T j hj)) hpr).center k
            = schemeSheafDef_75 (schemeDef_104 (T.boundary.get ⟨j, hj⟩).subschemeι
                (AuxNs3839.aux_decl_829
                  (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155
                hres aux_lem_30184 hpr k)
              ((L (aux_sym_694.auxDef_6088 T j hj)).center k) := by
          have h := of_scheme_lem_295 (T.boundary.get ⟨j, hj⟩).subschemeι
            (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155
            hres aux_lem_30184 hpr k
          simp only [AuxNs3839.aux_eq_lem_11563] at h
          exact h
        rw [h_step_12407]
        exact nonempty_of_scheme_sheaf_lem_8 _
          (of_scheme_lem_12 (T.boundary.get ⟨j, hj⟩).subschemeι
            (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155
            hres aux_lem_30184 hpr k) _
          (hL.center_nonempty (aux_sym_694.auxDef_6088 T j hj) hvalid h_step_12620 k hk)

theorem aux_sym_694.aux_le_lem_8963 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (n : ℕ) (L : AuxNs588.{u}) (j : ℕ) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (hO : T.auxDef_7325)
    (hD : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length) :
    ∀ i ≤ (aux_sym_694.aux_sym_302 hres aux_lem_30184 T (fun S _ => L S) j).length,
      ∀ x : ↥((aux_sym_694.aux_sym_302 hres aux_lem_30184 T
          (fun S _ => L S) j).auxDef_136 i),
        aux_sym_9990 ((aux_sym_694.aux_sym_302 hres aux_lem_30184 T
          (fun S _ => L S) j).ideal i) x ≤ (T.mult : ℕ∞) := by
  have := aux_sym_694.aux_lem_10426 T hV
  by_cases hcs : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · rw [aux_sym_694.aux_eq_lem_8611 hres aux_lem_30184 T
      (fun S _ => L S) j hj hcs]
    intro i hi x
    rw [eq_zero_of_scheme_sheaf_lem_3] at hi
    have aux_sym_8999 : i = 0 := Nat.le_zero.mp hi
    subst aux_sym_8999
    have aux_sym_8526 : (schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary).ideal 0
        = T.ideal := by
      rw [AuxNs4161.aux_sym_3230]
      exact Scheme.IdealSheafData.comap_id _
    rw [aux_sym_8526]
    exact (T.aux_iff_lem_225.mp hO) x
  · rcases aux_sym_694.aux_sym_8044 hres h_step_46701 L j T hV hj hO hD hcs with
      ⟨aux_sym_5944, hpr, aux_sym_1068, heq⟩ | ⟨aux_sym_5944, hb, hpr, aux_sym_1068, heq⟩
    · have hvalid := h_step_46701.fld_2452 T hV hO hD j hj aux_sym_5944
      have hlen : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)
          (L (aux_sym_694.auxDef_12070 T j hj)) hpr).length
          = (L (aux_sym_694.auxDef_12070 T j hj)).length := by
        have h := eq_of_scheme_lem_520 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155
          hres aux_lem_30184 hpr
        calc (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
              (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T)
              (L (aux_sym_694.auxDef_12070 T j hj)) hpr).length
            = (AuxNs3839.aux_decl_829
                (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155.length := h
          _ = (L (aux_sym_694.auxDef_12070 T j hj)).length :=
              AuxNs3839.aux_eq_lem_11218 _
      rw [heq aux_sym_1068]
      intro i hi x
      rw [AuxNs3839.aux_eq_lem_10399, AuxStruct155.aux_eq_lem_13671, hlen] at hi
      simp only [AuxNs3839.aux_eq_lem_8688, AuxStruct155.aux_eq_lem_14326]
      exact h_step_46701.fld_1084 T hV hO hD j hj aux_sym_5944 hvalid
        (L (aux_sym_694.auxDef_12070 T j hj)) hpr i hi x
    · have hvalid := h_step_46701.fld_1679 T hV hO hD j hj aux_sym_5944
      have hlen : (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
          (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)
          (L (aux_sym_694.auxDef_6088 T j hj)) hpr).length
          = (L (aux_sym_694.auxDef_6088 T j hj)).length := by
        have h := eq_of_scheme_lem_520 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155
          hres aux_lem_30184 hpr
        calc (aux_sym_694.sheafListDef_11 hres aux_lem_30184 T j hj
              (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj)
              (L (aux_sym_694.auxDef_6088 T j hj)) hpr).length
            = (AuxNs3839.aux_decl_829
                (L (aux_sym_694.auxDef_6088 T j hj))).toAuxStruct155.length := h
          _ = (L (aux_sym_694.auxDef_6088 T j hj)).length :=
              AuxNs3839.aux_eq_lem_11218 _
      rw [heq aux_sym_1068]
      intro i hi x
      rw [AuxNs3839.aux_eq_lem_10399, AuxStruct155.aux_eq_lem_13671,
        AuxStruct155.aux_eq_lem_6169, hlen] at hi
      simp only [AuxNs3839.aux_eq_lem_8688, AuxStruct155.aux_eq_lem_14326]
      exact h_step_46701.fld_2032 T hV hO hD j hj aux_sym_5944 hb hvalid
        (L (aux_sym_694.auxDef_6088 T j hj)) hpr i hi x

theorem aux_eq_zero_lem_1209 (hres : AuxNs5746.{u})
    (n : ℕ) (L : AuxNs588.{u}) (j : ℕ) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (h_step_7343 : T.dim ≤ n) (h_step_6639 : T.auxDef_7325)
    (h_step_29706 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
    (hcs : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ((auxDef_8794 hres).auxDef_9332 L j T).length = 0 := by
  rw [aux_lem_4901,
    aux_sym_694.aux_eq_lem_8611 hres aux_lem_30184 T
      (fun S _ => L S) j hj hcs]
  exact eq_zero_of_scheme_sheaf_lem_3 T.aux_sym_535 T.ideal T.mult T.boundary

theorem aux_lt_lem_1222 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (hD : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length) :
    ∀ i < ((auxDef_8794 hres).auxDef_9332 L j T).length,
      ((((auxDef_8794 hres).auxDef_9332 L j T).center i).support :
        Set ↥(((auxDef_8794 hres).auxDef_9332 L j T).auxDef_136 i)).Nonempty := by
  rw [aux_lem_4901]
  exact aux_sym_694.aux_lt_lem_145 hres h_step_46701 n L O hL j T hV hdim hO hD hj

theorem aux_le_lem_1615 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (n : ℕ) (L : AuxNs588.{u}) (j : ℕ) (T : AuxNs6492.{u})
    (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (hD : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length) :
    ∀ i ≤ ((auxDef_8794 hres).auxDef_9332 L j T).length,
      ∀ x : ↥(((auxDef_8794 hres).auxDef_9332 L j T).auxDef_136 i),
        aux_sym_9990 (((auxDef_8794 hres).auxDef_9332 L j T).ideal i) x ≤ (T.mult : ℕ∞) := by
  rw [aux_lem_4901]
  exact aux_sym_694.aux_le_lem_8963 hres h_step_46701 n L j T hV hdim hO hD hj

end AuxNs6572

end
