import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheaf
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafList11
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

private theorem of_scheme_lem_177 {S X : Scheme.{u}} (ι : S ⟶ X) [IsClosedImmersion ι]
    (B : AuxStruct71 S) (B' : AuxStruct71 X)
    (h : AuxNs6746 ι (AuxStruct155.auxDef_8343 B).auxDef_203 B') : AuxNs6746 ι B B' := by
  unfold AuxNs6746 at h ⊢
  simp only [AuxStruct155.aux_eq_lem_15066] at h
  exact h

private theorem aux_lem_30577 (L : AuxNs588.{u}) {A B : AuxNs6492.{u}} (h : A = B) :
    HEq ((L A).toAuxStruct71) ((L B).toAuxStruct71) := by
  subst h
  exact HEq.rfl

theorem of_scheme_lem_469 {S X : Scheme.{u}} (ι : S ⟶ X)
    [IsClosedImmersion ι] (aux_sym_2288 : AuxStruct71 S) (B : AuxStruct71 X)
    (hBS : aux_sym_2288.length = 0) (hB : B.length = 0) :
    AuxNs6746 ι aux_sym_2288 B := by
  have key : ∀ i : ℕ, i ≤ aux_sym_2288.length → i = 0 := by
    intro i hi
    omega
  unfold AuxNs6746
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg aux_sym_2288.auxDef_136 (key i hi)) ≫ aux_sym_2288.isoZero.hom ≫ ι ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.auxDef_136 (key i hi)).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem of_scheme_lem_127 (T : AuxNs6492.{u}) (s : T.AuxNs274)
    {Y : Scheme.{u}} (ι : T.scheme ⟶ Y) [IsClosedImmersion ι] (B : AuxStruct71 Y)
    (h : AuxNs6746 ι (AuxNs3839.aux_decl_829 s).toAuxStruct155.auxDef_203 B) :
    AuxNs6746 ι s.toAuxStruct71 B := by
  rw [AuxNs3839.aux_eq_lem_9281] at h
  exact of_scheme_lem_177 ι s.toAuxStruct71 B h

namespace aux_sym_694

theorem comap_eq_of_sheaf_lem (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (aux_sym_6739 : T.ideal = schemeSheafDef_75 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    (aux_sym_694.sheafComapDef_5 T).comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
  unfold aux_sym_694.sheafComapDef_5
  rw [Scheme.IdealSheafData.comap_id, aux_sym_6739]
  exact comap_eq_of_scheme_sheaf_lem_158 _ J

theorem list_comap_lem_7 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((aux_sym_694.sheafListComapDef_2 T).eraseIdx j)) =
      List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (T.boundary.eraseIdx j) := by
  unfold aux_sym_694.sheafListComapDef_2
  have h1 : List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary
      = T.boundary := by
    simp [Scheme.IdealSheafData.comap_id]
  rw [h1]
  have hlen : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  rw [← hlen, List.take_length]

theorem list_comap_of_sheaf_lem_3 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (aux_sym_6739 : T.ideal = schemeSheafDef_75 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    aux_sym_694.auxDef_12070 T j hj =
      T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j)) := by
  have h1 := aux_sym_694.comap_eq_of_sheaf_lem T j hj J aux_sym_6739
  have h2 := aux_sym_694.list_comap_lem_7 T j hj
  unfold aux_sym_694.auxDef_12070 aux_sym_694.sheafListComapDef AuxNs6492.subst
  rw [h1, h2]

end aux_sym_694

theorem list_comap_of_sheaf_lem_4 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535, T.auxDef_9185 hft)
    (hj : j < T.boundary.length) (hm : T.mult = 1)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (h_step_16585 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).AuxNs91)
    (h_step_16058 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).dim < T.dim)
    (aux_sym_6739 : T.ideal = schemeSheafDef_75 (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    AuxNs6746 (T.boundary.get ⟨j, hj⟩).subschemeι
      (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j)))).toAuxStruct71
      ((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71 := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    aux_sym_694.aux_lem_10426 T hV
  by_cases hcs : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have hsub : (↑T.ideal.support : Set ↥T.scheme) ⊆ aux_sym_2398 T.ideal T.mult := by
      intro x hx
      rw [hm]
      exact (iff_of_sheaf_lem_5 T.ideal x).mpr hx
    rw [hcs] at hsub
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := Set.subset_empty_iff.mp hsub
    have h_step_24796 : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 T.ideal).mpr hsupp
    have h_step_47075 : J = ⊤ := by
      have h2 : (schemeSheafDef_75 (T.boundary.get ⟨j, hj⟩).subschemeι J).comap
          (T.boundary.get ⟨j, hj⟩).subschemeι = J :=
        comap_eq_of_scheme_sheaf_lem_158 (T.boundary.get ⟨j, hj⟩).subschemeι J
      rw [← aux_sym_6739, h_step_24796] at h2
      rw [← h2]
      simp
    have h0 : aux_sym_2398 (⊤ : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData) 1
        = (∅ : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      simp [sheaf_eq_lem_8]
    have h_step_45447 : aux_sym_2398
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).ideal
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).mult =
        (∅ : Set ↥(T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).scheme) := by
      rw [AuxNs6492.eq_of_scheme_sheaf_lem_15, AuxNs6492.eq_of_scheme_sheaf_lem_301, h_step_47075, hm]
      exact h0
    refine of_scheme_lem_469 _ _ _ ?_ ?_
    · exact hL.fld_2097 _ h_step_16585 (lt_of_lt_of_le h_step_16058 hdim) h_step_45447
    · exact aux_eq_zero_lem_1209 hres n L j T hV hdim hO
        (hD hV.fld_2769) hj hcs
  · have h_step_50591 : aux_sym_694.schemeSheafDef_33 T j hj = ⊤ :=
      h_step_46701.aux_sym_7108 T hV j hj J hm h_step_16585 aux_sym_6739
    rcases aux_sym_694.aux_sym_8044 hres h_step_46701 L j T hV hj hO
        (hD hV.fld_2769) hcs with
      ⟨-, hpr, h_step_40862, aux_sym_5024⟩ | ⟨aux_sym_8036, -⟩
    · have hT : aux_sym_694.auxDef_12070 T j hj =
          T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)) :=
        aux_sym_694.list_comap_of_sheaf_lem_3 T j hj J aux_sym_6739
      have h_step_51771 : HEq ((L (aux_sym_694.auxDef_12070 T j hj)).toAuxStruct71)
          ((L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toAuxStruct71) := aux_lem_30577 L hT
      have hE : (L (aux_sym_694.auxDef_12070 T j hj)).toAuxStruct71 =
          (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toAuxStruct71 := eq_of_heq h_step_51771
      rw [aux_lem_4901, aux_sym_5024 h_step_40862, ← hE,
        AuxStruct155.aux_eq_lem_1208]
      have inst : IsClosedImmersion (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
      exact @of_scheme_lem_127 (aux_sym_694.auxDef_12070 T j hj)
        (L (aux_sym_694.auxDef_12070 T j hj)) T.scheme
        (T.boundary.get ⟨j, hj⟩).subschemeι inst _
        (of_scheme_lem_489 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 (L (aux_sym_694.auxDef_12070 T j hj))).toAuxStruct155
          hres aux_lem_30184 hpr)
    · exact absurd h_step_50591 aux_sym_8036

end AuxNs6572

end
