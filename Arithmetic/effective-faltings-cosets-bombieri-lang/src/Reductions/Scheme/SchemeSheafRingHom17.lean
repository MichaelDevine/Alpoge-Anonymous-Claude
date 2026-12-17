import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafRingHom10
import Reductions.Scheme.SchemeSheafComapEq14
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom11
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafListEq20
import Reductions.Scheme.SchemeSheafContinuousEq
import Reductions.Scheme.SchemeSheafFinsetDefs5
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace aux_sym_694

private theorem of_scheme_lem_76 {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Smooth g := inferInstance

private theorem aux_surjective_lem_32 {A B : Scheme.{u}} (g : A ⟶ B) [IsIso g] :
    AlgebraicGeometry.Surjective g := inferInstance

private theorem comap_eq_of_scheme_sheaf_lem_124 {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (I : X.IdealSheafData) : I.comap a = I.comap b := by
  rw [h]

private theorem sheaf_list_eq_of_scheme_lem_10 {X Y W : Scheme.{u}} (a : W ⟶ Y) (b : Y ⟶ X)
    (M : List X.IdealSheafData) :
    List.map (fun D : Y.IdealSheafData => D.comap a)
        (List.map (fun D : X.IdealSheafData => D.comap b) M)
      = List.map (fun D : X.IdealSheafData => D.comap (a ≫ b)) M := by
  induction M with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons]
      rw [← Scheme.IdealSheafData.comap_comp, ih]

private theorem sheaf_list_eq_of_scheme_lem_6 {X W : Scheme.{u}} {a b : W ⟶ X} (h : a = b)
    (M : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a) M
      = List.map (fun D : X.IdealSheafData => D.comap b) M := by
  rw [h]

private theorem of_scheme_sheaf_lem_44 {X : Scheme.{u}} {A B B' : List X.IdealSheafData}
    (h : AuxNs6492.AuxNs1775 A B) (hB : B = B') : AuxNs6492.AuxNs1775 A B' :=
  hB ▸ h

private theorem of_sheaf_ring_hom_lem_6 (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] (f : T.base →+* K)
    (Z : (T.aux_sym_125 K f).scheme.IdealSheafData)
    (aux_sym_5944 : Z = (T.boundary.get ⟨j, hj⟩).comap (ringHomDef_27 T K f)) :
    IsPullback (auxDef_10928 (ringHomDef_27 T K f) (T.boundary.get ⟨j, hj⟩) Z aux_sym_5944)
      (Z.subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535)
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535)
      (schemeRingHomDef_25 T.base K f) := by
  have h2 : IsPullback (ringHomDef_27 T K f) ((T.aux_sym_125 K f).aux_sym_535) T.aux_sym_535
      (schemeRingHomDef_25 T.base K f) := IsPullback.of_hasPullback _ _
  exact (aux_sym_9626 _ _ (ringHomDef_27 T K f)
    (T.boundary.get ⟨j, hj⟩) Z aux_sym_5944).paste_vert h2

theorem sheaf_list_exists_of_ring_hom_lem (T : AuxNs6492.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData) (h_step_34832 : j < E'.length)
    (h_step_29053 : E'.get ⟨j, h_step_34832⟩ = (T.boundary.get ⟨j, hj⟩).comap (ringHomDef_27 T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_21666 : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_20238 : I₀' = I₀.comap (ringHomDef_27 T K f))
    (h_step_4528 : AuxNs6492.AuxNs1775 (List.take (E'.length - 1) (h_step_21666.eraseIdx j))
      (List.map (fun D => D.comap (ringHomDef_27 T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))) :
    ∃ (E'' : List ((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).scheme.IdealSheafData)
      (e : (E'.get ⟨j, h_step_34832⟩).subscheme ⟶ ((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).scheme),
      AlgebraicGeometry.Smooth e ∧
      AlgebraicGeometry.Surjective e ∧
      AuxNs6492.AuxNs1775 E'' ((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).boundary ∧
      e ≫ CategoryTheory.Limits.pullback.fst (sheafListComapDef T j hj I₀ E₀).aux_sym_535
            (schemeRingHomDef_25 (sheafListComapDef T j hj I₀ E₀).base K f) =
          schemeSheafListDef_3 T j hj I₀ E₀ (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f)
            (E'.get ⟨j, h_step_34832⟩) h_step_29053 ∧
      e ≫ (((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').aux_sym_535 =
          (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535 ∧
      AuxNs6492.AuxNs1775
        (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_21666.eraseIdx j)))
        (List.map (fun D => D.comap e) E'') ∧
      (((T.aux_sym_125 K f).subst (E'.get ⟨j, h_step_34832⟩).subscheme
            ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535)
            (I₀'.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
              (List.take (E'.length - 1) (h_step_21666.eraseIdx j)))).AuxNs91 →
          (((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').AuxNs91) ∧
      (((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').dim =
        ((T.aux_sym_125 K f).subst (E'.get ⟨j, h_step_34832⟩).subscheme
            ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535)
            (I₀'.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
            (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
              (List.take (E'.length - 1) (h_step_21666.eraseIdx j)))).dim := by
  classical
  subst h_step_20238
  have hsq : IsPullback
      (auxDef_10928 (ringHomDef_27 T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) h_step_29053)
      ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535)
      (sheafListComapDef T j hj I₀ E₀).aux_sym_535
      (schemeRingHomDef_25 (sheafListComapDef T j hj I₀ E₀).base K f) :=
    of_sheaf_ring_hom_lem_6 T j hj K f (E'.get ⟨j, h_step_34832⟩) h_step_29053
  have hQ : IsPullback
      (CategoryTheory.Limits.pullback.fst (sheafListComapDef T j hj I₀ E₀).aux_sym_535
        (schemeRingHomDef_25 (sheafListComapDef T j hj I₀ E₀).base K f))
      (CategoryTheory.Limits.pullback.snd (sheafListComapDef T j hj I₀ E₀).aux_sym_535
        (schemeRingHomDef_25 (sheafListComapDef T j hj I₀ E₀).base K f))
      (sheafListComapDef T j hj I₀ E₀).aux_sym_535
      (schemeRingHomDef_25 (sheafListComapDef T j hj I₀ E₀).base K f) :=
    IsPullback.of_hasPullback _ _
  obtain ⟨aux_sym_2758, hfst, hsnd, h_step_1022, h_step_32498⟩ :
      ∃ aux_sym_2758 : _ ≅ _,
        aux_sym_2758.hom ≫ CategoryTheory.Limits.pullback.fst (sheafListComapDef T j hj I₀ E₀).aux_sym_535
              (schemeRingHomDef_25 (sheafListComapDef T j hj I₀ E₀).base K f) =
            auxDef_10928 (ringHomDef_27 T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_step_34832⟩) h_step_29053 ∧
          aux_sym_2758.hom ≫ CategoryTheory.Limits.pullback.snd (sheafListComapDef T j hj I₀ E₀).aux_sym_535
              (schemeRingHomDef_25 (sheafListComapDef T j hj I₀ E₀).base K f) =
            (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535 ∧
          aux_sym_2758.inv ≫ auxDef_10928 (ringHomDef_27 T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_step_34832⟩) h_step_29053 =
            CategoryTheory.Limits.pullback.fst (sheafListComapDef T j hj I₀ E₀).aux_sym_535
              (schemeRingHomDef_25 (sheafListComapDef T j hj I₀ E₀).base K f) ∧
          aux_sym_2758.inv ≫ ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535) =
            CategoryTheory.Limits.pullback.snd (sheafListComapDef T j hj I₀ E₀).aux_sym_535
              (schemeRingHomDef_25 (sheafListComapDef T j hj I₀ E₀).base K f) :=
    ⟨hsq.isoIsPullback _ _ hQ, hsq.isoIsPullback_hom_fst _ _ hQ,
      hsq.isoIsPullback_hom_snd _ _ hQ, hsq.isoIsPullback_inv_fst _ _ hQ,
      hsq.isoIsPullback_inv_snd _ _ hQ⟩
  have h_step_12867 : schemeSheafListDef_3 T j hj I₀ E₀ (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f)
        (E'.get ⟨j, h_step_34832⟩) h_step_29053
      = auxDef_10928 (ringHomDef_27 T K f) (T.boundary.get ⟨j, hj⟩)
          (E'.get ⟨j, h_step_34832⟩) h_step_29053 := rfl
  have hbe := comap_of_scheme_sheaf_lem_87 (ringHomDef_27 T K f) (T.boundary.get ⟨j, hj⟩)
      (E'.get ⟨j, h_step_34832⟩) h_step_29053 (List.take (T.boundary.length - 1) (E₀.eraseIdx j))
      (List.take (E'.length - 1) (h_step_21666.eraseIdx j)) h_step_4528
  refine ⟨List.map (fun D : (E'.get ⟨j, h_step_34832⟩).subscheme.IdealSheafData => D.comap aux_sym_2758.inv)
      (List.map (fun D : (T.aux_sym_125 K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι) (List.take (E'.length - 1) (h_step_21666.eraseIdx j))),
      aux_sym_2758.hom, ?_, ?_, ?_, hfst.trans h_step_12867.symm, hsnd, ?_, ?_,
      eq_of_scheme_lem_219 aux_sym_2758.symm⟩
  · exact of_scheme_lem_76 aux_sym_2758.hom
  · exact aux_surjective_lem_32 aux_sym_2758.hom
  · exact of_scheme_sheaf_lem_44 (AuxNs6492.AuxNs1775.aux_sym_254 aux_sym_2758.inv hbe)
      (((sheaf_list_eq_of_scheme_lem_10 aux_sym_2758.inv (auxDef_10928 (ringHomDef_27 T K f)
            (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) h_step_29053) _).trans
          (sheaf_list_eq_of_scheme_lem_6 h_step_1022 _)).trans
        (AuxNs6492.comap_of_ring_hom_lem_6 (sheafListComapDef T j hj I₀ E₀) K f).symm)
  · exact of_scheme_sheaf_lem_44 (AuxNs6492.AuxNs1775.aux_sym_169 _)
      (((sheaf_list_eq_of_scheme_lem_10 aux_sym_2758.hom aux_sym_2758.inv _).trans
          (sheaf_list_eq_of_scheme_lem_6 aux_sym_2758.hom_inv_id _)).trans (sheaf_list_eq_of_scheme_lem_16 _ _)).symm
  · intro hS
    have aux_sym_1515 := sheaf_comap_of_scheme_lem_2 aux_sym_2758.symm
      ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535)
      ((I₀.comap (ringHomDef_27 T K f)).comap (E'.get ⟨j, h_step_34832⟩).subschemeι) T.mult
      (List.map (fun D : (T.aux_sym_125 K f).scheme.IdealSheafData =>
        D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι) (List.take (E'.length - 1) (h_step_21666.eraseIdx j))) hS
    have hp : aux_sym_2758.symm.hom ≫ ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535)
        = ((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_535 := h_step_32498
    have s1 : (I₀.comap (ringHomDef_27 T K f)).comap (E'.get ⟨j, h_step_34832⟩).subschemeι
        = (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
            (auxDef_10928 (ringHomDef_27 T K f) (T.boundary.get ⟨j, hj⟩)
              (E'.get ⟨j, h_step_34832⟩) h_step_29053) :=
      (comap_eq_of_scheme_sheaf_lem_167 (ringHomDef_27 T K f) (T.boundary.get ⟨j, hj⟩)
        (E'.get ⟨j, h_step_34832⟩) h_step_29053 I₀).symm
    have hI : ((I₀.comap (ringHomDef_27 T K f)).comap
          (E'.get ⟨j, h_step_34832⟩).subschemeι).comap aux_sym_2758.symm.hom
        = ((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).ideal :=
      (congrArg (fun J : (E'.get ⟨j, h_step_34832⟩).subscheme.IdealSheafData => J.comap aux_sym_2758.symm.hom)
          s1).trans
        (((Scheme.IdealSheafData.comap_comp _ aux_sym_2758.symm.hom _).symm.trans
            (comap_eq_of_scheme_sheaf_lem_124 h_step_1022 _)).trans
          (AuxNs6492.comap_of_ring_hom_lem (sheafListComapDef T j hj I₀ E₀) K f).symm)
    exact of_list_lem_53 hp hI rfl rfl aux_sym_1515

end aux_sym_694

end AuxNs6572
