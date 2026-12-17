import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeComapLe
import Reductions.Scheme.SchemeSheafComapEq9
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafRingHom10
import Reductions.Scheme.SchemeSheaf
import Reductions.Scheme.SchemeSheafList18
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

namespace aux_sym_694

def sheafRingHomListDef (n : ℕ) (L : AuxNs588.{u}) : Prop :=
  ∀ (T : AuxNs6492.{u}), T.AuxNs91 → T.dim < n →
    ∀ (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E' →
      ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91 →
      ((T.aux_sym_125 K f).aux_sym_5079 E').dim < n →
      AuxNs1146 (ringHomDef_27 T K f)
        (L ((T.aux_sym_125 K f).aux_sym_5079 E')).toAuxStruct71 (L T).toAuxStruct71

def schemeSheafListDef_37 (n : ℕ) (L : AuxNs588.{u}) : Prop :=
  ∀ (T : AuxNs6492.{u}), T.AuxNs91 → T.dim < n →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h] [AlgebraicGeometry.Surjective h],
      h ≫ T.aux_sym_535 = q →
      ∀ (E' : List Y.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_1880 Y q h).boundary E' →
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
        ((T.aux_sym_1880 Y q h).aux_sym_5079 E').dim < n →
        AuxNs1146 h
          (L ((T.aux_sym_1880 Y q h).aux_sym_5079 E')).toAuxStruct71 (L T).toAuxStruct71

theorem aux_lem_18525 (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) : sheafRingHomListDef n L :=
  hL.fld_2766

theorem aux_lem_32853 (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) : schemeSheafListDef_37 n L :=
  hL.fld_1639

private theorem aux_lem_9738 (L : AuxNs588.{u}) {A B : AuxNs6492.{u}} (h : A = B) :
    HEq (L A).toAuxStruct71 (L B).toAuxStruct71 := by
  cases h; rfl

structure SchemeSheafRingHomStruct3 : Prop where
  comap_comap :
    ∀ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) (I : Z.IdealSheafData),
      (I.comap g).comap f = I.comap (f ≫ g)
  sheaf_ring_hom_ne_lem :
    ∀ (T : AuxNs6492.{u}) (K : Type u) [Field K] (f : T.base →+* K)
      (I : T.scheme.IdealSheafData), I ≠ ⊤ → I.comap (ringHomDef_27 T K f) ≠ ⊤
  sheaf_list_exists_of_ring_hom_lem :
    ∀ (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
      (h_step_34832 : j < E'.length)
      (hD : E'.get ⟨j, h_step_34832⟩ = (T.boundary.get ⟨j, hj⟩).comap (ringHomDef_27 T K f))
      (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
      (I₀' : (T.aux_sym_125 K f).scheme.IdealSheafData)
      (h_step_21666 : List (T.aux_sym_125 K f).scheme.IdealSheafData)
      (_hI : I₀' = I₀.comap (ringHomDef_27 T K f))
      (h_step_45093 : AuxNs6492.AuxNs1775
        (List.take (E'.length - 1) (h_step_21666.eraseIdx j))
        (List.map (fun D => D.comap (ringHomDef_27 T K f))
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)))),
      ∃ (E'' : List ((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).scheme.IdealSheafData)
        (e : (E'.get ⟨j, h_step_34832⟩).subscheme ⟶ ((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).scheme)
        (_ : AlgebraicGeometry.Smooth e) (_ : AlgebraicGeometry.Surjective e),
        AuxNs6492.AuxNs1775 ((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).boundary E'' ∧
        e ≫ ringHomDef_27 (sheafListComapDef T j hj I₀ E₀) K f =
          schemeSheafListDef_3 T j hj I₀ E₀ (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f)
            (E'.get ⟨j, h_step_34832⟩) hD ∧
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
                (List.take (E'.length - 1) (h_step_21666.eraseIdx j)))).dim
  h_step_50896 :
    ∀ (T : AuxNs6492.{u}) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
      (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData),
      sheafComapDef_5 ((T.aux_sym_125 K f).aux_sym_5079 E') =
        (sheafComapDef_5 T).comap (ringHomDef_27 T K f)
  h_step_13162 :
    ∀ (T : AuxNs6492.{u}) (j : ℕ) (_hj : j < T.boundary.length) (K : Type u) [Field K]
      [CharZero K] (f : T.base →+* K) (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData),
      AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E' →
      List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary →
      j < E'.length →
      AuxNs6492.AuxNs1775
        (List.take (E'.length - 1)
          ((sheafListComapDef_2 ((T.aux_sym_125 K f).aux_sym_5079 E')).eraseIdx j))
        (List.map (fun D => D.comap (ringHomDef_27 T K f))
          (List.take (T.boundary.length - 1) ((sheafListComapDef_2 T).eraseIdx j)))
  h_step_4167 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 → T.auxDef_7325 →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E' →
        ∀ (h_step_34832 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary →
          ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91 →
          schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
            (schemeSheafDef_33 T j hj).comap (ringHomDef_27 T K f) →
          sheafComapDef ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
            (sheafComapDef T j hj).comap (ringHomDef_27 T K f)
  h_step_13299 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 → T.auxDef_7325 →
      ∀ (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K]
        (f : T.base →+* K) (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData),
        AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E' →
        ∀ (h_step_34832 : j < E'.length),
          List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary →
          ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91 →
          schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 =
            (schemeSheafDef_33 T j hj).comap (ringHomDef_27 T K f) →
          AuxNs6492.AuxNs1775
            (List.take (E'.length - 1)
              ((sheafListComapDef_6 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832).eraseIdx j))
            (List.map (fun D => D.comap (ringHomDef_27 T K f))
              (List.take (T.boundary.length - 1) ((sheafListComapDef_6 T j hj).eraseIdx j)))

private theorem of_sheaf_ring_hom_lem_11 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (h_step_45014 : SchemeSheafRingHomStruct3.{u}) (n : ℕ) (L : AuxNs588.{u})
    (hfe : sheafRingHomListDef n L) (aux_sym_4595 : schemeSheafListDef_37 n L) (j : ℕ)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n)
    (hj : j < T.boundary.length) (hcs : (aux_sym_2398 T.ideal T.mult).Nonempty)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_125 K f).aux_sym_5079 E').dim ≤ n)
    (h_step_34832 : j < E'.length)
    (hcs' : (aux_sym_2398 ((T.aux_sym_125 K f).aux_sym_5079 E').ideal T.mult).Nonempty)
    (hD : E'.get ⟨j, h_step_34832⟩ = (T.boundary.get ⟨j, hj⟩).comap (ringHomDef_27 T K f))
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (I₀' : (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_21666 : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (hI : I₀' = I₀.comap (ringHomDef_27 T K f))
    (hE : AuxNs6492.AuxNs1775 (List.take (E'.length - 1) (h_step_21666.eraseIdx j))
      (List.map (fun D => D.comap (ringHomDef_27 T K f))
        (List.take (T.boundary.length - 1) (E₀.eraseIdx j))))
    (h_step_37996 : (sheafListComapDef T j hj I₀ E₀).AuxNs91)
    (h_step_36671 : (sheafListComapDef ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 I₀' h_step_21666).AuxNs91) :
    AuxNs1146
      (schemeSheafListDef_3 T j hj I₀ E₀ (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f)
        (E'.get ⟨j, h_step_34832⟩) hD)
      (L (sheafListComapDef ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 I₀' h_step_21666)).toAuxStruct71
      (L (sheafListComapDef T j hj I₀ E₀)).toAuxStruct71 := by
  obtain ⟨E'', e, h_step_20664, h_step_4314, ha, hb, hc, h_step_11196, h_step_36868, hfd⟩ :=
    h_step_45014.sheaf_list_exists_of_ring_hom_lem T j hj K f E' h_step_34832 hD I₀ E₀ I₀' h_step_21666 hI hE
  have h_step_52978 : (((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').AuxNs91 := h_step_36868 h_step_36671
  have h_step_33150 : (((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').dim < n := by
    rw [hfd]
    exact lt_of_lt_of_le
      (h_step_46701.aux_sym_2603 ((T.aux_sym_125 K f).aux_sym_5079 E') hV' hcs' j h_step_34832 I₀' h_step_21666)
      h_step_302
  have h_step_20205 : (sheafListComapDef T j hj I₀ E₀).dim < n :=
    lt_of_lt_of_le (h_step_46701.aux_sym_2603 T hV hcs j hj I₀ E₀) hdim
  have h1 := hfe (sheafListComapDef T j hj I₀ E₀) h_step_37996 h_step_20205 K f E'' ha h_step_52978 h_step_33150
  have hsq : schemeSheafListDef_3 T j hj I₀ E₀ (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f)
        (E'.get ⟨j, h_step_34832⟩) hD ≫ (T.boundary.get ⟨j, hj⟩).subschemeι
      = (E'.get ⟨j, h_step_34832⟩).subschemeι ≫ ringHomDef_27 T K f :=
    eq_of_scheme_sheaf_lem_304 (ringHomDef_27 T K f) (T.boundary.get ⟨j, hj⟩) (E'.get ⟨j, h_step_34832⟩) hD
  have aux_sym_8526 : (((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').ideal.comap e
      = I₀'.comap (E'.get ⟨j, h_step_34832⟩).subschemeι := by
    have aux_sym_5336 := h_step_45014.comap_comap _ _ _ e
      (ringHomDef_27 (sheafListComapDef T j hj I₀ E₀) K f)
      (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    have aux_sym_5555 := congrArg
      (fun (φ : (E'.get ⟨j, h_step_34832⟩).subscheme ⟶ (sheafListComapDef T j hj I₀ E₀).scheme) =>
        (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap φ) hb
    have aux_sym_3657 := h_step_45014.comap_comap _ _ _
      (schemeSheafListDef_3 T j hj I₀ E₀ (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f)
        (E'.get ⟨j, h_step_34832⟩) hD)
      (T.boundary.get ⟨j, hj⟩).subschemeι I₀
    have aux_sym_9236 := congrArg
      (fun (φ : (E'.get ⟨j, h_step_34832⟩).subscheme ⟶ T.scheme) => I₀.comap φ) hsq
    have aux_sym_4183 := h_step_45014.comap_comap _ _ _ (E'.get ⟨j, h_step_34832⟩).subschemeι
      (ringHomDef_27 T K f) I₀
    have aux_sym_7150 := congrArg
      (fun (I : (T.aux_sym_125 K f).scheme.IdealSheafData) =>
        I.comap (E'.get ⟨j, h_step_34832⟩).subschemeι) hI
    exact aux_sym_5336.trans (aux_sym_5555.trans (aux_sym_3657.trans (aux_sym_9236.trans (aux_sym_4183.symm.trans aux_sym_7150.symm))))
  have h_step_35456 : ((((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').aux_sym_1880
        (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535) e).aux_sym_5079
        (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_21666.eraseIdx j)))
      = sheafListComapDef ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 I₀' h_step_21666 :=
    congrArg (fun I => (T.aux_sym_125 K f).subst (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535) I
        (List.map (fun (D : (T.aux_sym_125 K f).scheme.IdealSheafData) =>
            D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_21666.eraseIdx j)))) aux_sym_8526
  have hbe : AuxNs6492.AuxNs1775
      ((((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').aux_sym_1880
        (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535) e).boundary
      (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
        (List.take (E'.length - 1) (h_step_21666.eraseIdx j))) := h_step_11196.symm
  have hva : (((((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').aux_sym_1880
        (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535) e).aux_sym_5079
        (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_21666.eraseIdx j)))).AuxNs91 := by
    rw [h_step_35456]; exact h_step_36671
  have h_step_12493 : (((((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').aux_sym_1880
        (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535) e).aux_sym_5079
        (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_21666.eraseIdx j)))).dim < n := by
    rw [h_step_35456]
    exact lt_of_lt_of_le
      (h_step_46701.aux_sym_2603 ((T.aux_sym_125 K f).aux_sym_5079 E') hV' hcs' j h_step_34832 I₀' h_step_21666)
      h_step_302
  have h2 := @aux_sym_4595 (((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'') h_step_52978 h_step_33150
      (E'.get ⟨j, h_step_34832⟩).subscheme
      ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535) e h_step_20664 h_step_4314 hc
      (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
        (List.take (E'.length - 1) (h_step_21666.eraseIdx j))) hbe hva h_step_12493
  have h4 : AuxNs1146
      (schemeSheafListDef_3 T j hj I₀ E₀ (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f)
        (E'.get ⟨j, h_step_34832⟩) hD)
      (L (((((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').aux_sym_1880
          (E'.get ⟨j, h_step_34832⟩).subscheme
          ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535) e).aux_sym_5079
          (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
            (List.take (E'.length - 1) (h_step_21666.eraseIdx j))))).toAuxStruct71
      (L (sheafListComapDef T j hj I₀ E₀)).toAuxStruct71 := by
    rw [← hb]
    exact h2.comp h1
  have h_step_36575 : (L (((((sheafListComapDef T j hj I₀ E₀).aux_sym_125 K f).aux_sym_5079 E'').aux_sym_1880
        (E'.get ⟨j, h_step_34832⟩).subscheme
        ((E'.get ⟨j, h_step_34832⟩).subschemeι ≫ (T.aux_sym_125 K f).aux_sym_535) e).aux_sym_5079
        (List.map (fun D => D.comap (E'.get ⟨j, h_step_34832⟩).subschemeι)
          (List.take (E'.length - 1) (h_step_21666.eraseIdx j))))).toAuxStruct71
      = (L (sheafListComapDef ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 I₀' h_step_21666)).toAuxStruct71 :=
    eq_of_heq (aux_lem_9738 L h_step_35456)
  exact (congrArg (fun t : AuxStruct71 (E'.get ⟨j, h_step_34832⟩).subscheme =>
      AuxNs1146
        (schemeSheafListDef_3 T j hj I₀ E₀ (T.aux_sym_125 K f).scheme (ringHomDef_27 T K f)
          (E'.get ⟨j, h_step_34832⟩) hD) t (L (sheafListComapDef T j hj I₀ E₀)).toAuxStruct71) h_step_36575).mp h4

theorem aux_lem_29900 (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (h_step_45014 : SchemeSheafRingHomStruct3.{u}) (n : ℕ) (L : AuxNs588.{u})
    (hfe : sheafRingHomListDef n L) (aux_sym_4595 : schemeSheafListDef_37 n L) (j : ℕ) :
    SheafRingHomListStruct n L j := by
  constructor
  · intro T hV hdim hO h_step_35767 hj hcs K h_step_53787 instC f E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs'
      aux_sym_5944 hZ'
    exact of_sheaf_ring_hom_lem_11 hres h_step_46701 h_step_45014 n L hfe aux_sym_4595 j T hV hdim hj hcs K f E' hV' h_step_302
      h_step_34832 hcs' (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454)
      (sheafComapDef_5 T) (sheafListComapDef_2 T)
      (sheafComapDef_5 ((T.aux_sym_125 K f).aux_sym_5079 E'))
      (sheafListComapDef_2 ((T.aux_sym_125 K f).aux_sym_5079 E'))
      (h_step_45014.h_step_50896 T K f E')
      (h_step_45014.h_step_13162 T j hj K f E' h_step_31046 h_step_54454 h_step_34832)
      (h_step_46701.fld_2452 T hV hO h_step_35767 j hj aux_sym_5944)
      (h_step_46701.fld_2452 ((T.aux_sym_125 K f).aux_sym_5079 E') hV' h_step_27837 h_step_33038 j h_step_34832 hZ')
  · intro T hV hdim hO h_step_35767 hj hcs K h_step_53787 instC f E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs'
      aux_sym_5944 hZ'
    have hZ2 : schemeSheafDef_33 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832 ≠ ⊤ := by
      rw [hZ']
      exact h_step_45014.sheaf_ring_hom_ne_lem T K f (schemeSheafDef_33 T j hj) aux_sym_5944
    exact of_sheaf_ring_hom_lem_11 hres h_step_46701 h_step_45014 n L hfe aux_sym_4595 j T hV hdim hj hcs K f E' hV' h_step_302
      h_step_34832 hcs' (comap_eq_of_sheaf_ring_hom_lem T j hj K f E' h_step_34832 h_step_54454)
      (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)
      (sheafComapDef ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832)
      (sheafListComapDef_6 ((T.aux_sym_125 K f).aux_sym_5079 E') j h_step_34832)
      (h_step_45014.h_step_4167 T hV hO j hj K f E' h_step_31046 h_step_34832 h_step_54454 hV' hZ')
      (h_step_45014.h_step_13299 T hV hO j hj K f E' h_step_31046 h_step_34832 h_step_54454 hV' hZ')
      (h_step_46701.fld_1679 T hV hO h_step_35767 j hj aux_sym_5944)
      (h_step_46701.fld_1679 ((T.aux_sym_125 K f).aux_sym_5079 E') hV' h_step_27837 h_step_33038 j h_step_34832 hZ2)

theorem of_sheaf_ring_hom_lem
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u}) (h_step_10712 : SheafRingHomListStruct2.{u})
    (h_step_45014 : SchemeSheafRingHomStruct3.{u}) (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ)
    (h_step_19888 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      aux_sym_2398 T.ideal T.mult ≠ ∅ → aux_sym_694.auxDef_1140 hres L j T hV hj)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (h_step_35767 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary)
    (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_125 K f).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_7325)
    (h_step_33038 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
    (h_step_34832 : j < E'.length) :
    AuxNs1146 (ringHomDef_27 T K f)
      (((auxDef_8794 hres).auxDef_9332 L j ((T.aux_sym_125 K f).aux_sym_5079 E')).toAuxStruct71)
      (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71) :=
  of_sheaf_ring_hom_lem_10 hres h_step_46701 hbc h_step_10712 n L j
    (aux_lem_29900 hres h_step_46701 h_step_45014 n L
      (aux_lem_18525 n L O hL)
      (aux_lem_32853 n L O hL) j)
    h_step_19888 T hV hdim hO h_step_35767 hj K f E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832

theorem of_sheaf_ring_hom_lem_2
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u}) (h_step_10712 : SheafRingHomListStruct2.{u})
    (h_step_45014 : SchemeSheafRingHomStruct3.{u}) (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ)
    (h_step_19888 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      aux_sym_2398 T.ideal T.mult ≠ ∅ → aux_sym_694.auxDef_1140 hres L j T hV hj)
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hdim : T.dim ≤ n) (hO : T.auxDef_7325)
    (h_step_35767 : T.auxDef_9185 hV.fld_2769) (hj : j < T.boundary.length)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.aux_sym_125 K f).scheme.IdealSheafData)
    (h_step_31046 : AuxNs6492.AuxNs1775 (T.aux_sym_125 K f).boundary E')
    (h_step_54454 : List.take (j + 1) E' = List.take (j + 1) (T.aux_sym_125 K f).boundary)
    (hV' : ((T.aux_sym_125 K f).aux_sym_5079 E').AuxNs91)
    (h_step_302 : ((T.aux_sym_125 K f).aux_sym_5079 E').dim ≤ n)
    (h_step_27837 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_7325)
    (h_step_33038 : ((T.aux_sym_125 K f).aux_sym_5079 E').auxDef_9185 hV'.fld_2769)
    (h_step_34832 : j < E'.length) :
    AuxNs3978 (ringHomDef_27 T K f)
      (((auxDef_8794 hres).auxDef_9332 L j ((T.aux_sym_125 K f).aux_sym_5079 E')).toAuxStruct71)
      (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71) :=
  of_scheme_sheaf_lem_284 hres h_step_46701 hbc h_step_10712 n L j
    (aux_lem_29900 hres h_step_46701 h_step_45014 n L
      (aux_lem_18525 n L O hL)
      (aux_lem_32853 n L O hL) j)
    h_step_19888
    (fun S hS h_step_17771 h_step_30401 h_step_48966 h_step_47315 i hi =>
      aux_lt_lem_1222 hres h_step_46701 n L O hL j S hS h_step_17771 h_step_30401 h_step_48966 h_step_47315 i hi)
    (fun _Y s hs => AuxStruct71.of_scheme_lem_11 s hs)
    T hV hdim hO h_step_35767 hj K f E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832

end aux_sym_694

end AuxNs6572
