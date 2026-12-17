import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList2
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHomNe
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafList12
import Reductions.Scheme.SchemeSheafRingHom2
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

structure AuxNs683 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) : Prop where
  fld_1028 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          aux_sym_694.schemeSheafDef_33 T j hj = ⊤ →
            (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
                (hpr : (AuxNs3839.aux_decl_829 s).schemeDef_140),
                (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
                      (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
                  T.aux_sym_535 T.ideal T.mult T.boundary
  fld_2722 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
            ∀ (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme)
                (aux_sym_694.schemeSheafDef_33 T j hj)),
              (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
                  (hpr : (AuxNs3839.aux_decl_829 s).schemeDef_140),
                  (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                        (aux_sym_694.sheafListDef_11 hres hno T j hj
                          (aux_sym_694.sheafComapDef T j hj)
                          (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
                    T.aux_sym_535 T.ideal T.mult T.boundary
  fld_1679 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ → (aux_sym_694.auxDef_6088 T j hj).AuxNs91
  fld_1084 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          aux_sym_694.schemeSheafDef_33 T j hj = ⊤ →
            (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
                (hpr : (AuxNs3839.aux_decl_829 s).schemeDef_140),
                ∀ i ≤ s.length,
                  ∀ (x : ↥((aux_sym_694.sheafListDef_11 hres hno T j hj
                            (aux_sym_694.sheafComapDef_5 T)
                            (aux_sym_694.sheafListComapDef_2 T) s hpr).obj i)),
                    aux_sym_9990 ((aux_sym_694.sheafListDef_11 hres hno T j hj
                          (aux_sym_694.sheafComapDef_5 T)
                          (aux_sym_694.sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4
                        T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  fld_2032 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
            ∀ (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme)
                (aux_sym_694.schemeSheafDef_33 T j hj)),
              (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
                  (hpr : (AuxNs3839.aux_decl_829 s).schemeDef_140),
                  ∀ i ≤ s.length + 1,
                    ∀ (x : ↥((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                              (aux_sym_694.sheafListDef_11 hres hno T j hj
                                (aux_sym_694.sheafComapDef T j hj)
                                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).obj i)),
                      aux_sym_9990 ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                            (aux_sym_694.sheafListDef_11 hres hno T j hj
                              (aux_sym_694.sheafComapDef T j hj)
                              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4
                          T.ideal T.mult i) x ≤ (T.mult : ℕ∞)
  aux_sym_8913 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          aux_sym_694.schemeSheafDef_33 T j hj = ⊤ →
            (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
                (hpr : (AuxNs3839.aux_decl_829 s).schemeDef_140),
                aux_sym_2398 (s.ideal s.length) T.mult = ∅ →
                  aux_sym_2398 ((aux_sym_694.sheafListDef_11 hres hno T j hj
                          (aux_sym_694.sheafComapDef_5 T)
                          (aux_sym_694.sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4
                        T.ideal T.mult s.length) T.mult ∩
                      ↑(AlgebraicGeometry.Scheme.Hom.ker
                          (aux_sym_694.sheafListDef_3 hres hno T j hj
                            (aux_sym_694.sheafComapDef_5 T)
                            (aux_sym_694.sheafListComapDef_2 T) s hpr s.length)).support = ∅
  aux_sym_9831 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
            ∀ (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme)
                (aux_sym_694.schemeSheafDef_33 T j hj)),
              (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
                  (hpr : (AuxNs3839.aux_decl_829 s).schemeDef_140),
                  aux_sym_2398 (s.ideal s.length) T.mult = ∅ →
                    aux_sym_2398 ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                            (aux_sym_694.sheafListDef_11 hres hno T j hj
                              (aux_sym_694.sheafComapDef T j hj)
                              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4
                          T.ideal T.mult (s.length + 1)) T.mult ∩
                        (((AlgebraicGeometry.Scheme.Hom.ker
                            (aux_sym_694.sheafListDef_3 hres hno T j hj
                              (aux_sym_694.sheafComapDef T j hj)
                              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr s.length)).support :
                          Set ↥((aux_sym_694.sheafListDef_11 hres hno T j hj
                              (aux_sym_694.sheafComapDef T j hj)
                              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr).obj s.length))) = ∅
  scheme_fld_13 :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : AuxStruct155 S) (d' : AuxStruct155 S') (hc : d.schemeDef_140) (hc' : d'.schemeDef_140),
          AuxNs3978 ψ d'.auxDef_203 d.auxDef_203 →
            AuxNs3978 φ (schemeDef_43 σ' d' hres hno hc').auxDef_203
              (schemeDef_43 σ d hres hno hc).auxDef_203
  scheme_fld_6 :
    ∀ (X Y S S' : AlgebraicGeometry.Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y) (φ : Y ⟶ X) (ψ : S' ⟶ S)
      [AlgebraicGeometry.IsClosedImmersion σ] [AlgebraicGeometry.IsClosedImmersion σ']
      [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.IsNoetherian X]
      [AlgebraicGeometry.IsNoetherian Y],
      CategoryTheory.IsPullback σ' ψ φ σ →
        ∀ (d : AuxStruct155 S) (d' : AuxStruct155 S') (hc : d.schemeDef_140) (hc' : d'.schemeDef_140),
          AuxNs1146 ψ d'.auxDef_203 d.auxDef_203 →
            AuxNs1146 φ (schemeDef_43 σ' d' hres hno hc').auxDef_203
              (schemeDef_43 σ d hres hno hc).auxDef_203
  fld_1864 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          aux_sym_694.schemeSheafDef_33 T j hj = ⊤ →
            (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
              ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
                (hpr : (AuxNs3839.aux_decl_829 s).schemeDef_140),
                ∀ i ≤ s.length,
                  ((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
                            (aux_sym_694.sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4
                        T.ideal T.mult i).comap
                      (aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
                        (aux_sym_694.sheafListComapDef_2 T) s hpr i) = s.ideal i
  fld_1155 :
    ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
      T.auxDef_9185 hV.fld_2769 →
        ∀ (j : ℕ) (hj : j < T.boundary.length),
          aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
            ∀ (hb : AuxNs5124 (CategoryTheory.CategoryStruct.id T.scheme)
                (aux_sym_694.schemeSheafDef_33 T j hj)),
              (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
                ∀ [AlgebraicGeometry.IsNoetherian T.scheme]
                  (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
                  (hpr : (AuxNs3839.aux_decl_829 s).schemeDef_140),
                  ∀ i ≤ s.length,
                    ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                              (aux_sym_694.sheafListDef_11 hres hno T j hj
                                (aux_sym_694.sheafComapDef T j hj)
                                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4
                          T.ideal T.mult (i + 1)).comap
                        (aux_sym_694.sheafListDef_3 hres hno T j hj
                          (aux_sym_694.sheafComapDef T j hj)
                          (aux_sym_694.sheafListComapDef_6 T j hj) s hpr i) = s.ideal i
  fld_2515 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
        (T.aux_sym_125 L f).AuxNs91 →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (hj' : j < (T.aux_sym_125 L f).boundary.length),
            aux_sym_694.schemeSheafDef_33 (T.aux_sym_125 L f) j hj' =
              (aux_sym_694.schemeSheafDef_33 T j hj).comap
                (CategoryTheory.Limits.pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
  fld_1061 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (Y : AlgebraicGeometry.Scheme.{u})
        (q : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        CategoryTheory.CategoryStruct.comp h T.aux_sym_535 = q →
          (T.aux_sym_1880 Y q h).AuxNs91 →
            ∀ (j : ℕ) (hj : j < T.boundary.length)
              (hj' : j < (T.aux_sym_1880 Y q h).boundary.length),
              aux_sym_694.schemeSheafDef_33 (T.aux_sym_1880 Y q h) j hj' =
                (aux_sym_694.schemeSheafDef_33 T j hj).comap h
  aux_sym_7108 :
    ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
      ∀ (j : ℕ) (hj : j < T.boundary.length)
        (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData),
        T.mult = 1 →
          (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
                (CategoryTheory.CategoryStruct.comp (T.boundary.get ⟨j, hj⟩).subschemeι
                  T.aux_sym_535) J
                (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
                  (T.boundary.eraseIdx j))).AuxNs91 →
            T.ideal = schemeSheafDef_75 (T.boundary.get ⟨j, hj⟩).subschemeι J →
              aux_sym_694.schemeSheafDef_33 T j hj = ⊤

theorem AuxNs683.aux_lem_501 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} (h : AuxNs683 hres hno) :
    AuxNs6865 hres hno :=
  { fld_428 := fun T hV _ j hj =>
      sheaf_eq_lem T hV j hj
    fld_1028 := h.fld_1028
    fld_2722 := h.fld_2722
    aux_sym_7963 := fun T hV j hj => aux_sym_7963 T hV j hj
    fld_2452 := fun T hV h_step_39395 h_step_35767 j hj aux_sym_5944 =>
      aux_sym_694.aux_lem_12691 T hV h_step_39395 h_step_35767 j hj aux_sym_5944
    fld_1679 := h.fld_1679
    fld_1084 := h.fld_1084
    fld_2032 := h.fld_2032
    aux_sym_8913 := h.aux_sym_8913
    aux_sym_9831 := h.aux_sym_9831
    scheme_fld_13 := h.scheme_fld_13
    scheme_fld_6 := h.scheme_fld_6
    fld_1864 := h.fld_1864
    fld_1155 := h.fld_1155
    fld_2515 := h.fld_2515
    fld_1061 := h.fld_1061
    aux_sym_7108 := h.aux_sym_7108
    fld_1854 := fun T hV j hj => aux_lem_3088 T hV j hj
    aux_sym_6935 := fun T hV j hj => aux_sym_6935 T hV j hj
    fld_2541 := fun T hV j hj => aux_subset_lem_58 T hV j hj }

end AuxNs6572

end
