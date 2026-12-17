import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

noncomputable abbrev auxDef_12070 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    AuxNs6492.{u} :=
  sheafListComapDef T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T)

noncomputable abbrev auxDef_6088 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    AuxNs6492.{u} :=
  sheafListComapDef T j hj (sheafComapDef T j hj) (sheafListComapDef_6 T j hj)

theorem aux_lem_10426 (T : AuxNs6492.{u}) (hV : T.AuxNs91) :
    AlgebraicGeometry.IsNoetherian T.scheme :=
  hV.aux_lem_606

noncomputable def sheafListDef_11 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    AuxStruct155 T.scheme :=
  schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr

noncomputable def sheafListDef_3 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (n : ℕ) :
    (AuxNs3839.aux_decl_829 s).toAuxStruct155.obj n ⟶
      (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).obj n :=
  schemeDef_104 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr n

theorem of_sheaf_list_lem_49 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (n : ℕ) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).center n =
      schemeSheafDef_75 (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr n) (s.center n) := by
  exact of_scheme_lem_295 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr n

theorem of_sheaf_list_lem_9
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr n) := by
  exact of_scheme_lem_12 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr n

theorem eq_of_sheaf_list_lem_15 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).length = s.length := by
  exact eq_of_scheme_lem_520 (T.boundary.get ⟨j, hj⟩).subschemeι
    (AuxNs3839.aux_decl_829 s).toAuxStruct155 hres hno hpr

end aux_sym_694

structure SchemeSheafRingHomStruct2 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) : Prop where
  fld_428 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → T.auxDef_7325 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal
  fld_1028 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140),
        (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary
  fld_2722 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
      ∀ (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)),
      (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140),
        (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
            (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary
  aux_sym_7963 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)
  aux_sym_2603 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    (aux_sym_2398 T.ideal T.mult).Nonempty →
    ∀ (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
      (E₀ : List T.scheme.IdealSheafData),
      (aux_sym_694.sheafListComapDef T j hj I₀ E₀).dim < T.dim
  fld_2452 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91
  fld_1679 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ → (aux_sym_694.auxDef_6088 T j hj).AuxNs91
  fld_1084 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) s hpr).obj i),
          aux_sym_9990 ((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  fld_2032 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
      ∀ (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)),
      (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
            (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).obj i),
          aux_sym_9990 ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
            (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  aux_sym_8913 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140),
        aux_sym_2398 (s.ideal s.length) T.mult = (∅ : Set ↥(s.auxDef_136 s.length)) →
        (aux_sym_2398 ((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
              (aux_sym_694.sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4 T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (aux_sym_694.sheafListDef_3 hres hno T j hj
                (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr
                s.length)).support :
              Set ↥((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
                (aux_sym_694.sheafListComapDef_2 T) s hpr).obj s.length))) = ∅
  aux_sym_9831 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
      ∀ (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)),
      (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140),
        aux_sym_2398 (s.ideal s.length) T.mult = (∅ : Set ↥(s.auxDef_136 s.length)) →
        (aux_sym_2398 ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
                  (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4 T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (aux_sym_694.sheafListDef_3 hres hno T j hj
                (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr
                s.length)).support :
              Set ↥((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr).obj s.length))) = ∅
  fld_1606 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → 1 ≤ T.mult → ∀ s : T.AuxNs274,
    (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140
  scheme_fld_13 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : AuxStruct155 S) (d' : AuxStruct155 S') (hc : d.schemeDef_140)
        (hc' : d'.schemeDef_140),
        AuxNs3978 ψ d'.auxDef_203 d.auxDef_203 →
        AuxNs3978 φ (schemeDef_43 σ' d' hres hno hc').auxDef_203
          (schemeDef_43 σ d hres hno hc).auxDef_203
  scheme_fld_6 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : AuxStruct155 S) (d' : AuxStruct155 S') (hc : d.schemeDef_140)
        (hc' : d'.schemeDef_140),
        AuxNs1146 ψ d'.auxDef_203 d.auxDef_203 →
        AuxNs1146 φ (schemeDef_43 σ' d' hres hno hc').auxDef_203
          (schemeDef_43 σ d hres hno hc).auxDef_203
  fld_1864 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (i : ℕ),
        i ≤ s.length →
        ((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
              (aux_sym_694.sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4 T.ideal T.mult i).comap
            (aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
              (aux_sym_694.sheafListComapDef_2 T) s hpr i) = s.ideal i
  fld_1155 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
      ∀ (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)),
      (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (i : ℕ),
        i ≤ s.length →
        ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
              (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4 T.ideal T.mult
              (i + 1)).comap
            (aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr i) = s.ideal i
  fld_2515 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.aux_sym_125 L f).AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.aux_sym_125 L f).boundary.length),
      aux_sym_694.schemeSheafDef_33 (T.aux_sym_125 L f) j hj' =
        (aux_sym_694.schemeSheafDef_33 T j hj).comap
          (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
  fld_1061 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      (T.aux_sym_1880 Y q h).AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.aux_sym_1880 Y q h).boundary.length),
      aux_sym_694.schemeSheafDef_33 (T.aux_sym_1880 Y q h) j hj' =
        (aux_sym_694.schemeSheafDef_33 T j hj).comap h
  aux_sym_7108 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).AuxNs91 →
      T.ideal = schemeSheafDef_75 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤
  aux_sym_4263 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
        connectedComponent x ⊆
          ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}
  fld_1854 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((aux_sym_694.schemeSheafDef_33 T j hj).subschemeι ≫ T.aux_sym_535)
  aux_sym_6935 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AuxNs3933 T.aux_sym_535 (aux_sym_694.schemeSheafDef_33 T j hj) T.boundary
  fld_2541 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((aux_sym_694.schemeSheafDef_33 T j hj).support : Set ↥T.scheme)) ⊆
        aux_sym_2398 T.ideal T.mult

end AuxNs6572
