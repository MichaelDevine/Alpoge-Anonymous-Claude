import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeFinsetCard
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def schemeSheafListDef_48 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : AuxNs6492.{u} :=
  AuxNs6492.mk k X p I 1 E

@[simp] theorem eq_of_scheme_sheaf_lem_266 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_48 k X p I E).base = k := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_381 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_48 k X p I E).scheme = X := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_36 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_48 k X p I E).aux_sym_535 = p := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_52 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_48 k X p I E).ideal = I := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_337 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_48 k X p I E).mult = 1 := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_40 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_48 k X p I E).boundary = E := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_145 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_48 k X p I E).dim = schemeDef_59 X := rfl

theorem comap_eq_of_scheme_sheaf_lem_97 (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X) :
    (schemeSheafListDef_48 k X p I E).aux_sym_1880 Y q h
      = schemeSheafListDef_48 k Y q (I.comap h) (E.map fun D => D.comap h) := rfl

theorem of_scheme_sheaf_lem_151 (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) :
    (schemeSheafListDef_48 k X p I E).AuxNs91 where
  charZero := inferInstanceAs (CharZero k)
  fld_2769 := inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType p)
  fld_1223 := hI
  one_le_mult := le_refl 1
  fld_16 := inferInstanceAs (AlgebraicGeometry.QuasiCompact p)
  smooth := inferInstanceAs (AlgebraicGeometry.Smooth p)
  aux_sym_2968 := hE

def schemeSheafDef_57 : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData)
    [AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)] (J : X.IdealSheafData),
    (↑Z.support : Set ↥X) ⊆ (↑J.support : Set ↥X) → J ≤ Z

namespace AuxNs4980

def schemeSheafListDef_4 (B : AuxNs4980.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : AuxNs4161 p I 1 E :=
  (B.auxDef_616 (schemeDef_59 X)).fld_2703 (schemeSheafListDef_48 k X p I E)

theorem eq_of_scheme_sheaf_lem_133 (B : AuxNs4980.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) :
    B.schemeSheafListDef_4 k X p I E
      = (B.auxDef_616 (schemeDef_59 X)).fld_2703 (schemeSheafListDef_48 k X p I E) := rfl

end AuxNs4980

def schemeSheafListDef_38 (B : AuxNs4980.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (X X' : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (j : X ⟶ X') [AlgebraicGeometry.IsClosedImmersion j],
    j ≫ p' = p →
    ∀ (c : ℕ), 1 ≤ c → schemeFinsetCardDef p' j c →
    ∀ (I : X.IdealSheafData), AuxNs2963 I →
      AuxNs2963 (schemeSheafDef_75 j I) →
      AuxNs918 p ([] : List X.IdealSheafData) →
      AuxNs918 p' ([] : List X'.IdealSheafData) →
      AuxNs6746 j (B.schemeSheafListDef_4 k X p I []).toAuxStruct71
        (B.schemeSheafListDef_4 k X' p' (schemeSheafDef_75 j I) []).toAuxStruct71

namespace AuxNs4980

private theorem eq_of_scheme_sheaf_lem_306 (B : AuxNs4980.{u}) (k : Type u) [Field k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) {N : ℕ} (h : schemeDef_59 X ≤ N) :
    (B.schemeSheafListDef_4 k X p I E).toAuxStruct71
      = ((B.auxDef_616 N).fld_2703 (schemeSheafListDef_48 k X p I E)).toAuxStruct71 := by
  have hs : (B.auxDef_616 (schemeDef_59 X)).fld_2703 (schemeSheafListDef_48 k X p I E)
      = (B.auxDef_616 N).fld_2703 (schemeSheafListDef_48 k X p I E) :=
    (B.aux_eq_lem_12352 h (schemeSheafListDef_48 k X p I E)
      (le_of_eq (eq_of_scheme_sheaf_lem_145 k X p I E))).symm
  exact congrArg (fun s : (schemeSheafListDef_48 k X p I E).AuxNs274 => s.toAuxStruct71) hs

theorem of_scheme_sheaf_lem_87 (B : AuxNs4980.{u}) (h_step_3470 : schemeSheafDef_57.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (_hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (h_step_45093 : AuxNs918 p E) :
    sheafDef_4 (B.schemeSheafListDef_4 k X p I E) := by
  intro i hi J aux_sym_5952
  have aux_sym_4595 : AlgebraicGeometry.Smooth
      (((B.schemeSheafListDef_4 k X p I E).center i).subschemeι ≫ (B.schemeSheafListDef_4 k X p I E).schemeDef_142 i) := by
    rw [AuxNs4161.aux_eq_lem_10800]
    exact (B.schemeSheafListDef_4 k X p I E).aux_sym_4760 i hi
  exact h_step_3470 k ((B.schemeSheafListDef_4 k X p I E).auxDef_136 i) ((B.schemeSheafListDef_4 k X p I E).schemeDef_142 i)
    ((B.schemeSheafListDef_4 k X p I E).center i) J aux_sym_5952

def schemeSheafListDef_43 (B : AuxNs4980.{u}) (h_step_3470 : schemeSheafDef_57.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) : AuxNs1599 p I E :=
  (B.schemeSheafListDef_4 k X p I E).auxDef_2183 (B.of_scheme_sheaf_lem_87 h_step_3470 k X p I hI E hE)

def auxDef_1893 (B : AuxNs4980.{u}) (h_step_3470 : schemeSheafDef_57.{u}) :
    schemeSheafListDef_50.{u} :=
  fun k aux_sym_10199 h_step_27876 X p ism aux_sym_4602 h_step_23414 I hI E hE =>
    @schemeSheafListDef_43 B h_step_3470 k aux_sym_10199 h_step_27876 X p ism aux_sym_4602 h_step_23414 I hI E hE

theorem eq_of_scheme_sheaf_lem_351 (B : AuxNs4980.{u}) (h_step_3470 : schemeSheafDef_57.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) :
    (B.auxDef_1893 h_step_3470 k X p I hI E hE).toAuxStruct71
      = (B.schemeSheafListDef_4 k X p I E).toAuxStruct71 :=
  AuxNs4161.aux_eq_lem_1731 (B.schemeSheafListDef_4 k X p I E)
    (B.of_scheme_sheaf_lem_87 h_step_3470 k X p I hI E hE)

theorem eq_of_scheme_sheaf_lem_207 (B : AuxNs4980.{u}) (h_step_3470 : schemeSheafDef_57.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) :
    (B.auxDef_1893 h_step_3470 k X p I hI E hE).sheafDef_6
      = (B.schemeSheafListDef_4 k X p I E).sheafDef_6 :=
  AuxNs4161.aux_eq_lem_11983 (B.schemeSheafListDef_4 k X p I E)
    (B.of_scheme_sheaf_lem_87 h_step_3470 k X p I hI E hE)

private theorem comap_of_scheme_sheaf_lem_28 (B : AuxNs4980.{u}) (hB : B.AuxStruct63)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (hφ : φ ≫ p = p')
    (hI' : AuxNs2963 (I.comap φ))
    (h_step_42058 : AuxNs918 p' (E.map fun D => D.comap φ)) :
    AuxNs3978 φ
      (B.schemeSheafListDef_4 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toAuxStruct71
      (B.schemeSheafListDef_4 k X p I E).toAuxStruct71 := by
  have hV := of_scheme_sheaf_lem_151 k X p I hI E hE
  have hV' := of_scheme_sheaf_lem_151 k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_step_42058
  have h_step_43411 : (schemeSheafListDef_48 k X p I E).dim ≤ max (schemeDef_59 X) (schemeDef_59 X') :=
    le_max_left _ _
  have h_step_43370 : (schemeSheafListDef_48 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (schemeDef_59 X) (schemeDef_59 X') := le_max_right _ _
  rw [B.eq_of_scheme_sheaf_lem_306 k X p I E (le_max_left (schemeDef_59 X) (schemeDef_59 X')),
    B.eq_of_scheme_sheaf_lem_306 k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (schemeDef_59 X) (schemeDef_59 X'))]
  exact @AuxStruct255.of_scheme_lem_199
    (fun d => d ≤ max (schemeDef_59 X) (schemeDef_59 X'))
    ((B.auxDef_616 (max (schemeDef_59 X) (schemeDef_59 X'))).fld_2703)
    ((B.auxDef_616 (max (schemeDef_59 X) (schemeDef_59 X'))).fld_636)
    (B.aux_le_lem_2816 hB (max (schemeDef_59 X) (schemeDef_59 X')))
    (schemeSheafListDef_48 k X p I E) hV h_step_43411 X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ)) hφ hV' h_step_43370

private theorem comap_of_scheme_sheaf_lem_64 (B : AuxNs4980.{u}) (hB : B.AuxStruct63)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
    [AlgebraicGeometry.QuasiCompact p']
    (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
    (hφ : φ ≫ p = p')
    (hI' : AuxNs2963 (I.comap φ))
    (h_step_42058 : AuxNs918 p' (E.map fun D => D.comap φ)) :
    AuxNs1146 φ
      (B.schemeSheafListDef_4 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).toAuxStruct71
      (B.schemeSheafListDef_4 k X p I E).toAuxStruct71 := by
  have hV := of_scheme_sheaf_lem_151 k X p I hI E hE
  have hV' := of_scheme_sheaf_lem_151 k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_step_42058
  have h_step_43411 : (schemeSheafListDef_48 k X p I E).dim ≤ max (schemeDef_59 X) (schemeDef_59 X') :=
    le_max_left _ _
  have h_step_43370 : (schemeSheafListDef_48 k X' p' (I.comap φ) (E.map fun D => D.comap φ)).dim
      ≤ max (schemeDef_59 X) (schemeDef_59 X') := le_max_right _ _
  rw [B.eq_of_scheme_sheaf_lem_306 k X p I E (le_max_left (schemeDef_59 X) (schemeDef_59 X')),
    B.eq_of_scheme_sheaf_lem_306 k X' p' (I.comap φ) (E.map fun D => D.comap φ)
      (le_max_right (schemeDef_59 X) (schemeDef_59 X'))]
  exact @AuxStruct255.of_scheme_lem_18
    (fun d => d ≤ max (schemeDef_59 X) (schemeDef_59 X'))
    ((B.auxDef_616 (max (schemeDef_59 X) (schemeDef_59 X'))).fld_2703)
    ((B.auxDef_616 (max (schemeDef_59 X) (schemeDef_59 X'))).fld_636)
    (B.aux_le_lem_2816 hB (max (schemeDef_59 X) (schemeDef_59 X')))
    (schemeSheafListDef_48 k X p I E) hV h_step_43411 X' p' φ
    (inferInstanceAs (AlgebraicGeometry.Smooth φ))
    (inferInstanceAs (AlgebraicGeometry.Surjective φ)) hφ hV' h_step_43370

private theorem comap_of_scheme_sheaf_lem_2 (B : AuxNs4980.{u}) (hB : B.AuxStruct63)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))]
    (hI' : AuxNs2963
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))))
    (h_step_42058 : AuxNs918 (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))) :
    AuxNs3978 (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))
      (B.schemeSheafListDef_4 K (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
        (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))).toAuxStruct71
      (B.schemeSheafListDef_4 k X p I E).toAuxStruct71 := by
  have hV := of_scheme_sheaf_lem_151 k X p I hI E hE
  have hV' := of_scheme_sheaf_lem_151 K (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
    (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))) h_step_42058
  have h_step_43411 : (schemeSheafListDef_48 k X p I E).dim
      ≤ max (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))) :=
    le_max_left _ _
  have h_step_43370 : (schemeSheafListDef_48 K (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))).dim
      ≤ max (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))) :=
    le_max_right _ _
  rw [B.eq_of_scheme_sheaf_lem_306 k X p I E
      (le_max_left (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f)))),
    B.eq_of_scheme_sheaf_lem_306 K (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))
      (le_max_right (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))))]
  exact (B.aux_le_lem_2816 hB
      (max (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))))).of_ring_hom_lem_54
    (schemeSheafListDef_48 k X p I E) hV h_step_43411 K f hV' h_step_43370

private theorem comap_of_scheme_sheaf_lem_12 (B : AuxNs4980.{u}) (hB : B.AuxStruct63)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E)
    (K : Type u) [Field K] [CharZero K] (f : k →+* K)
    [AlgebraicGeometry.Smooth
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))]
    [AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))]
    [AlgebraicGeometry.QuasiCompact
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))]
    (hI' : AuxNs2963
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))))
    (h_step_42058 : AuxNs918 (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))) :
    AuxNs1146 (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))
      (B.schemeSheafListDef_4 K (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
        (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))
        (E.map fun D =>
          D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))).toAuxStruct71
      (B.schemeSheafListDef_4 k X p I E).toAuxStruct71 := by
  have hV := of_scheme_sheaf_lem_151 k X p I hI E hE
  have hV' := of_scheme_sheaf_lem_151 K (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
    (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
    (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))) hI'
    (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))) h_step_42058
  have h_step_43411 : (schemeSheafListDef_48 k X p I E).dim
      ≤ max (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))) :=
    le_max_left _ _
  have h_step_43370 : (schemeSheafListDef_48 K (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))
      (E.map fun D =>
        D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))).dim
      ≤ max (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))) :=
    le_max_right _ _
  rw [B.eq_of_scheme_sheaf_lem_306 k X p I E
      (le_max_left (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f)))),
    B.eq_of_scheme_sheaf_lem_306 K (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
      (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
      (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))
      (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f)))
      (le_max_right (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))))]
  exact (B.aux_le_lem_2816 hB
      (max (schemeDef_59 X)
        (schemeDef_59 (CategoryTheory.Limits.pullback p
          (schemeRingHomDef_25 k K f))))).of_ring_hom_lem_120
    (schemeSheafListDef_48 k X p I E) hV h_step_43411 K f hV' h_step_43370

private theorem eq_of_scheme_sheaf_lem_348 (B : AuxNs4980.{u}) (hB : B.AuxStruct63)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) :
    (B.schemeSheafListDef_4 k X p I E).sheafDef_6 = ⊤ := by
  have hV := of_scheme_sheaf_lem_151 k X p I hI E hE
  have hP : (schemeSheafListDef_48 k X p I E).dim ≤ schemeDef_59 X := le_refl _
  have hres : AuxNs4161.auxDef_11702 (B.schemeSheafListDef_4 k X p I E) :=
    (B.aux_le_lem_2816 hB (schemeDef_59 X)).aux_sym_1737 (schemeSheafListDef_48 k X p I E) hV hP
  have h1 : AuxNs6572.aux_sym_2398 (B.schemeSheafListDef_4 k X p I E).sheafDef_6 1 = ∅ :=
    (AuxNs4161.aux_iff_lem_1403 (B.schemeSheafListDef_4 k X p I E)).mp hres
  apply (AlgebraicGeometry.Scheme.IdealSheafData.iff_of_scheme_sheaf_lem_10 _).mpr
  apply Set.eq_empty_of_subset_empty
  intro x hx
  have hx' : x ∈ AuxNs6572.aux_sym_2398 (B.schemeSheafListDef_4 k X p I E).sheafDef_6 1 :=
    (iff_of_sheaf_lem_5 (B.schemeSheafListDef_4 k X p I E).sheafDef_6 x).mpr hx
  rw [h1] at hx'
  exact hx'

theorem aux_lem_21167 (B : AuxNs4980.{u}) (hB : B.AuxStruct63)
    (h_step_3470 : schemeSheafDef_57.{u}) (h_step_13798 : schemeSheafListDef_38.{u} B) :
    AuxNs6718 (B.auxDef_1893 h_step_3470) where
  pushforward := by
    intro k _ _ S X pS p _ _ _ _ _ _ j _ h_step_3961 c hc hcc I hI hIX h_step_39188 h_step_37732
    rw [B.eq_of_scheme_sheaf_lem_351 h_step_3470 k S pS I hI [] h_step_39188,
      B.eq_of_scheme_sheaf_lem_351 h_step_3470 k X p (schemeSheafDef_75 j I) hIX [] h_step_37732]
    exact h_step_13798 k S X pS p j h_step_3961 c hc hcc I hI hIX h_step_39188 h_step_37732
  base_change := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' h_step_42058
    rw [B.eq_of_scheme_sheaf_lem_351 h_step_3470 K
        (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
        (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))) h_step_42058,
      B.eq_of_scheme_sheaf_lem_351 h_step_3470 k X p I hI E hE]
    exact B.comap_of_scheme_sheaf_lem_2 hB k X p I hI E hE K f hI' h_step_42058
  fld_2766 := by
    intro k _ _ X p _ _ _ I hI E hE K _ _ f _ _ _ hI' h_step_42058
    rw [B.eq_of_scheme_sheaf_lem_351 h_step_3470 K
        (CategoryTheory.Limits.pullback p (schemeRingHomDef_25 k K f))
        (CategoryTheory.Limits.pullback.snd p (schemeRingHomDef_25 k K f))
        (I.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))) hI'
        (E.map fun D => D.comap (CategoryTheory.Limits.pullback.fst p (schemeRingHomDef_25 k K f))) h_step_42058,
      B.eq_of_scheme_sheaf_lem_351 h_step_3470 k X p I hI E hE]
    exact B.comap_of_scheme_sheaf_lem_12 hB k X p I hI E hE K f hI' h_step_42058
  h_step_37548 := by
    intro k _ _ X p _ _ _ I hI E hE
    rw [B.eq_of_scheme_sheaf_lem_207 h_step_3470 k X p I hI E hE]
    exact B.eq_of_scheme_sheaf_lem_348 hB k X p I hI E hE
  fld_2714 := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ hφ hI' h_step_42058
    rw [B.eq_of_scheme_sheaf_lem_351 h_step_3470 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) h_step_42058,
      B.eq_of_scheme_sheaf_lem_351 h_step_3470 k X p I hI E hE]
    exact B.comap_of_scheme_sheaf_lem_28 hB k X p I hI E hE X' p' φ hφ hI' h_step_42058
  fld_1639 := by
    intro k _ _ X p _ _ _ I hI E hE X' p' _ _ _ φ _ _ hφ hI' h_step_42058
    rw [B.eq_of_scheme_sheaf_lem_351 h_step_3470 k X' p' (I.comap φ) hI'
        (E.map fun D => D.comap φ) h_step_42058,
      B.eq_of_scheme_sheaf_lem_351 h_step_3470 k X p I hI E hE]
    exact B.comap_of_scheme_sheaf_lem_64 hB k X p I hI E hE X' p' φ hφ hI' h_step_42058

end AuxNs4980

end AuxNs6572
