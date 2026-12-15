import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace SchemesCurvesNs936

mutual

inductive SchemesCurvesNs542 {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | val_fld_2724 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      SchemesCurvesNs542 W p I m Mem Z
  | abs_le_lem_2164 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hm : 2 ≤ m) :
      SchemesCurvesNs542 W p I m Mem Z
  | val_fld_1954 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (M N : W.IdealSheafData) (μ : ℕ)
      (hI : I = M * N)
      (hM : (M.support : Set ↥W) ⊆ Mem)
      (h_eq_hyp_9392 : m ≤ μ)
      (IsConvexMeasureExistsPred82 : (Z.support : Set ↥W) ⊆ IsIdealAbsIdealIffPred2 N μ)
      (h_eq_hyp_6184 : SchemesCurvesNs130 W p N μ Mem Z) :
      SchemesCurvesNs542 W p I m Mem Z
  | localize {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (h_eq_hyp_6184 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        SchemesCurvesNs542 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      SchemesCurvesNs542 W p I m Mem Z

inductive SchemesCurvesNs130 {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | val_fld_2724 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      SchemesCurvesNs130 W p N μ Mem Z
  | abs_le_lem_2164 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h_eq_hyp_9392 : 2 ≤ μ) :
      SchemesCurvesNs130 W p N μ Mem Z
  | val_fld_8 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (h_eq_hyp_6184 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        SchemesCurvesNs130 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      SchemesCurvesNs130 W p N μ Mem Z
  | core_arithmetic_prop_lem_28 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        IsIdealSchemePropPred2 ((U z hz).ι ≫ p) (H z hz))
      (h_abs_hyp_8 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (h_step_hyp_13196 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option ((H z hz).subscheme.IdealSheafData))
      (h_step_hyp_62206 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
        IsOpen ((H z hz).subschemeι.base ⁻¹'
          (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
      (h_step_hyp_60320 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
        J z hz = some CoreArithmeticNs598 → SchemesCurvesNs420 CoreArithmeticNs598)
      (h_step_hyp_13894 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
        J z hz = some CoreArithmeticNs598 →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
          ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
            CoreArithmeticNs598.comap V.ι =
              (((N.comap (U z hz).ι).comap (H z hz).subschemeι)).comap V.ι)
      (h_step_hyp_25228 : ∀ (z : ↥W) (hz : z ∈ Z.support) (CoreArithmeticNs598 : (H z hz).subscheme.IdealSheafData),
        J z hz = some CoreArithmeticNs598 →
        SchemesCurvesNs542 (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) CoreArithmeticNs598 μ
          (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
      SchemesCurvesNs130 W p N μ Mem Z

end

theorem SchemesCurvesNs542.schemes_curves_prop_of_ideal_supp_lem_82 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    SchemesCurvesNs542 W p I m Mem Z :=
  SchemesCurvesNs542.val_fld_2724 h

theorem SchemesCurvesNs542.schemes_curves_prop_of_ideal_scheme_lem_570 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) :
    SchemesCurvesNs542 W p I m Mem Z :=
  SchemesCurvesNs542.abs_le_lem_2164 hm

theorem SchemesCurvesNs130.schemes_curves_prop_of_ideal_supp_lem_82 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    SchemesCurvesNs130 W p N μ Mem Z :=
  SchemesCurvesNs130.val_fld_2724 h

theorem SchemesCurvesNs130.schemes_curves_prop_of_ideal_scheme_lem_570 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h_eq_hyp_9392 : 2 ≤ μ) :
    SchemesCurvesNs130 W p N μ Mem Z :=
  SchemesCurvesNs130.abs_le_lem_2164 h_eq_hyp_9392

end SchemesCurvesNs936
