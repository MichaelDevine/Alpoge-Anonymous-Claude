import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemePred12
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

abbrev IdealSchemeStruct58 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData), SchemesCurvesNs420 I →
      ∀ E : List X.IdealSheafData, SchemesCurvesNs108 p E → SchemesCurvesNs226 p I E

abbrev schemesCurvesDef_646 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom f)

theorem schemes_curves_eq_lem_3114 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    schemesCurvesDef_646 k K f = Spec.map (CommRingCat.ofHom f) := rfl

instance val_fld_3386 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Surjective (schemesCurvesDef_646 k K f) := by
  have hk : Subsingleton (PrimeSpectrum k) := by
    refine ⟨fun x y => ?_⟩
    have hx : x.asIdeal = ⊥ := x.asIdeal.eq_bot_or_top.resolve_right x.isPrime.ne_top
    have hy : y.asIdeal = ⊥ := y.asIdeal.eq_bot_or_top.resolve_right y.isPrime.ne_top
    exact PrimeSpectrum.ext (hx.trans hy.symm)
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  refine ⟨fun y => ⟨x, ?_⟩⟩
  exact Subsingleton.elim (α := PrimeSpectrum k) _ _

instance h_step_hyp_41210 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Flat (schemesCurvesDef_646 k K f) := by
  show Flat (Spec.map (CommRingCat.ofHom f))
  let _inst : Algebra k K := f.toAlgebra
  have matrix_linear_exists_of_mvpoly_poly_lem_80 : Module.Flat k K := inferInstance
  have hf : RingHom.Flat (CommRingCat.ofHom f).hom := matrix_linear_exists_of_mvpoly_poly_lem_80
  exact HasRingHomProperty.Spec_iff.mpr hf

structure SchemesCurvesNs956 (A : IdealSchemeStruct58.{u}) : Prop where
  pushforward :
    ∀ (k : Type u) [Field k] [CharZero k] (S X : Scheme.{u})
      (pS : S ⟶ Spec (CommRingCat.of k)) (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth pS] [AlgebraicGeometry.LocallyOfFiniteType pS]
      [AlgebraicGeometry.QuasiCompact pS]
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (j : S ⟶ X) [IsClosedImmersion j] (_ : j ≫ p = pS)
      (c : ℕ) (_ : 1 ≤ c) (_ : IsSchemePropPred12 p j c)
      (I : S.IdealSheafData) (hI : SchemesCurvesNs420 I)
      (hIX : SchemesCurvesNs420 (idealSchemeIdealDef_14 j I))
      (h_log_sum_mem_hyp_16 : SchemesCurvesNs108 pS ([] : List S.IdealSheafData))
      (h_step_hyp_42726 : SchemesCurvesNs108 p ([] : List X.IdealSheafData)),
      SchemesCurvesNs960 j (A k S pS I hI [] h_log_sum_mem_hyp_16).toSchemesCurvesNs174
        (A k X p (idealSchemeIdealDef_14 j I) hIX [] h_step_hyp_42726).toSchemesCurvesNs174
  base_change :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
      (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (schemesCurvesDef_646 k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (schemesCurvesDef_646 k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (schemesCurvesDef_646 k K f))]
      (hI' : SchemesCurvesNs420 (I.comap (pullback.fst p (schemesCurvesDef_646 k K f))))
      (h_exp_le_hyp_114 : SchemesCurvesNs108 (pullback.snd p (schemesCurvesDef_646 k K f))
        (E.map fun D => D.comap (pullback.fst p (schemesCurvesDef_646 k K f)))),
      SchemesCurvesNs566 (pullback.fst p (schemesCurvesDef_646 k K f))
        (A K (pullback p (schemesCurvesDef_646 k K f)) (pullback.snd p (schemesCurvesDef_646 k K f))
          (I.comap (pullback.fst p (schemesCurvesDef_646 k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (schemesCurvesDef_646 k K f))) h_exp_le_hyp_114).toSchemesCurvesNs174
        (A k X p I hI E hE).toSchemesCurvesNs174
  val_fld_6256 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
      (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (schemesCurvesDef_646 k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (schemesCurvesDef_646 k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (schemesCurvesDef_646 k K f))]
      (hI' : SchemesCurvesNs420 (I.comap (pullback.fst p (schemesCurvesDef_646 k K f))))
      (h_exp_le_hyp_114 : SchemesCurvesNs108 (pullback.snd p (schemesCurvesDef_646 k K f))
        (E.map fun D => D.comap (pullback.fst p (schemesCurvesDef_646 k K f)))),
      SchemesCurvesNs138 (pullback.fst p (schemesCurvesDef_646 k K f))
        (A K (pullback p (schemesCurvesDef_646 k K f)) (pullback.snd p (schemesCurvesDef_646 k K f))
          (I.comap (pullback.fst p (schemesCurvesDef_646 k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (schemesCurvesDef_646 k K f))) h_exp_le_hyp_114).toSchemesCurvesNs174
        (A k X p I hI E hE).toSchemesCurvesNs174
  val_fld_4564 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
      (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E),
      (A k X p I hI E hE).idealDef_48 = ⊤
  val_fld_6136 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
      (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (_ : φ ≫ p = p')
      (hI' : SchemesCurvesNs420 (I.comap φ))
      (h_exp_le_hyp_114 : SchemesCurvesNs108 p' (E.map fun D => D.comap φ)),
      SchemesCurvesNs566 φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_exp_le_hyp_114).toSchemesCurvesNs174
        (A k X p I hI E hE).toSchemesCurvesNs174
  val_fld_3690 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
      (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
      (_ : φ ≫ p = p')
      (hI' : SchemesCurvesNs420 (I.comap φ))
      (h_exp_le_hyp_114 : SchemesCurvesNs108 p' (E.map fun D => D.comap φ)),
      SchemesCurvesNs138 φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_exp_le_hyp_114).toSchemesCurvesNs174
        (A k X p I hI E hE).toSchemesCurvesNs174

namespace SchemesCurvesNs956

theorem schemes_curves_prop_of_ideal_scheme_lem_80 {A : IdealSchemeStruct58.{u}} (h : SchemesCurvesNs956 A)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : SchemesCurvesNs420 I)
    (E : List X.IdealSheafData) (hE : SchemesCurvesNs108 p E) :
    (A k X p I hI E hE).IsSchemesCurvesIffPred30 :=
  (SchemesCurvesNs226.schemes_curves_iff_lem_168 _).mpr (h.val_fld_4564 k X p I hI E hE)

end SchemesCurvesNs956

end SchemesCurvesNs936
