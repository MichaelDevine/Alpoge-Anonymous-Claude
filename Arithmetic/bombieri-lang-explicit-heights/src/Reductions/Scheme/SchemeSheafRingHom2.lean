import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeFinsetCard
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AuxNs6572

abbrev schemeSheafListDef_50 : Type (u + 1) :=
  ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData), AuxNs2963 I →
      ∀ E : List X.IdealSheafData, AuxNs918 p E → AuxNs1599 p I E

abbrev schemeRingHomDef_25 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom f)

theorem scheme_eq_of_ring_hom_lem_10 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    schemeRingHomDef_25 k K f = Spec.map (CommRingCat.ofHom f) := rfl

instance h_step_27570 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Surjective (schemeRingHomDef_25 k K f) := by
  have hk : Subsingleton (PrimeSpectrum k) := by
    refine ⟨fun x y => ?_⟩
    have hx : x.asIdeal = ⊥ := x.asIdeal.eq_bot_or_top.resolve_right x.isPrime.ne_top
    have hy : y.asIdeal = ⊥ := y.asIdeal.eq_bot_or_top.resolve_right y.isPrime.ne_top
    exact PrimeSpectrum.ext (hx.trans hy.symm)
  obtain ⟨x⟩ : Nonempty (PrimeSpectrum K) := inferInstance
  refine ⟨fun y => ⟨x, ?_⟩⟩
  exact Subsingleton.elim (α := PrimeSpectrum k) _ _

instance h_step_36374 (k K : Type u) [Field k] [Field K] (f : k →+* K) :
    Flat (schemeRingHomDef_25 k K f) := by
  show Flat (Spec.map (CommRingCat.ofHom f))
  let _inst : Algebra k K := f.toAlgebra
  have aux_sym_10493 : Module.Flat k K := inferInstance
  have hf : RingHom.Flat (CommRingCat.ofHom f).hom := aux_sym_10493
  exact HasRingHomProperty.Spec_iff.mpr hf

structure AuxNs6718 (A : schemeSheafListDef_50.{u}) : Prop where
  pushforward :
    ∀ (k : Type u) [Field k] [CharZero k] (S X : Scheme.{u})
      (pS : S ⟶ Spec (CommRingCat.of k)) (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth pS] [AlgebraicGeometry.LocallyOfFiniteType pS]
      [AlgebraicGeometry.QuasiCompact pS]
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (j : S ⟶ X) [IsClosedImmersion j] (_ : j ≫ p = pS)
      (c : ℕ) (_ : 1 ≤ c) (_ : schemeFinsetCardDef p j c)
      (I : S.IdealSheafData) (hI : AuxNs2963 I)
      (hIX : AuxNs2963 (schemeSheafDef_75 j I))
      (h_step_39188 : AuxNs918 pS ([] : List S.IdealSheafData))
      (h_step_37732 : AuxNs918 p ([] : List X.IdealSheafData)),
      AuxNs6746 j (A k S pS I hI [] h_step_39188).toAuxStruct71
        (A k X p (schemeSheafDef_75 j I) hIX [] h_step_37732).toAuxStruct71
  base_change :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : AuxNs2963 I)
      (E : List X.IdealSheafData) (hE : AuxNs918 p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (schemeRingHomDef_25 k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (schemeRingHomDef_25 k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (schemeRingHomDef_25 k K f))]
      (hI' : AuxNs2963 (I.comap (pullback.fst p (schemeRingHomDef_25 k K f))))
      (h_step_42058 : AuxNs918 (pullback.snd p (schemeRingHomDef_25 k K f))
        (E.map fun D => D.comap (pullback.fst p (schemeRingHomDef_25 k K f)))),
      AuxNs3978 (pullback.fst p (schemeRingHomDef_25 k K f))
        (A K (pullback p (schemeRingHomDef_25 k K f)) (pullback.snd p (schemeRingHomDef_25 k K f))
          (I.comap (pullback.fst p (schemeRingHomDef_25 k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (schemeRingHomDef_25 k K f))) h_step_42058).toAuxStruct71
        (A k X p I hI E hE).toAuxStruct71
  fld_2766 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : AuxNs2963 I)
      (E : List X.IdealSheafData) (hE : AuxNs918 p E)
      (K : Type u) [Field K] [CharZero K] (f : k →+* K)
      [AlgebraicGeometry.Smooth (pullback.snd p (schemeRingHomDef_25 k K f))]
      [AlgebraicGeometry.LocallyOfFiniteType (pullback.snd p (schemeRingHomDef_25 k K f))]
      [AlgebraicGeometry.QuasiCompact (pullback.snd p (schemeRingHomDef_25 k K f))]
      (hI' : AuxNs2963 (I.comap (pullback.fst p (schemeRingHomDef_25 k K f))))
      (h_step_42058 : AuxNs918 (pullback.snd p (schemeRingHomDef_25 k K f))
        (E.map fun D => D.comap (pullback.fst p (schemeRingHomDef_25 k K f)))),
      AuxNs1146 (pullback.fst p (schemeRingHomDef_25 k K f))
        (A K (pullback p (schemeRingHomDef_25 k K f)) (pullback.snd p (schemeRingHomDef_25 k K f))
          (I.comap (pullback.fst p (schemeRingHomDef_25 k K f))) hI'
          (E.map fun D => D.comap (pullback.fst p (schemeRingHomDef_25 k K f))) h_step_42058).toAuxStruct71
        (A k X p I hI E hE).toAuxStruct71
  h_step_37548 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : AuxNs2963 I)
      (E : List X.IdealSheafData) (hE : AuxNs918 p E),
      (A k X p I hI E hE).sheafDef_6 = ⊤
  fld_2714 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : AuxNs2963 I)
      (E : List X.IdealSheafData) (hE : AuxNs918 p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] (_ : φ ≫ p = p')
      (hI' : AuxNs2963 (I.comap φ))
      (h_step_42058 : AuxNs918 p' (E.map fun D => D.comap φ)),
      AuxNs3978 φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_step_42058).toAuxStruct71
        (A k X p I hI E hE).toAuxStruct71
  fld_1639 :
    ∀ (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
      (p : X ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p]
      (I : X.IdealSheafData) (hI : AuxNs2963 I)
      (E : List X.IdealSheafData) (hE : AuxNs918 p E)
      (X' : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p'] [AlgebraicGeometry.LocallyOfFiniteType p']
      [AlgebraicGeometry.QuasiCompact p']
      (φ : X' ⟶ X) [AlgebraicGeometry.Smooth φ] [AlgebraicGeometry.Surjective φ]
      (_ : φ ≫ p = p')
      (hI' : AuxNs2963 (I.comap φ))
      (h_step_42058 : AuxNs918 p' (E.map fun D => D.comap φ)),
      AuxNs1146 φ
        (A k X' p' (I.comap φ) hI' (E.map fun D => D.comap φ) h_step_42058).toAuxStruct71
        (A k X p I hI E hE).toAuxStruct71

namespace AuxNs6718

theorem aux_sym_1737 {A : schemeSheafListDef_50.{u}} (h : AuxNs6718 A)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u})
    (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p]
    (I : X.IdealSheafData) (hI : AuxNs2963 I)
    (E : List X.IdealSheafData) (hE : AuxNs918 p E) :
    (A k X p I hI E hE).auxDef_11702 :=
  (AuxNs1599.aux_iff_lem_1403 _).mpr (h.h_step_37548 k X p I hI E hE)

end AuxNs6718

end AuxNs6572
