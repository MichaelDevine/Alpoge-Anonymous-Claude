import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart17
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936AbsLe2268
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme52
import Reductions.SchemesCurves.SchemesCurvesNs368IdealScheme98

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936.SchemesCurvesNs368

private theorem schemes_curves_le_of_ideal_scheme_lem_128 {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : ∀ V : X.affineOpens, I.ideal V ≤ J.ideal V) : I ≤ J := h

private theorem inj_prop_lem_234 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Injective e.hom.hom :=
  e.commRingCatIsoToRingEquiv.injective

private theorem surj_prop_lem_46 {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective e.hom.hom :=
  e.commRingCatIsoToRingEquiv.surjective

private theorem schemes_curves_le_of_ideal_lem_68 {A B : CommRingCat.{u}} (e : A ≅ B) (I : Ideal A) :
    RingHom.ker e.hom.hom ≤ I := by
  intro x hx
  have hx0 : e.hom.hom x = e.hom.hom 0 := by
    simpa [RingHom.mem_ker] using hx
  have hz : x = 0 := inj_prop_lem_234 e hx0
  simp [hz]

private theorem schemes_curves_prop_of_ideal_lem_136 {R : Type u} [CommRing R] (I : Ideal R)
    (h : I.radical = I) : _root_.IsReduced (R ⧸ I) :=
  (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.radical_eq_iff.mp h)

private theorem schemes_curves_prop_lem_1634 {R S : Type u} [CommRing R] [CommRing S]
    (alg : Algebra R S) (M : Submonoid R) (hloc : @IsLocalization R _ M S _ alg)
    (h_step_hyp_26672 : _root_.IsReduced R) : _root_.IsReduced S :=
  @isReduced_localizationPreserves R _ M S _ alg hloc h_step_hyp_26672

private theorem ideal_prime_eq_lem_28 {R : Type u} [CommRing R]
    (t : Set (PrimeSpectrum R)) :
    (PrimeSpectrum.vanishingIdeal t).radical = PrimeSpectrum.vanishingIdeal t :=
  (PrimeSpectrum.isRadical_vanishingIdeal t).radical

private theorem schemes_curves_prop_of_ideal_scheme_lem_48 {X : Scheme.{u}} (J : X.IdealSheafData)
    (matrix_eq_zero_lem_168 : ∀ U : X.affineOpens, (J.ideal U).radical = J.ideal U) :
    AlgebraicGeometry.IsReduced J.subscheme := by
  have hst : ∀ y : ↥(J.subscheme), _root_.IsReduced ↑((J.subscheme).presheaf.stalk y) := by
    intro y
    obtain ⟨U, hyU, hU⟩ :=
      AlgebraicGeometry.Scheme.schemes_curves_mem_of_scheme_lem_38 (J.subschemeι.base y)
    have hV : IsAffineOpen (J.subschemeι ⁻¹ᵁ U) := hU.preimage J.subschemeι
    have hy : y ∈ J.subschemeι ⁻¹ᵁ U := hyU
    have h_step_hyp_3362 : _root_.IsReduced (↑Γ(X, U) ⧸ J.ideal ⟨U, hU⟩) :=
      schemes_curves_prop_of_ideal_lem_136 _ (matrix_eq_zero_lem_168 ⟨U, hU⟩)
    have h_step_hyp_7254 : _root_.IsReduced ↑Γ(J.subscheme, J.subschemeι ⁻¹ᵁ U) := by
      refine ⟨fun z hz => ?_⟩
      obtain ⟨n, hn⟩ := hz
      apply inj_prop_lem_234 (J.subschemeObjIso ⟨U, hU⟩)
      rw [map_zero]
      refine h_step_hyp_3362.eq_zero _ ⟨n, ?_⟩
      rw [← map_pow, hn, map_zero]
    show _root_.IsReduced
      ↑((J.subscheme).presheaf.stalk ((⟨y, hy⟩ : ↥(J.subschemeι ⁻¹ᵁ U)) : ↥(J.subscheme)))
    exact schemes_curves_prop_lem_1634 _ (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (hV.isLocalization_stalk ⟨y, hy⟩) h_step_hyp_7254
  have := hst
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk _

private theorem ideal_scheme_prop_lem_2 {X : Scheme.{u}} (Z : Closeds ↥X) :
    AlgebraicGeometry.IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  refine schemes_curves_prop_of_ideal_scheme_lem_48 _ (fun U => ?_)
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact ideal_prime_eq_lem_28 _

private theorem ideal_supp_scheme_eq_lem_12 {X : Scheme.{u}} (Z : Closeds ↥X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := rfl

private theorem ideal_scheme_eq_lem_30 {X : Scheme.{u}} (Z : Closeds ↥X) :
    (Scheme.IdealSheafData.vanishingIdeal Z).radical
      = Scheme.IdealSheafData.vanishingIdeal Z := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact Scheme.IdealSheafData.gc.u_l_u_eq_u Z

private theorem ideal_scheme_le_of_supp_lem {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have h' : Z ≤ I.support := h
  exact (Scheme.IdealSheafData.gc I Z).mp h'

private theorem schemes_curves_eq_of_ideal_scheme_lem_366 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (I : Y.IdealSheafData) (hI : I.radical = I) :
    (I.comap f).radical = I.comap f := by
  refine le_antisymm (schemes_curves_le_of_ideal_scheme_lem_128 ?_) (Scheme.IdealSheafData.le_radical _)
  intro V
  have hV : IsAffineOpen (f ''ᵁ (V : X.Opens)) := V.2.image_of_isOpenImmersion f
  have e : (V : X.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : X.Opens)) := fun x hx => ⟨x, hx, rfl⟩
  have mvpoly_poly_coeff_eq_lem_106 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 I f
    ⟨f ''ᵁ (V : X.Opens), hV⟩ V e
  have hiso : f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e
      = (f.appIso (V : X.Opens)).hom := (Scheme.Hom.appIso_hom' f (V : X.Opens)).symm
  have hsurj : Function.Surjective
      (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom := by
    rw [hiso]; exact surj_prop_lem_46 _
  have det_exists_lem_30 : RingHom.ker (f.appLE (f ''ᵁ (V : X.Opens)) (V : X.Opens) e).hom
      ≤ I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩ := by
    rw [hiso]; exact schemes_curves_le_of_ideal_lem_68 _ _
  have h_step_hyp_14436 : (I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩).radical
      = I.ideal ⟨f ''ᵁ (V : X.Opens), hV⟩ := by
    rw [← Scheme.IdealSheafData.radical_ideal, hI]
  have hrw : ((I.comap f).ideal V).radical = (I.comap f).ideal V := by
    rw [mvpoly_poly_coeff_eq_lem_106, ← Ideal.map_radical_of_surjective hsurj det_exists_lem_30, h_step_hyp_14436]
  exact le_of_eq ((Scheme.IdealSheafData.radical_ideal (I.comap f) V).trans hrw)

private theorem scheme_eq_lem_88 {A B : Scheme.{u}} (g : A ⟶ B)
    [AlgebraicGeometry.IsAffineHom g] [AlgebraicGeometry.IsReduced A] :
    (Scheme.Hom.ker g).radical = Scheme.Hom.ker g := by
  refine le_antisymm (schemes_curves_le_of_ideal_scheme_lem_128 ?_) (Scheme.IdealSheafData.le_radical _)
  intro V
  have key : ∀ y : Γ(B, (V : B.Opens)), y ∈ (Scheme.Hom.ker g).ideal V ↔
      (Scheme.Hom.app g (V : B.Opens)).hom y = 0 := by
    intro y
    rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    simp [Scheme.IdealSheafData.ideal_bot, Ideal.mem_comap, Pi.bot_apply, Submodule.mem_bot]
  rw [Scheme.IdealSheafData.radical_ideal]
  intro y hy
  obtain ⟨n, hn⟩ := hy
  refine (key y).2 ?_
  have : _root_.IsReduced Γ(A, g ⁻¹ᵁ (V : B.Opens)) := inferInstance
  refine IsNilpotent.eq_zero ⟨n, ?_⟩
  rw [← map_pow]
  exact (key _).1 hn

private theorem schemes_curves_prop_of_ideal_scheme_lem_220 {X : Scheme.{u}} (H J : X.IdealSheafData)
    (h : H ≤ J) : IsIso (Limits.pullback.snd H.subschemeι J.subschemeι) := by
  have det_exists_lem_30 : Scheme.Hom.ker H.subschemeι ≤ Scheme.Hom.ker J.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι]
    exact h
  have h_closed_hyp_66 : AlgebraicGeometry.IsClosedImmersion.lift H.subschemeι J.subschemeι det_exists_lem_30
      ≫ H.subschemeι = J.subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ det_exists_lem_30
  have h_diff_on_diff_eventually_hyp : AlgebraicGeometry.IsClosedImmersion.lift H.subschemeι J.subschemeι det_exists_lem_30
      ≫ H.subschemeι = 𝟙 J.subscheme ≫ J.subschemeι := by
    rw [h_closed_hyp_66, Category.id_comp]
  refine ⟨Limits.pullback.lift _ _ h_diff_on_diff_eventually_hyp, ?_, Limits.pullback.lift_snd _ _ h_diff_on_diff_eventually_hyp⟩
  apply Limits.pullback.hom_ext
  · rw [Category.assoc, Limits.pullback.lift_fst, Category.id_comp]
    have hmono : Mono H.subschemeι := inferInstance
    apply hmono.right_cancellation
    rw [Category.assoc, h_closed_hyp_66, Limits.pullback.condition]
  · rw [Category.assoc, Limits.pullback.lift_snd, Category.comp_id, Category.id_comp]

private theorem ideal_scheme_eq_of_supp_lem_2 {X : Scheme.{u}} (H : X.IdealSheafData)
    (Z : Closeds ↥X) (h_step_hyp_13196 : (Z : Set ↥X) ⊆ (H.support : Set ↥X))
    (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = H.subschemeι.base ⁻¹' (Z : Set ↥X)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι =
      Scheme.IdealSheafData.vanishingIdeal S := by
  have h_step_hyp_26672 : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := ideal_scheme_prop_lem_2 Z
  have h_le_hyp_15222 : H ≤ Scheme.IdealSheafData.vanishingIdeal Z :=
    ideal_scheme_le_of_supp_lem H Z h_step_hyp_13196
  have : IsIso (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    schemes_curves_prop_of_ideal_scheme_lem_220 H _ h_le_hyp_15222
  have : AlgebraicGeometry.IsOpenImmersion (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) := inferInstance
  have : AlgebraicGeometry.IsReduced (Limits.pullback H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι) :=
    AlgebraicGeometry.isReduced_of_isOpenImmersion (Limits.pullback.snd H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)
  have h_integral_hyp_2 : ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).radical
      = (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι :=
    scheme_eq_lem_88 (Limits.pullback.fst H.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι)
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).support = S := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    show ⇑H.subschemeι ⁻¹'
      ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set ↥X) = (S : Set ↥(H.subscheme))
    rw [ideal_supp_scheme_eq_lem_12, hS]
  calc (Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι
      = ((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).radical := h_integral_hyp_2.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal Z).comap H.subschemeι).support) :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal S := by rw [hsupp]

private theorem ideal_supp_scheme_eq_lem_8 {W : Scheme.{u}} (U : W.Opens) (T : Closeds ↥W) :
    ((((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).support) : Set ↥(U.toScheme))
      = U.ι.base ⁻¹' (T : Set ↥W) := by
  rw [Scheme.IdealSheafData.support_comap]
  show ⇑U.ι ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal T).support : Set ↥W)
    = ⇑U.ι ⁻¹' (T : Set ↥W)
  rw [ideal_supp_scheme_eq_lem_12]

private theorem ideal_supp_scheme_eq_lem {W : Scheme.{u}} (U : W.Opens)
    (T : Closeds ↥W) :
    (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι
      = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).support) := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  exact (schemes_curves_eq_of_ideal_scheme_lem_366 U.ι _ (ideal_scheme_eq_lem_30 T)).symm

private theorem ideal_scheme_le_of_supp_lem_2 {W : Scheme.{u}} (U : W.Opens)
    (H : (U.toScheme).IdealSheafData) (T : Closeds ↥W)
    (h_step_hyp_36386 : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme))) :
    H ≤ (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι := by
  rw [ideal_supp_scheme_eq_lem U T]
  refine ideal_scheme_le_of_supp_lem H _ ?_
  rw [ideal_supp_scheme_eq_lem_8]
  exact h_step_hyp_36386

private theorem ideal_scheme_eq_of_supp_lem {W : Scheme.{u}} (U : W.Opens)
    (H : (U.toScheme).IdealSheafData)
    (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W))
    (h_step_hyp_36386 : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme))) :
    ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).comap H.subschemeι =
      Scheme.IdealSheafData.vanishingIdeal S := by
  rw [ideal_supp_scheme_eq_lem U T]
  refine ideal_scheme_eq_of_supp_lem_2 H _ ?_ S ?_
  · rw [ideal_supp_scheme_eq_lem_8]
    exact h_step_hyp_36386
  · rw [hS, ideal_supp_scheme_eq_lem_8, ← Set.preimage_comp]
    rfl

private theorem schemes_curves_eq_of_ideal_scheme_lem_138 {X Y : Scheme.{u}} (f : X ⟶ Y) (I : Y.IdealSheafData) :
    ∃ α : (I.comap f).subscheme ⟶ Limits.pullback f I.subschemeι,
      IsIso α ∧ α ≫ Limits.pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
  ⟨(I.comapIso f).hom, inferInstance, Scheme.IdealSheafData.comapIso_hom_fst I f⟩

private theorem schemes_curves_prop_of_ideal_scheme_lem_90 {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (I : Y.IdealSheafData) (g : Y ⟶ S)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (I.subschemeι ≫ g))
    (hsnd : AlgebraicGeometry.Smooth (Limits.pullback.snd f I.subschemeι)) :
    AlgebraicGeometry.Smooth ((I.comap f).subschemeι ≫ f ≫ g) := by
  obtain ⟨α, hα, h_step_hyp_13642⟩ := schemes_curves_eq_of_ideal_scheme_lem_138 f I
  have key : (I.comap f).subschemeι ≫ f ≫ g
      = α ≫ (Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ g) := by
    calc (I.comap f).subschemeι ≫ f ≫ g
        = (α ≫ Limits.pullback.fst f I.subschemeι) ≫ f ≫ g := by rw [h_step_hyp_13642]
      _ = α ≫ ((Limits.pullback.fst f I.subschemeι ≫ f) ≫ g) := by simp
      _ = α ≫ ((Limits.pullback.snd f I.subschemeι ≫ I.subschemeι) ≫ g) := by
            rw [Limits.pullback.condition]
      _ = α ≫ (Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ g) := by simp
  rw [key]
  have := hα
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have := hsnd
  infer_instance

private theorem schemes_curves_exists_lem_298 (α : Type u) [TopologicalSpace α] (x : α) :
    ∃ C ∈ irreducibleComponents α, x ∈ C :=
  ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x,
    mem_irreducibleComponent⟩

theorem ideal_scheme_eq_lem_38 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (T : Closeds ↥Y) (S : Closeds ↥X)
    (hS : (S : Set ↥X) = f.base ⁻¹' (T : Set ↥Y)) :
    (Scheme.IdealSheafData.vanishingIdeal T).comap f =
      Scheme.IdealSheafData.vanishingIdeal S := by
  have h_integral_hyp_2 := schemes_curves_eq_of_ideal_scheme_lem_366 f
    (Scheme.IdealSheafData.vanishingIdeal T) (ideal_scheme_eq_lem_30 T)
  have hsupp : ((Scheme.IdealSheafData.vanishingIdeal T).comap f).support = S := by
    apply SetLike.coe_injective
    rw [Scheme.IdealSheafData.support_comap]
    show ⇑f ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal T).support : Set ↥Y) = (S : Set ↥X)
    rw [ideal_supp_scheme_eq_lem_12, hS]
  calc (Scheme.IdealSheafData.vanishingIdeal T).comap f
      = ((Scheme.IdealSheafData.vanishingIdeal T).comap f).radical := h_integral_hyp_2.symm
    _ = Scheme.IdealSheafData.vanishingIdeal
          (((Scheme.IdealSheafData.vanishingIdeal T).comap f).support) :=
        Scheme.IdealSheafData.vanishingIdeal_support.symm
    _ = Scheme.IdealSheafData.vanishingIdeal S := by rw [hsupp]

theorem schemes_curves_eq_of_ideal_scheme_lem_370 (X : Scheme.{u}) (I : X.IdealSheafData) :
    I.comap I.subschemeι = ⊥ := by
  refine le_antisymm ?_ bot_le
  have h := Scheme.IdealSheafData.comap_map_le (⊥ : (I.subscheme).IdealSheafData) I.subschemeι
  rwa [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι] at h

theorem schemes_curves_eq_lem_3694 : IsIdealSuppSchemeSubsetPred.{u} := by
  intro W N U H T S x hS h_step_hyp_36386 hN
  simp only [ideal_scheme_eq_lem_12] at hN ⊢
  obtain ⟨V, hxV, h_step_hyp_53082⟩ := (schemes_curves_mem_of_ideal_scheme_lem_52 _ _ _).1 hN
  have hrange : Set.range ⇑(((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι ≫ H.subschemeι ≫ U.ι)
      ⊆ Set.range ⇑V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    have hy : ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι y
        ∈ (((H.subschemeι ≫ U.ι) ⁻¹ᵁ V : (H.subscheme).Opens) : Set ↥(H.subscheme)) := by
      rw [← Scheme.Opens.range_ι ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V)]
      exact ⟨y, rfl⟩
    exact hy
  obtain ⟨g, hg⟩ : ∃ g : ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).toScheme ⟶ V.toScheme,
      g ≫ V.ι = ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι ≫ H.subschemeι ≫ U.ι :=
    ⟨AlgebraicGeometry.IsOpenImmersion.lift V.ι _ hrange,
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ hrange⟩
  refine (schemes_curves_mem_of_ideal_scheme_lem_52 _ _ _).2 ⟨(H.subschemeι ≫ U.ι) ⁻¹ᵁ V, hxV, ?_⟩
  have e : ∀ I : W.IdealSheafData,
      ((I.comap U.ι).comap H.subschemeι).comap ((H.subschemeι ≫ U.ι) ⁻¹ᵁ V).ι
        = (I.comap V.ι).comap g := by
    intro I
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
      ← hg, ← Scheme.IdealSheafData.comap_comp]
  rw [e N, h_step_hyp_53082, ← e, ideal_scheme_eq_of_supp_lem U H T S hS h_step_hyp_36386]

theorem schemes_curves_prop_of_ideal_scheme_lem_164 {X S : Scheme.{u}} (f : X ⟶ S) {K K' : X.IdealSheafData}
    (h : K = K') (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (K'.subschemeι ≫ f)) :
    AlgebraicGeometry.Smooth (K.subschemeι ≫ f) := by
  subst h
  exact polynomial_rings_eq_of_mvpoly_poly_lem_560

theorem schemes_curves_prop_of_ideal_scheme_lem_386 {X Y S : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] (I : Y.IdealSheafData) (g : Y ⟶ S)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (I.subschemeι ≫ g)) :
    AlgebraicGeometry.Smooth ((I.comap f).subschemeι ≫ f ≫ g) := by
  have : AlgebraicGeometry.Smooth (Limits.pullback.snd f I.subschemeι) := inferInstance
  exact schemes_curves_prop_of_ideal_scheme_lem_90 f I g polynomial_rings_eq_of_mvpoly_poly_lem_560 inferInstance

theorem schemes_curves_prop_of_ideal_supp_lem_66 {k : Type u} [Field k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData)
    (_hH : SchemesCurvesNs936.IsIdealSchemePropPred2 (U.ι ≫ p) H)
    (T : Closeds ↥W) (S : Closeds ↥(H.subscheme))
    (hS : (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W))
    (h_step_hyp_36386 : (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)))
    (hT : AlgebraicGeometry.Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal S).subschemeι ≫ H.subschemeι ≫ U.ι ≫ p) := by
  have val_fld_5610 := ideal_scheme_eq_of_supp_lem U H T S hS h_step_hyp_36386
  refine schemes_curves_prop_of_ideal_scheme_lem_164 (H.subschemeι ≫ U.ι ≫ p) val_fld_5610.symm ?_
  have matrix_eq_zero_lem_168 : AlgebraicGeometry.Smooth
      (((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι ≫ U.ι ≫ p) :=
    schemes_curves_prop_of_ideal_scheme_lem_386 U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT
  have : IsIso (Limits.pullback.snd H.subschemeι
      ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι) :=
    schemes_curves_prop_of_ideal_scheme_lem_220 H _ (ideal_scheme_le_of_supp_lem_2 U H T h_step_hyp_36386)
  have hsnd : AlgebraicGeometry.Smooth (Limits.pullback.snd H.subschemeι
      ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι).subschemeι) := inferInstance
  exact schemes_curves_prop_of_ideal_scheme_lem_90 H.subschemeι
    ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) (U.ι ≫ p) matrix_eq_zero_lem_168 hsnd

theorem ideal_scheme_eq_of_irred_lem {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (T : Closeds ↥W)
    (h_irred_hyp_64 : IsIrreducible (T : Set ↥W))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p))
    (hcomp : ∀ C ∈ irreducibleComponents ↥W, ¬ C ⊆ (T : Set ↥W))
    (x : ↥W) (hx : x ∈ (T : Set ↥W)) :
    SchemesCurvesNs936.idealIdealDef_62 (Scheme.IdealSheafData.vanishingIdeal T) x = 1 := by
  have hp' : AlgebraicGeometry.Smooth p := hp
  have h_step_hyp_30618 : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p) := polynomial_rings_eq_of_mvpoly_poly_lem_560
  have h_le_hyp_12500 : (Scheme.IdealSheafData.vanishingIdeal T).support = T :=
    ideal_supp_scheme_eq_lem_12 T
  have h_step_hyp_54742 : x ∈ (Scheme.IdealSheafData.vanishingIdeal T).support := by
    rw [h_le_hyp_12500]; exact hx
  obtain ⟨U, m, c, S, hxU, hU, hD⟩ :=
    SchemesCurvesNs936.schemes_curves_exists_of_ideal_supp_lem_4 p
      (Scheme.IdealSheafData.vanishingIdeal T) x h_step_hyp_54742
  rcases S.eq_empty_or_nonempty with h_sum_hyp_216 | ⟨j, hj⟩
  · exfalso
    have key : ∀ y : ↥(U.toScheme),
        SchemesCurvesNs936.idealIdealDef_62 (Scheme.IdealSheafData.vanishingIdeal T) (U.ι.base y) = ⊤ := by
      intro y
      have h1 : SchemesCurvesNs936.idealSchemeIdealDef_4 (Scheme.IdealSheafData.vanishingIdeal T) U
          = c.mvpolyPolyIdealDef_54 (∅ : Finset (Fin m)) := by rw [hD, h_sum_hyp_216]
      have h2 : (Scheme.IdealSheafData.vanishingIdeal T).comap U.ι
          = (⊥ : (SchemesCurvesNs936.schemeDef_144 k m).IdealSheafData).comap c.map := by
        rw [← SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_962, h1, SchemesCurvesNs936.SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210,
          SchemesCurvesNs936.schemes_curves_eq_lem_3544]
      have h3 : SchemesCurvesNs936.IsIdealPrimeAbsExistsPred4 ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) y
          = SchemesCurvesNs936.IsIdealPrimeAbsExistsPred4 (⊥ : (U.toScheme).IdealSheafData) y := by
        rw [h2, SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_734, SchemesCurvesNs936.ideal_eq_of_scheme_lem_90, Ideal.map_bot,
          SchemesCurvesNs936.ideal_eq_of_scheme_lem_90]
      have h4 : SchemesCurvesNs936.idealIdealDef_62 ((Scheme.IdealSheafData.vanishingIdeal T).comap U.ι) y = ⊤ := by
        rw [SchemesCurvesNs936.schemes_curves_eq_of_ideal_lem_354 h3, SchemesCurvesNs936.ideal_le_lem_32]
      exact (SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_672 U.ι
        (Scheme.IdealSheafData.vanishingIdeal T) y).symm.trans h4
    have hUT : (U : Set ↥W) ⊆ (T : Set ↥W) := by
      intro z hz
      have hrange : Set.range U.ι.base = (U : Set ↥W) := by simp
      obtain ⟨y, rfl⟩ : z ∈ Set.range U.ι.base := by rw [hrange]; exact hz
      have core_arithmetic_eq_lem_23628 : (1 : ℕ∞) ≤ SchemesCurvesNs936.idealIdealDef_62 (Scheme.IdealSheafData.vanishingIdeal T)
          (U.ι.base y) := by
        rw [key y]; exact le_top
      have h7 := (SchemesCurvesNs936.supp_iff_of_ideal_lem_12 _ _).1 core_arithmetic_eq_lem_23628
      rw [h_le_hyp_12500] at h7
      exact h7
    obtain ⟨C, hC, hxC⟩ := schemes_curves_exists_lem_298 (↥W) x
    refine hcomp C hC ?_
    intro z hzC
    by_contra h_eq_hyp_6356
    obtain ⟨w, h_step_hyp_59352, h_mem_hyp_2694, h_mem_hyp_3222⟩ := hC.1.2 (U : Set ↥W) ((T : Set ↥W)ᶜ) U.isOpen
      T.2.isOpen_compl ⟨x, hxC, hxU⟩ ⟨z, hzC, h_eq_hyp_6356⟩
    exact h_mem_hyp_3222 (hUT h_mem_hyp_2694)
  · exact SchemesCurvesNs936.schemes_curves_eq_of_ideal_supp_lem_6 p hU c S j hj
      (Scheme.IdealSheafData.vanishingIdeal T) hD x hxU h_step_hyp_54742

end SchemesCurvesNs936.SchemesCurvesNs368

end
