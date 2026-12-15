import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemeSchemesCurvesMem
import Reductions.MatrixLinear.IsRegularLocalRingIdealSubmoduleCard

universe u v

open CategoryTheory AlgebraicGeometry

namespace SchemesCurvesNs936

private theorem ideal_prime_le_lem_6 (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    (hle : p ≤ Ideal.under R Q) :
    ∃ P : Ideal S, P ≤ Q ∧ P.IsPrime ∧ Ideal.under R P = p := by
  rcases eq_or_lt_of_le hle with h | h
  · exact ⟨Q, le_rfl, ‹Q.IsPrime›, h.symm⟩
  · obtain ⟨P, hPQ, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := R) Q h
    exact ⟨P, hPQ, hP, hlo.over.symm⟩

private theorem ideal_prime_le_lem_14 (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (n : ℕ) :
    ∀ (p : LTSeries (PrimeSpectrum R)), p.length = n →
      ∀ (Q : Ideal S), Q.IsPrime → p.last.asIdeal ≤ Ideal.under R Q →
        ∃ q : LTSeries (PrimeSpectrum S), q.length = n ∧ q.last.asIdeal ≤ Q ∧
          Ideal.under R q.last.asIdeal = p.last.asIdeal := by
  induction n with
  | zero =>
      intro p hp Q hQ hle
      have := hQ
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, h_eq_hyp_5534⟩ := ideal_prime_le_lem_6 R S p.last.asIdeal Q hle
      exact ⟨RelSeries.singleton _ ⟨P, hP⟩, rfl, hPQ, h_eq_hyp_5534⟩
  | succ n ih =>
      intro p hp Q hQ hle
      have := hQ
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, h_eq_hyp_5534⟩ := ideal_prime_le_lem_6 R S p.last.asIdeal Q hle
      have hlen : p.length ≠ 0 := by omega
      have hlt : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hlen
      have h_ideal_lt_hyp_2 : p.eraseLast.last.asIdeal < p.last.asIdeal :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt
      have hlen' : p.eraseLast.length = n := by
        have := RelSeries.eraseLast_length p
        omega
      have hle' : p.eraseLast.last.asIdeal ≤ Ideal.under R P := by
        rw [h_eq_hyp_5534]
        exact le_of_lt h_ideal_lt_hyp_2
      obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540, hq3⟩ := ih p.eraseLast hlen' P hP hle'
      have coeff_ne_zero_of_val_lem : q.last.asIdeal ≠ P := by
        intro h
        rw [h, h_eq_hyp_5534] at hq3
        exact (ne_of_lt h_ideal_lt_hyp_2) hq3.symm
      have hrel : q.last < (⟨P, hP⟩ : PrimeSpectrum S) :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne norm_le_lem_540 coeff_ne_zero_of_val_lem)
      refine ⟨q.snoc ⟨P, hP⟩ hrel, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, polynomial_rings_eq_lem_774]
      · rw [RelSeries.last_snoc]; exact hPQ
      · rw [RelSeries.last_snoc]; exact h_eq_hyp_5534

private theorem schemes_curves_le_lem_38 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Algebra.HasGoingDown R S] :
    ringKrullDim R ≤ ringKrullDim S := by
  have key : ∀ p : LTSeries (PrimeSpectrum R), (p.length : WithBot ℕ∞) ≤ ringKrullDim S := by
    intro p
    have hmax : p.last.asIdeal ≤ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal p.last.isPrime.ne_top
    have hp : p.last.asIdeal ≤ Ideal.under R (IsLocalRing.maximalIdeal S) := by
      intro x hx
      exact map_nonunit (algebraMap R S) x (hmax hx)
    obtain ⟨q, polynomial_rings_eq_lem_774, -, -⟩ :=
      ideal_prime_le_lem_14 R S p.length p rfl (IsLocalRing.maximalIdeal S)
        inferInstance hp
    calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := by rw [polynomial_rings_eq_lem_774]
      _ ≤ ringKrullDim S := Order.LTSeries.length_le_krullDim q
  exact iSup_le key

private theorem ideal_le_lem_18 (R S : Type*) [CommRing R] [CommRing S] [IsNoetherianRing R]
    [Algebra R S] (I : Ideal R) :
    (Ideal.map (algebraMap R S) I).spanFinrank ≤ I.spanFinrank := by
  obtain ⟨s, hcard, h_mem_hyp_2074⟩ := Submodule.exists_span_set_card_eq_spanRank I
  have h_submodule_hyp_44 : Submodule.FG (I : Submodule R R) := IsNoetherian.noetherian I
  have hrank : I.spanRank = (I.spanFinrank : Cardinal) :=
    Submodule.FG.spanRank_eq_spanFinrank h_submodule_hyp_44
  have hslt : Cardinal.mk s < Cardinal.aleph0 := by
    rw [hcard, hrank]
    exact Cardinal.natCast_lt_aleph0
  have h_eq_hyp_4730 : Ideal.span s = I := h_mem_hyp_2074
  have h_ideal_hyp_124 : Ideal.map (algebraMap R S) I = Ideal.span ((algebraMap R S) '' s) := by
    rw [← h_eq_hyp_4730, Ideal.map_span]
  have h1 : (Ideal.map (algebraMap R S) I).spanRank ≤ Cardinal.mk ((algebraMap R S) '' s) := by
    rw [h_ideal_hyp_124]
    exact Submodule.spanRank_span_le_card _
  have h2 := Cardinal.mk_image_le_lift (f := (algebraMap R S : R → S)) (s := s)
  have h_step_hyp_13714 : Cardinal.lift.{_, _} (Cardinal.mk s) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mpr hslt
  have h4 : Cardinal.mk ((algebraMap R S) '' s) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mp (lt_of_le_of_lt h2 h_step_hyp_13714)
  have h3 : Cardinal.toNat (Cardinal.mk ((algebraMap R S) '' s)) ≤
      Cardinal.toNat (Cardinal.mk s) := by
    have := Cardinal.toNat_le_toNat h2 h_step_hyp_13714
    rwa [Cardinal.toNat_lift, Cardinal.toNat_lift] at this
  calc (Ideal.map (algebraMap R S) I).spanFinrank
      = Cardinal.toNat (Ideal.map (algebraMap R S) I).spanRank :=
        Submodule.spanFinrank.eq_def _
    _ ≤ Cardinal.toNat (Cardinal.mk ((algebraMap R S) '' s)) := Cardinal.toNat_le_toNat h1 h4
    _ ≤ Cardinal.toNat (Cardinal.mk s) := h3
    _ = I.spanFinrank := by rw [hcard, ← Submodule.spanFinrank.eq_def]

private theorem schemes_curves_le_of_ideal_lem_130 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    (hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S)) :
    ringKrullDim S ≤ ringKrullDim R := by
  have : IsNoetherianRing R := inferInstance
  have coeff_ne_zero_of_val_lem : IsLocalRing.maximalIdeal S ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have hh : (IsLocalRing.maximalIdeal S).height ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ coeff_ne_zero_of_val_lem
  have hfr : (IsLocalRing.maximalIdeal S).spanFinrank ≤
      (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact ideal_le_lem_18 R S _
  have hR := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R))
  rw [← hR, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
  have h : (IsLocalRing.maximalIdeal S).height ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : ℕ∞) :=
    le_trans hh (Nat.cast_le.mpr hfr)
  exact_mod_cast h

theorem schemes_curves_eq_lem_2826 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    ringKrullDim S = ringKrullDim R := by
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have : Algebra.HasGoingDown R S := inferInstance
  have h1 : ringKrullDim R ≤ ringKrullDim S := schemes_curves_le_lem_38 R S
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  exact le_antisymm (schemes_curves_le_of_ideal_lem_130 R S hmax) h1

theorem schemes_curves_prop_lem_100 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    _root_.IsRegularLocalRing S := by
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have hdim : ringKrullDim S = ringKrullDim R := schemes_curves_eq_lem_2826 R S
  have hR : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    (isRegularLocalRing_iff R).mp inferInstance
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  have h4 : (IsLocalRing.maximalIdeal S).spanFinrank
      ≤ (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact ideal_le_lem_18 R S _
  have hh : (IsLocalRing.maximalIdeal S).height
      ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have h_val_hyp_138 : ringKrullDim S ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
    exact_mod_cast hh
  refine (isRegularLocalRing_iff S).mpr (le_antisymm ?_ h_val_hyp_138)
  rw [hdim, ← hR]
  exact_mod_cast h4

private theorem schemes_curves_prop_of_ideal_prime_lem_20 {X : Scheme.{u}} (R : Type u) [CommRing R]
    (hreg : ∀ (p : Ideal R) (hp : p.IsPrime),
      _root_.IsRegularLocalRing (@Localization.AtPrime R _ p hp))
    (e : X ≅ Spec (CommRingCat.of R)) (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  let y : PrimeSpectrum R := e.hom.base x
  have hp : y.asIdeal.IsPrime := y.isPrime
  have h1 : _root_.IsRegularLocalRing (@Localization.AtPrime R _ y.asIdeal hp) :=
    hreg y.asIdeal hp
  have h2 : IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R y
  have e2 : Localization.AtPrime y.asIdeal ≃+* ((Spec.structureSheaf R).presheaf.stalk y) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      ((Spec.structureSheaf R).presheaf.stalk y)).toRingEquiv
  have h3 : _root_.IsRegularLocalRing ((Spec.structureSheaf R).presheaf.stalk y) :=
    IsRegularLocalRing.of_ringEquiv e2
  have h4 : IsIso (e.hom.stalkMap x) := inferInstance
  have matrix_linear_eq_lem_9940 : ((Spec.structureSheaf R).presheaf.stalk y) ≃+* (X.presheaf.stalk x) :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv matrix_linear_eq_lem_9940

theorem schemes_curves_prop_lem_434 (k : Type u) [Field k] (n : Type u) [Finite n]
    (x : AffineSpace n (Spec (CommRingCat.of k))) :
    _root_.IsRegularLocalRing ((AffineSpace n (Spec (CommRingCat.of k))).presheaf.stalk x) :=
  schemes_curves_prop_of_ideal_prime_lem_20 (MvPolynomial n k)
    (fun p hp => by have := hp; infer_instance)
    (AffineSpace.SpecIso n (CommRingCat.of k)) x

private theorem schemes_curves_prop_of_scheme_lem_604 {Y Z : Scheme.{u}} (f : Y ⟶ Z) (y : Y)
    (IsConvexMeasureExistsPred82 : _root_.IsRegularLocalRing (Z.presheaf.stalk (f.base y)))
    (matrix_linear_exists_of_mvpoly_poly_lem_80 : (f.stalkMap y).hom.Flat)
    (h_step_hyp_46826 : (f.stalkMap y).hom.EssFiniteType)
    (hfu : (f.stalkMap y).hom.FormallyUnramified) :
    _root_.IsRegularLocalRing (Y.presheaf.stalk y) := by
  have := IsConvexMeasureExistsPred82
  let _ : Algebra (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := matrix_linear_exists_of_mvpoly_poly_lem_80
  have : Algebra.EssFiniteType (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := h_step_hyp_46826
  have : Algebra.FormallyUnramified (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := hfu
  have : IsNoetherianRing (Y.presheaf.stalk y) :=
    Algebra.EssFiniteType.isNoetherianRing
      (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)
  exact schemes_curves_prop_lem_100
    (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)

private theorem schemes_curves_prop_of_scheme_lem_404 {X : Scheme.{u}} (U : X.Opens) (y : U)
    (h : _root_.IsRegularLocalRing (U.toScheme.presheaf.stalk y)) :
    _root_.IsRegularLocalRing (X.presheaf.stalk y.1) := by
  have := h
  exact IsRegularLocalRing.of_ringEquiv (U.stalkIso y).commRingCatIsoToRingEquiv

theorem schemes_curves_prop_of_scheme_lem_370 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, m, hxU, -, ⟨c⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p x
  have := c.val_fld_5402
  have hreg : _root_.IsRegularLocalRing
      ((schemeDef_144 k m).presheaf.stalk (c.map.base (⟨x, hxU⟩ : U))) :=
    schemes_curves_prop_lem_434 k (ULift.{u} (Fin m)) _
  have h2 : _root_.IsRegularLocalRing (U.toScheme.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    schemes_curves_prop_of_scheme_lem_604 c.map (⟨x, hxU⟩ : U) hreg
      (AlgebraicGeometry.Flat.stalkMap c.map (⟨x, hxU⟩ : U))
      (AlgebraicGeometry.LocallyOfFiniteType.stalkMap c.map (⟨x, hxU⟩ : U))
      (AlgebraicGeometry.FormallyUnramified.stalkMap c.map (⟨x, hxU⟩ : U))
  exact schemes_curves_prop_of_scheme_lem_404 U (⟨x, hxU⟩ : U) h2

theorem schemes_curves_prop_of_scheme_lem_120 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  have : _root_.IsRegularLocalRing (X.presheaf.stalk x) :=
    schemes_curves_prop_of_scheme_lem_370 p x
  exact IsRegularLocalRing.matrix_linear_prop_of_convex_lem _

theorem schemes_curves_prop_of_scheme_lem_18 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  have := hp
  exact schemes_curves_prop_of_scheme_lem_370 p x

theorem schemes_curves_prop_of_scheme_lem_610 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  have := hp
  exact schemes_curves_prop_of_scheme_lem_120 p x

theorem schemes_curves_prop_of_scheme_lem_194 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    have := schemes_curves_prop_of_scheme_lem_120 p x
    infer_instance
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk X

theorem schemes_curves_prop_of_scheme_lem_508 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) :
    IsReduced X := by
  have := hp
  exact schemes_curves_prop_of_scheme_lem_194 p

theorem schemes_curves_prop_of_scheme_lem_568 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    _root_.IsReduced (X.presheaf.stalk x) := by
  have := schemes_curves_prop_of_scheme_lem_610 p hp x
  infer_instance

theorem ideal_supp_scheme_eq_lem_10 {k : Type u} [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z : P.IdealSheafData)
    (IsConvexMeasureExistsPred82 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    Scheme.IdealSheafData.vanishingIdeal Z.support = Z := by
  have := IsConvexMeasureExistsPred82
  have : AlgebraicGeometry.IsReduced Z.subscheme := schemes_curves_prop_of_scheme_lem_194 (Z.subschemeι ≫ p)
  have key : ∀ U : P.affineOpens, (Z.ideal U).radical = Z.ideal U := by
    intro U
    have hq : _root_.IsReduced (Γ(P, U.1) ⧸ Z.ideal U) := by
      have e := (Z.subschemeObjIso U).commRingCatIsoToRingEquiv
      refine ⟨fun x hx => ?_⟩
      obtain ⟨n, hn⟩ := hx
      have h1 : IsNilpotent (e.symm x) := ⟨n, by rw [← map_pow, hn, map_zero]⟩
      have h2 : e.symm x = 0 := h1.eq_zero
      have h3 := congrArg e h2
      simpa using h3
    have h_integral_hyp_2 : (Z.ideal U).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr hq
    exact le_antisymm h_integral_hyp_2 Ideal.le_radical
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  ext U x
  rw [Scheme.IdealSheafData.radical_ideal, key U]

private theorem ideal_prime_eq_lem_34 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (N : ℕ) (M : Ideal S)
    (h : ∃ p : LTSeries (PrimeSpectrum S), p.length = N ∧ p.last.asIdeal = M) :
    ∃ p : LTSeries (PrimeSpectrum R), p.length = N ∧
      p.last.asIdeal = Ideal.comap (e : R →+* S) M := by
  obtain ⟨p, hl, hlast⟩ := h
  have hinj : Function.Injective (Ideal.comap (e : R →+* S)) :=
    Ideal.comap_injective_of_surjective _ e.surjective
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : StrictMono fun Q : PrimeSpectrum S => PrimeSpectrum.comap (e : R →+* S) Q := by
    intro x y hxy
    have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    show Ideal.comap (e : R →+* S) x.asIdeal < Ideal.comap (e : R →+* S) y.asIdeal
    exact lt_of_le_of_ne (Ideal.comap_mono h1.le) fun h_zmod_eq_hyp_14 => h1.ne (hinj h_zmod_eq_hyp_14)
  refine ⟨LTSeries.map p _ polynomial_rings_eq_of_mvpoly_poly_lem_560, hl, ?_⟩
  show Ideal.comap (e : R →+* S) p.last.asIdeal = Ideal.comap (e : R →+* S) M
  rw [hlast]

private theorem schemes_curves_eq_of_poly_ideal_lem {B : Type*} [CommRing B] {I J : Ideal B}
    (h : Ideal.map (Polynomial.C : B →+* Polynomial B) I
      = Ideal.map (Polynomial.C : B →+* Polynomial B) J) : I = J := by
  ext a
  constructor
  · intro ha
    have h1 : (Polynomial.C a) ∈ Ideal.map (Polynomial.C : B →+* Polynomial B) I :=
      Ideal.mem_map_of_mem _ ha
    rw [h] at h1
    have h2 := Ideal.mem_map_C_iff.mp h1 0
    simpa using h2
  · intro ha
    have h1 : (Polynomial.C a) ∈ Ideal.map (Polynomial.C : B →+* Polynomial B) J :=
      Ideal.mem_map_of_mem _ ha
    rw [← h] at h1
    have h2 := Ideal.mem_map_C_iff.mp h1 0
    simpa using h2

private noncomputable def polyPrimePrimeDef {B : Type*} [CommRing B] (x : PrimeSpectrum B) :
    PrimeSpectrum (Polynomial B) :=
  ⟨Ideal.map (Polynomial.C : B →+* Polynomial B) x.asIdeal, by
    have := x.isPrime
    exact Ideal.isPrime_map_C_of_isPrime⟩

private theorem schemes_curves_prop_lem_1072 {B : Type*} [CommRing B] :
    StrictMono (polyPrimePrimeDef (B := B)) := by
  intro x y hxy
  have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
  refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
  show Ideal.map (Polynomial.C : B →+* Polynomial B) x.asIdeal
      < Ideal.map (Polynomial.C : B →+* Polynomial B) y.asIdeal
  exact lt_of_le_of_ne (Ideal.map_mono h1.le) fun h_zmod_eq_hyp_14 => h1.ne (schemes_curves_eq_of_poly_ideal_lem h_zmod_eq_hyp_14)

private theorem poly_ideal_prime_eq_lem {B : Type*} [CommRing B] [IsJacobsonRing B] (N : ℕ)
    (hB : ∀ p : Ideal B, p.IsMaximal →
      ∃ q : LTSeries (PrimeSpectrum B), q.length = N ∧ q.last.asIdeal = p)
    (P : Ideal (Polynomial B)) (hP : P.IsMaximal) :
    ∃ q : LTSeries (PrimeSpectrum (Polynomial B)), q.length = N + 1 ∧ q.last.asIdeal = P := by
  have := hP
  have h_step_hyp_17222 : (Ideal.comap (Polynomial.C : B →+* Polynomial B) P).IsMaximal :=
    Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := hB _ h_step_hyp_17222
  have hmaple : Ideal.map (Polynomial.C : B →+* Polynomial B)
      (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) ≤ P :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have h_ideal_hyp_30 : Ideal.map (Polynomial.C : B →+* Polynomial B)
      (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) ≠ P := by
    intro h_zmod_eq_hyp_14
    have hX : (Polynomial.X : Polynomial B) ∉ P := by
      rw [← h_zmod_eq_hyp_14]
      intro h_mem_hyp_390
      have h1 := Ideal.mem_map_C_iff.mp h_mem_hyp_390 1
      rw [Polynomial.coeff_X_one] at h1
      exact h_step_hyp_17222.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hsup : (1 : Polynomial B) ∈ P ⊔ Ideal.span {(Polynomial.X : Polynomial B)} := by
      by_contra h1
      have coeff_ne_zero_of_val_lem : P ⊔ Ideal.span {(Polynomial.X : Polynomial B)} ≠ ⊤ := by
        intro htop
        apply h1
        rw [htop]
        exact Submodule.mem_top
      have h2 := hP.eq_of_le coeff_ne_zero_of_val_lem le_sup_left
      apply hX
      rw [h2]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [Submodule.mem_sup] at hsup
    obtain ⟨a, ha, b, hb, hab⟩ := hsup
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [← h_zmod_eq_hyp_14] at ha
    have hc := Ideal.mem_map_C_iff.mp ha 0
    have h0 : a.coeff 0 = 1 := by
      have h2 : (a + Polynomial.X * c).coeff 0 = (1 : Polynomial B).coeff 0 := by rw [hab]
      simpa [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero] using h2
    rw [h0] at hc
    exact h_step_hyp_17222.ne_top ((Ideal.eq_top_iff_one _).mpr hc)
  have h_ideal_hyp_10 : (LTSeries.map q polyPrimePrimeDef schemes_curves_prop_lem_1072).last.asIdeal
      = Ideal.map (Polynomial.C : B →+* Polynomial B)
        (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) := by
    show Ideal.map (Polynomial.C : B →+* Polynomial B) q.last.asIdeal = _
    rw [norm_le_lem_540]
  have hlt : (LTSeries.map q polyPrimePrimeDef schemes_curves_prop_lem_1072).last
      < (⟨P, hP.isPrime⟩ : PrimeSpectrum (Polynomial B)) := by
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    rw [h_ideal_hyp_10]
    exact lt_of_le_of_ne hmaple h_ideal_hyp_30
  have hlen : (LTSeries.map q polyPrimePrimeDef schemes_curves_prop_lem_1072).length = N := polynomial_rings_eq_lem_774
  refine ⟨RelSeries.snoc (LTSeries.map q polyPrimePrimeDef schemes_curves_prop_lem_1072)
    ⟨P, hP.isPrime⟩ hlt, ?_, ?_⟩
  · rw [RelSeries.snoc_length, hlen]
  · rw [RelSeries.last_snoc]

private theorem mvpoly_poly_ideal_eq_lem_124 (K : Type u) [Field K] :
    ∀ (N : ℕ) (M : Ideal (MvPolynomial (Fin N) K)), M.IsMaximal →
      ∃ p : LTSeries (PrimeSpectrum (MvPolynomial (Fin N) K)), p.length = N ∧
        p.last.asIdeal = M := by
  intro N
  induction N with
  | zero =>
      intro M hM
      exact ⟨RelSeries.singleton _ ⟨M, hM.isPrime⟩, rfl, rfl⟩
  | succ N ih =>
      intro M hM
      have := hM
      have : IsJacobsonRing (MvPolynomial (Fin N) K) := MvPolynomial.isJacobsonRing
      have E : MvPolynomial (Fin (N + 1)) K ≃+* Polynomial (MvPolynomial (Fin N) K) :=
        (MvPolynomial.finSuccEquiv K N).toRingEquiv
      have hsurj : Function.Surjective
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K)) :=
        E.symm.surjective
      have h_step_hyp_2918 : (Ideal.comap
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K))
          M).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ hsurj
      obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := poly_ideal_prime_eq_lem N ih _ h_step_hyp_2918
      obtain ⟨pp, hp1, hp2⟩ := ideal_prime_eq_lem_34 E (N + 1) _ ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩
      refine ⟨pp, hp1, ?_⟩
      have hcomp :
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K).comp
            (E : MvPolynomial (Fin (N + 1)) K →+* Polynomial (MvPolynomial (Fin N) K)))
            = RingHom.id _ :=
        RingHom.ext fun x => by simp
      rw [hp2, Ideal.comap_comap, hcomp, Ideal.comap_id]

private theorem mvpoly_poly_ideal_eq_lem_76 (k : Type u) [Field k] (n : Type u) [Finite n]
    (m : Ideal (MvPolynomial n k)) (hm : m.IsMaximal) :
    ∃ p : LTSeries (PrimeSpectrum (MvPolynomial n k)), p.length = Nat.card n ∧
      p.last.asIdeal = m := by
  have := hm
  have E : MvPolynomial n k ≃+* MvPolynomial (Fin (Nat.card n)) k :=
    (MvPolynomial.renameEquiv k (Finite.equivFin n)).toRingEquiv
  have hsurj : Function.Surjective
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k)) :=
    E.symm.surjective
  have h_ideal_hyp_4 : (Ideal.comap
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k)) m).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hsurj
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := mvpoly_poly_ideal_eq_lem_124 k (Nat.card n) _ h_ideal_hyp_4
  obtain ⟨pp, hp1, hp2⟩ := ideal_prime_eq_lem_34 E (Nat.card n) _ ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩
  refine ⟨pp, hp1, ?_⟩
  have hcomp :
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k).comp
        (E : MvPolynomial n k →+* MvPolynomial (Fin (Nat.card n)) k)) = RingHom.id _ :=
    RingHom.ext fun x => by simp
  rw [hp2, Ideal.comap_comap, hcomp, Ideal.comap_id]

private theorem prime_le_of_ideal_lem_4 {A : Type*} [CommRing A] (m : Ideal A) [m.IsPrime] :
    ringKrullDim (Localization.AtPrime m) ≤ ringKrullDim A := by
  have hinj : Function.Injective
      (Ideal.comap (algebraMap A (Localization.AtPrime m))) := by
    intro I J h
    have hI : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) I) = I :=
      IsLocalization.map_under m.primeCompl (Localization.AtPrime m) I
    have matrix_eq_zero_lem_168 : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) J) = J :=
      IsLocalization.map_under m.primeCompl (Localization.AtPrime m) J
    have h2 : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) I)
        = Ideal.map (algebraMap A (Localization.AtPrime m))
          (Ideal.comap (algebraMap A (Localization.AtPrime m)) J) := by rw [h]
    rwa [hI, matrix_eq_zero_lem_168] at h2
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : StrictMono fun Q : PrimeSpectrum (Localization.AtPrime m) =>
      PrimeSpectrum.comap (algebraMap A (Localization.AtPrime m)) Q := by
    intro x y hxy
    have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    show Ideal.comap (algebraMap A (Localization.AtPrime m)) x.asIdeal
        < Ideal.comap (algebraMap A (Localization.AtPrime m)) y.asIdeal
    exact lt_of_le_of_ne (Ideal.comap_mono h1.le) fun h_zmod_eq_hyp_14 => h1.ne (hinj h_zmod_eq_hyp_14)
  exact Order.krullDim_le_of_strictMono _ polynomial_rings_eq_of_mvpoly_poly_lem_560

private theorem prime_le_of_ideal_lem_12 {A : Type*} [CommRing A] (m : Ideal A)
    [m.IsPrime] (p : LTSeries (PrimeSpectrum A)) (hlast : p.last.asIdeal = m) :
    (p.length : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime m) := by
  have hle : ∀ i : Fin (p.length + 1), (p.toFun i).asIdeal ≤ m := by
    intro i
    rw [← hlast]
    exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr (p.monotone (Fin.le_last i))
  have hdisj : ∀ i : Fin (p.length + 1),
      Disjoint (m.primeCompl : Set A) (((p.toFun i).asIdeal : Ideal A) : Set A) := by
    intro i
    rw [Set.disjoint_left]
    intro x hx hxI
    exact hx (hle i hxI)
  have hprime : ∀ i : Fin (p.length + 1),
      (Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i).asIdeal).IsPrime := by
    intro i
    exact IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
      (p.toFun i).asIdeal (p.toFun i).isPrime (hdisj i)
  have hcomap : ∀ i : Fin (p.length + 1),
      Ideal.comap (algebraMap A (Localization.AtPrime m))
        (Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i).asIdeal)
        = (p.toFun i).asIdeal := by
    intro i
    exact IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
      (p.toFun i).isPrime (hdisj i)
  let r : LTSeries (PrimeSpectrum (Localization.AtPrime m)) :=
    { length := p.length
      toFun := fun i =>
        ⟨Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i).asIdeal, hprime i⟩
      step := fun i => by
        refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
        have h1 : (p.toFun i.castSucc).asIdeal < (p.toFun i.succ).asIdeal :=
          (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr (p.step i)
        refine lt_of_le_of_ne (Ideal.map_mono h1.le) ?_
        intro h_zmod_eq_hyp_14
        have h_step_hyp_828 : Ideal.map (algebraMap A (Localization.AtPrime m))
            (p.toFun i.castSucc).asIdeal
            = Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i.succ).asIdeal := h_zmod_eq_hyp_14
        apply h1.ne
        rw [← hcomap i.castSucc, ← hcomap i.succ, h_step_hyp_828] }
  exact Order.LTSeries.length_le_krullDim r

theorem card_eq_of_mvpoly_poly_lem_6 (k : Type u) [Field k] (n : Type u) [Finite n]
    (m : Ideal (MvPolynomial n k)) (hm : m.IsMaximal) :
    m.height = (Nat.card n : ℕ∞) := by
  have := hm
  have := hm.isPrime
  have hdim : ringKrullDim (MvPolynomial n k) = (Nat.card n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add, ENat.card_eq_coe_natCard n]
    rfl
  obtain ⟨p, matrix_linear_eq_lem_8968, h_step_hyp_27730⟩ := mvpoly_poly_ideal_eq_lem_76 k n m hm
  have h1 : ((m.height : ℕ∞) : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime m) :=
    (IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)).symm
  have mvpoly_poly_ideal_exists_lem_42 : ringKrullDim (Localization.AtPrime m) ≤ ((Nat.card n : ℕ) : WithBot ℕ∞) := by
    rw [← hdim]
    exact prime_le_of_ideal_lem_4 m
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((Nat.card n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime m) := by
    have h2 := prime_le_of_ideal_lem_12 m p h_step_hyp_27730
    rwa [matrix_linear_eq_lem_8968] at h2
  have hfin : ((m.height : ℕ∞) : WithBot ℕ∞) = ((Nat.card n : ℕ) : WithBot ℕ∞) := by
    rw [h1]
    exact le_antisymm mvpoly_poly_ideal_exists_lem_42 polynomial_rings_le_of_mvpoly_poly_lem_152
  exact_mod_cast hfin

theorem mvpoly_poly_prime_eq_lem_10 (k : Type u) [Field k] (n : Type u)
    [Finite n] (m : Ideal (MvPolynomial n k)) (hm : m.IsPrime)
    (hmax : m.IsMaximal) :
    ringKrullDim (@Localization.AtPrime (MvPolynomial n k) _ m hm) = (Nat.card n : WithBot ℕ∞) := by
  have := hm
  have h : ringKrullDim (Localization.AtPrime m) = (m.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
  rw [card_eq_of_mvpoly_poly_lem_6 k n m hmax] at h
  exact_mod_cast h

private noncomputable def primeSchemeDef_2 {Y : Scheme.{u}} (R : CommRingCat.{u}) (e : Y ≅ Spec R) (y : Y) :
    PrimeSpectrum ↥R :=
  e.hom.base y

private theorem ideal_prime_eq_of_scheme_lem {X : Scheme.{u}} (R : CommRingCat.{u})
    (e : X ≅ Spec R) (x : X) :
    ringKrullDim (X.presheaf.stalk x) =
      ringKrullDim (Localization.AtPrime (primeSchemeDef_2 R e x).asIdeal) := by
  let y : PrimeSpectrum ↥R := primeSchemeDef_2 R e x
  have hp : y.asIdeal.IsPrime := y.isPrime
  have h2 : IsLocalization.AtPrime ((Spec.structureSheaf ↥R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ↥R y
  have e2 : Localization.AtPrime y.asIdeal ≃+* ((Spec.structureSheaf ↥R).presheaf.stalk y) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      ((Spec.structureSheaf ↥R).presheaf.stalk y)).toRingEquiv
  have h4 : IsIso (e.hom.stalkMap x) := inferInstance
  have matrix_linear_eq_lem_9940 : ((Spec.structureSheaf ↥R).presheaf.stalk y) ≃+* (X.presheaf.stalk x) :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  have a := ringKrullDim_eq_of_ringEquiv e2
  have b := ringKrullDim_eq_of_ringEquiv matrix_linear_eq_lem_9940
  exact (a.trans b).symm

theorem card_eq_of_closed_lem (k : Type u) [Field k] (n : Type u) [Finite n]
    (x : AffineSpace n (Spec (CommRingCat.of k)))
    (hx : IsClosed ({x} : Set (AffineSpace n (Spec (CommRingCat.of k))))) :
    ringKrullDim ((AffineSpace n (Spec (CommRingCat.of k))).presheaf.stalk x)
      = (Nat.card n : WithBot ℕ∞) := by
  let e := AffineSpace.SpecIso n (CommRingCat.of k)
  have hyc : IsClosed ({primeSchemeDef_2 (CommRingCat.of (MvPolynomial n k)) e x} :
      Set (PrimeSpectrum ↥(CommRingCat.of (MvPolynomial n k)))) := by
    have h := (Scheme.homeoOfIso e).isClosedMap {x} hx
    rw [Set.image_singleton] at h
    exact h
  have hmax : (primeSchemeDef_2 (CommRingCat.of (MvPolynomial n k)) e x).asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hyc
  rw [ideal_prime_eq_of_scheme_lem (CommRingCat.of (MvPolynomial n k)) e x]
  exact mvpoly_poly_prime_eq_lem_10 k n
    (primeSchemeDef_2 (CommRingCat.of (MvPolynomial n k)) e x).asIdeal
    (primeSchemeDef_2 (CommRingCat.of (MvPolynomial n k)) e x).isPrime hmax

theorem schemes_curves_eq_of_closed_lem_12 (k : Type u) [Field k] (m : ℕ)
    (x : schemeDef_144 k m)
    (hx : IsClosed ({x} : Set (schemeDef_144 k m))) :
    ringKrullDim ((schemeDef_144 k m).presheaf.stalk x) = (m : WithBot ℕ∞) := by
  have h := card_eq_of_closed_lem k (ULift.{u} (Fin m)) x hx
  have hc : Nat.card (ULift.{u} (Fin m)) = m := by simp [Nat.card_eq_fintype_card]
  rw [hc] at h
  exact h

private theorem schemes_curves_eq_of_irred_lem_4 {α : Type*} [TopologicalSpace α]
    {V : Set α} (hVopen : IsOpen V) (h_irred_hyp_8 : IsIrreducible V) {T : Set α}
    (hT : T ∈ irreducibleComponents α) {x : α} (hxV : x ∈ V) (h_step_hyp_16180 : x ∈ T) : T = closure V := by
  have hsub : T ⊆ closure V := by
    intro y hy
    rw [mem_closure_iff]
    intro o ho hyo
    obtain ⟨z, -, h_coeff_ne_hyp, hzV⟩ := hT.1.2 o V ho hVopen ⟨y, hy, hyo⟩ ⟨x, h_step_hyp_16180, hxV⟩
    exact ⟨z, h_coeff_ne_hyp, hzV⟩
  exact le_antisymm hsub (hT.2 h_irred_hyp_8.closure hsub)

private theorem irred_mem_lem_2 {α : Type*} [TopologicalSpace α]
    (hfin : (irreducibleComponents α).Finite) {T₀ : Set α} (hT₀ : IsIrreducible T₀) {z : α}
    (h_lt_hyp_1048 : z ∈ T₀) (huniq : ∀ T ∈ irreducibleComponents α, z ∈ T → T = T₀) :
    ∃ W : Set α, IsOpen W ∧ IsIrreducible W ∧ z ∈ W := by
  have h_finite_hyp_166 : Set.Finite {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T} :=
    Set.Finite.subset hfin (fun T hT => hT.1)
  have hScl : IsClosed (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T}) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion h_finite_hyp_166
      (fun T hT => isClosed_of_mem_irreducibleComponents _ hT.1)
  have h_le_hyp_14420 : z ∈ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ := by
    intro hcon
    obtain ⟨T, hTS, h_eq_hyp_6356⟩ := hcon
    exact hTS.2 h_eq_hyp_6356
  have h_norm_le_hyp_174 : (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ ⊆ T₀ := by
    intro y hy
    have hc : irreducibleComponent y ∈ irreducibleComponents α :=
      irreducibleComponent_mem_irreducibleComponents y
    have deriv_card_coeff_prop_lem : z ∈ irreducibleComponent y := by
      by_contra hcon
      exact hy ⟨irreducibleComponent y, ⟨hc, hcon⟩, mem_irreducibleComponent⟩
    rw [← huniq _ hc deriv_card_coeff_prop_lem]
    exact mem_irreducibleComponent
  refine ⟨_, hScl.isOpen_compl, ⟨⟨z, h_le_hyp_14420⟩, ?_⟩, h_le_hyp_14420⟩
  intro u v hu core_arithmetic_eq_lem_15176 hu' hv'
  obtain ⟨a, h_step_hyp_27878, hau⟩ := hu'
  obtain ⟨b, h_step_hyp_63144, hbv⟩ := hv'
  obtain ⟨c, -, ⟨hcu, h_step_hyp_42952⟩, h_exp_le_hyp_16, -⟩ :=
    hT₀.2 (u ∩ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ)
      (v ∩ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ)
      (hu.inter hScl.isOpen_compl) (core_arithmetic_eq_lem_15176.inter hScl.isOpen_compl)
      ⟨a, h_norm_le_hyp_174 h_step_hyp_27878, hau, h_step_hyp_27878⟩ ⟨b, h_norm_le_hyp_174 h_step_hyp_63144, hbv, h_step_hyp_63144⟩
  exact ⟨c, h_step_hyp_42952, hcu, h_exp_le_hyp_16⟩

private theorem prime_irred_mem_of_ideal_lem {A : Type u} [CommRing A]
    [IsNoetherianRing A] (P : PrimeSpectrum A) (K : Ideal A) (hK : K.IsPrime)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ q : Ideal A, q.IsPrime → q ≤ P.asIdeal → K ≤ q) :
    ∃ W : Set (PrimeSpectrum A), IsOpen W ∧ IsIrreducible W ∧ P ∈ W := by
  have h_irred_hyp_76 : IsIrreducible (PrimeSpectrum.zeroLocus (K : Set A)) := by
    rw [PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hK.radical]
    exact hK
  have h_prime_mem_hyp_2 : P ∈ PrimeSpectrum.zeroLocus (K : Set A) := by
    rw [PrimeSpectrum.mem_zeroLocus]
    exact fun a ha => artin_galois_exists_of_submodule_matrix_lem P.asIdeal P.isPrime le_rfl ha
  have hcomp : ∀ T ∈ irreducibleComponents (PrimeSpectrum A), P ∈ T →
      T = PrimeSpectrum.zeroLocus (K : Set A) := by
    intro T hT h_step_hyp_50318
    have h_closed_hyp_58 : IsClosed T := isClosed_of_mem_irreducibleComponents _ hT
    have hq : (PrimeSpectrum.vanishingIdeal T).IsPrime :=
      PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hT.1
    have h_step_hyp_61742 : PrimeSpectrum.zeroLocus ((PrimeSpectrum.vanishingIdeal T : Ideal A) : Set A)
        = T := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, h_closed_hyp_58.closure_eq]
    have h_ideal_hyp_104 : PrimeSpectrum.vanishingIdeal T ≤ P.asIdeal := fun a ha =>
      (PrimeSpectrum.mem_vanishingIdeal T a).mp ha P h_step_hyp_50318
    have h_ideal_prime_le_hyp_2 : K ≤ PrimeSpectrum.vanishingIdeal T := artin_galois_exists_of_submodule_matrix_lem _ hq h_ideal_hyp_104
    have h_ideal_mem_hyp_60 : T ⊆ PrimeSpectrum.zeroLocus (K : Set A) := by
      rw [← h_step_hyp_61742]
      exact PrimeSpectrum.zeroLocus_anti_mono (SetLike.coe_subset_coe.mpr h_ideal_prime_le_hyp_2)
    exact le_antisymm h_ideal_mem_hyp_60 (hT.2 h_irred_hyp_76 h_ideal_mem_hyp_60)
  have hfin : (irreducibleComponents (PrimeSpectrum A)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  exact irred_mem_lem_2 hfin h_irred_hyp_76 h_prime_mem_hyp_2 hcomp

private theorem SchemeSchemeStruct2 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (V : X.Opens)
    (hV : IsAffineOpen V) :
    RingHom.FiniteType (CommRingCat.Hom.hom
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
  have : IsAffine V.toScheme := hV
  have hfac : V.toScheme.isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))
        = V.ι ≫ p := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
    simp
  have h3 := congrArg
    (fun f : V.toScheme ⟶ Spec (CommRingCat.of k) => V.toScheme.isoSpec.inv ≫ f) hfac
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h3
  have h2 : AlgebraicGeometry.LocallyOfFiniteType
      (Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Scheme.Hom.appTop (V.ι ≫ p))) := by
    rw [h3]
    infer_instance
  exact AlgebraicGeometry.HasRingHomProperty.Spec_iff.mp h2

private theorem schemes_curves_prop_lem_690 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (V : X.Opens)
    (hV : IsAffineOpen V) : IsNoetherianRing ↥Γ(V.toScheme, ⊤) := by
  have hft := SchemeSchemeStruct2 p V hV
  let _ : Algebra ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤) :=
    (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Scheme.Hom.appTop (V.ι ≫ p))).toAlgebra
  have : Algebra.FiniteType ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤) := hft
  have : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  exact Algebra.FiniteType.isNoetherianRing ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤)

private theorem ideal_prime_prop_of_scheme_lem_2 {Y : Scheme.{u}} (R : CommRingCat.{u})
    (e : Y ≅ Spec R) (y : Y) (hdom : IsDomain ↥(Y.presheaf.stalk y)) :
    IsDomain (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal) := by
  have := hdom
  have hp : (primeSchemeDef_2 R e y).asIdeal.IsPrime := (primeSchemeDef_2 R e y).isPrime
  have h2 : IsLocalization.AtPrime
      ((Spec.structureSheaf ↥R).presheaf.stalk (primeSchemeDef_2 R e y))
      (primeSchemeDef_2 R e y).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ↥R (primeSchemeDef_2 R e y)
  have e2 : Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal ≃+*
      ((Spec.structureSheaf ↥R).presheaf.stalk (primeSchemeDef_2 R e y)) :=
    (IsLocalization.algEquiv (primeSchemeDef_2 R e y).asIdeal.primeCompl
      (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal)
      ((Spec.structureSheaf ↥R).presheaf.stalk (primeSchemeDef_2 R e y))).toRingEquiv
  have h4 : IsIso (e.hom.stalkMap y) := inferInstance
  have matrix_linear_eq_lem_9940 : ((Spec.structureSheaf ↥R).presheaf.stalk (primeSchemeDef_2 R e y)) ≃+*
      ↥(Y.presheaf.stalk y) :=
    (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  exact (e2.trans matrix_linear_eq_lem_9940).toMulEquiv.isDomain _

private theorem irred_mem_of_scheme_lem_4 {Y : Scheme.{u}} (R : CommRingCat.{u})
    [IsNoetherianRing ↥R] (e : Y ≅ Spec R) (y : Y)
    (hdom : IsDomain ↥(Y.presheaf.stalk y)) :
    ∃ V : Set Y, IsOpen V ∧ IsIrreducible V ∧ y ∈ V := by
  have hPp : (primeSchemeDef_2 R e y).asIdeal.IsPrime := (primeSchemeDef_2 R e y).isPrime
  have h_step_hyp_22552 : IsDomain (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal) :=
    ideal_prime_prop_of_scheme_lem_2 R e y hdom
  have hbot : (⊥ : Ideal (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal)).IsPrime :=
    Ideal.isPrime_bot
  have h_eq_hyp_3408 : (Ideal.comap
      (algebraMap ↥R (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal))
      (⊥ : Ideal (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal))).IsPrime :=
    Ideal.comap_isPrime _ _
  have artin_galois_exists_of_submodule_matrix_lem : ∀ q : Ideal ↥R, q.IsPrime → q ≤ (primeSchemeDef_2 R e y).asIdeal →
      Ideal.comap (algebraMap ↥R (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal))
        (⊥ : Ideal (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal)) ≤ q := by
    intro q hq h_ideal_hyp_104 a ha
    have h0 : algebraMap ↥R (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal) a = 0 := by
      simpa [Ideal.mem_comap, Submodule.mem_bot] using ha
    have h1 : algebraMap ↥R (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal) a
        = algebraMap ↥R (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal) 0 := by
      rw [h0, map_zero]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
      (primeSchemeDef_2 R e y).asIdeal.primeCompl
      (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal)).mp h1
    rw [mul_zero] at hc
    have hmem : (c : ↥R) * a ∈ q := by
      rw [hc]
      exact q.zero_mem
    rcases hq.mem_or_mem hmem with h | h
    · exact absurd (h_ideal_hyp_104 h) c.2
    · exact h
  obtain ⟨W, h_step_hyp_44176, h_irred_hyp_48, h_step_hyp_48220⟩ :=
    prime_irred_mem_of_ideal_lem (primeSchemeDef_2 R e y)
      (Ideal.comap (algebraMap ↥R (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal))
        (⊥ : Ideal (Localization.AtPrime (primeSchemeDef_2 R e y).asIdeal))) h_eq_hyp_3408 artin_galois_exists_of_submodule_matrix_lem
  refine ⟨(Scheme.homeoOfIso e).symm '' W,
    (Scheme.homeoOfIso e).symm.isOpenMap W h_step_hyp_44176,
    h_irred_hyp_48.image _ (Scheme.homeoOfIso e).symm.continuous.continuousOn,
    ⟨primeSchemeDef_2 R e y, h_step_hyp_48220, (Scheme.homeoOfIso e).symm_apply_apply y⟩⟩

private theorem irred_mem_of_scheme_lem_6 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
  obtain ⟨U, hxU, hU'⟩ := Scheme.schemes_curves_mem_of_scheme_lem_38 x
  have : IsAffine U.toScheme := hU'
  have h_step_hyp_18930 : IsNoetherianRing ↥Γ(U.toScheme, ⊤) := schemes_curves_prop_lem_690 p U hU'
  have h_step_hyp_5744 : IsDomain ↥(X.presheaf.stalk x) := schemes_curves_prop_of_scheme_lem_120 p x
  have h_step_hyp_15932 : IsDomain ↥(U.toScheme.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    (U.stalkIso (⟨x, hxU⟩ : U)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  obtain ⟨V, hVopen, h_irred_hyp_8, hyV⟩ :=
    irred_mem_of_scheme_lem_4 Γ(U.toScheme, ⊤) U.toScheme.isoSpec
      (⟨x, hxU⟩ : U) h_step_hyp_15932
  have h_step_hyp_26980 := U.ι.isOpenEmbedding
  exact ⟨U.ι.base '' V, h_step_hyp_26980.isOpenMap V hVopen,
    h_irred_hyp_8.image _ h_step_hyp_26980.continuous.continuousOn, ⟨(⟨x, hxU⟩ : U), hyV, rfl⟩⟩

theorem schemes_curves_eq_of_scheme_lem_174 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T T' : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) (hT' : T' ∈ irreducibleComponents ↥X)
    {x : ↥X} (hx : x ∈ T) (hx' : x ∈ T') : T = T' := by
  have := hp
  obtain ⟨V, hVopen, h_irred_hyp_8, hxV⟩ := irred_mem_of_scheme_lem_6 p x
  rw [schemes_curves_eq_of_irred_lem_4 hVopen h_irred_hyp_8 hT hxV hx,
    schemes_curves_eq_of_irred_lem_4 hVopen h_irred_hyp_8 hT' hxV hx']

theorem schemes_curves_prop_of_scheme_lem_170 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsClopen T := by
  have := hp
  have hclosed : IsClosed T := isClosed_of_mem_irreducibleComponents _ hT
  have hopen : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]
    intro z h_eq_hyp_6356
    obtain ⟨W, h_step_hyp_44176, h_irred_hyp_48, h_le_hyp_14420⟩ := irred_mem_of_scheme_lem_6 p z
    refine ⟨W, ?_, h_step_hyp_44176, h_le_hyp_14420⟩
    rw [schemes_curves_eq_of_irred_lem_4 h_step_hyp_44176 h_irred_hyp_48 hT h_le_hyp_14420 h_eq_hyp_6356]
    exact subset_closure
  exact ⟨hclosed, hopen⟩

theorem closed_prop_of_scheme_lem_18 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsClosed T :=
  (schemes_curves_prop_of_scheme_lem_170 p hp hT).isClosed

theorem schemes_curves_prop_of_scheme_lem_552 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsOpen T :=
  (schemes_curves_prop_of_scheme_lem_170 p hp hT).isOpen

end SchemesCurvesNs936
