import Mathlib
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeISupMem
import Reductions.Submodule.FinrankSubmoduleLinIndepLe

universe u v

open CategoryTheory AlgebraicGeometry

namespace AuxNs6572

private theorem ideal_le_lem_18 (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    (hle : p ≤ Ideal.under R Q) :
    ∃ P : Ideal S, P ≤ Q ∧ P.IsPrime ∧ Ideal.under R P = p := by
  rcases eq_or_lt_of_le hle with h | h
  · exact ⟨Q, le_rfl, ‹Q.IsPrime›, h.symm⟩
  · obtain ⟨P, hPQ, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt (R := R) Q h
    exact ⟨P, hPQ, hP, hlo.over.symm⟩

private theorem ideal_le_lem_33 (R S : Type*) [CommRing R] [CommRing S]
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
      obtain ⟨P, hPQ, hP, h_step_31812⟩ := ideal_le_lem_18 R S p.last.asIdeal Q hle
      exact ⟨RelSeries.singleton _ ⟨P, hP⟩, rfl, hPQ, h_step_31812⟩
  | succ n ih =>
      intro p hp Q hQ hle
      have := hQ
      have : p.last.asIdeal.IsPrime := p.last.isPrime
      obtain ⟨P, hPQ, hP, h_step_31812⟩ := ideal_le_lem_18 R S p.last.asIdeal Q hle
      have hlen : p.length ≠ 0 := by omega
      have hlt : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hlen
      have h_step_40309 : p.eraseLast.last.asIdeal < p.last.asIdeal :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hlt
      have hlen' : p.eraseLast.length = n := by
        have := RelSeries.eraseLast_length p
        omega
      have hle' : p.eraseLast.last.asIdeal ≤ Ideal.under R P := by
        rw [h_step_31812]
        exact le_of_lt h_step_40309
      obtain ⟨q, aux_sym_1386, aux_sym_5010, hq3⟩ := ih p.eraseLast hlen' P hP hle'
      have aux_sym_8036 : q.last.asIdeal ≠ P := by
        intro h
        rw [h, h_step_31812] at hq3
        exact (ne_of_lt h_step_40309) hq3.symm
      have hrel : q.last < (⟨P, hP⟩ : PrimeSpectrum S) :=
        (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne aux_sym_5010 aux_sym_8036)
      refine ⟨q.snoc ⟨P, hP⟩ hrel, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, aux_sym_1386]
      · rw [RelSeries.last_snoc]; exact hPQ
      · rw [RelSeries.last_snoc]; exact h_step_31812

private theorem le_of_local_ring_alg_hom_lem (R S : Type*) [CommRing R] [CommRing S]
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
    obtain ⟨q, aux_sym_1386, -, -⟩ :=
      ideal_le_lem_33 R S p.length p rfl (IsLocalRing.maximalIdeal S)
        inferInstance hp
    calc (p.length : WithBot ℕ∞) = (q.length : WithBot ℕ∞) := by rw [aux_sym_1386]
      _ ≤ ringKrullDim S := Order.LTSeries.length_le_krullDim q
  exact iSup_le key

private theorem ideal_alg_hom_le_lem (R S : Type*) [CommRing R] [CommRing S] [IsNoetherianRing R]
    [Algebra R S] (I : Ideal R) :
    (Ideal.map (algebraMap R S) I).spanFinrank ≤ I.spanFinrank := by
  obtain ⟨s, hcard, h_step_26873⟩ := Submodule.exists_span_set_card_eq_spanRank I
  have h_step_33453 : Submodule.FG (I : Submodule R R) := IsNoetherian.noetherian I
  have hrank : I.spanRank = (I.spanFinrank : Cardinal) :=
    Submodule.FG.spanRank_eq_spanFinrank h_step_33453
  have hslt : Cardinal.mk s < Cardinal.aleph0 := by
    rw [hcard, hrank]
    exact Cardinal.natCast_lt_aleph0
  have h_step_27437 : Ideal.span s = I := h_step_26873
  have h_step_48530 : Ideal.map (algebraMap R S) I = Ideal.span ((algebraMap R S) '' s) := by
    rw [← h_step_27437, Ideal.map_span]
  have h1 : (Ideal.map (algebraMap R S) I).spanRank ≤ Cardinal.mk ((algebraMap R S) '' s) := by
    rw [h_step_48530]
    exact Submodule.spanRank_span_le_card _
  have h2 := Cardinal.mk_image_le_lift (f := (algebraMap R S : R → S)) (s := s)
  have h_step_12101 : Cardinal.lift.{_, _} (Cardinal.mk s) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mpr hslt
  have h4 : Cardinal.mk ((algebraMap R S) '' s) < Cardinal.aleph0 :=
    Cardinal.lift_lt_aleph0.mp (lt_of_le_of_lt h2 h_step_12101)
  have h3 : Cardinal.toNat (Cardinal.mk ((algebraMap R S) '' s)) ≤
      Cardinal.toNat (Cardinal.mk s) := by
    have := Cardinal.toNat_le_toNat h2 h_step_12101
    rwa [Cardinal.toNat_lift, Cardinal.toNat_lift] at this
  calc (Ideal.map (algebraMap R S) I).spanFinrank
      = Cardinal.toNat (Ideal.map (algebraMap R S) I).spanRank :=
        Submodule.spanFinrank.eq_def _
    _ ≤ Cardinal.toNat (Cardinal.mk ((algebraMap R S) '' s)) := Cardinal.toNat_le_toNat h1 h4
    _ ≤ Cardinal.toNat (Cardinal.mk s) := h3
    _ = I.spanFinrank := by rw [hcard, ← Submodule.spanFinrank.eq_def]

private theorem le_of_local_ring_alg_hom_lem_4 (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    (hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S)) :
    ringKrullDim S ≤ ringKrullDim R := by
  have : IsNoetherianRing R := inferInstance
  have aux_sym_8036 : IsLocalRing.maximalIdeal S ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have hh : (IsLocalRing.maximalIdeal S).height ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ aux_sym_8036
  have hfr : (IsLocalRing.maximalIdeal S).spanFinrank ≤
      (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact ideal_alg_hom_le_lem R S _
  have hR := (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R))
  rw [← hR, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
  have h : (IsLocalRing.maximalIdeal S).height ≤ ((IsLocalRing.maximalIdeal R).spanFinrank : ℕ∞) :=
    le_trans hh (Nat.cast_le.mpr hfr)
  exact_mod_cast h

theorem eq_of_local_ring_alg_hom_lem (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    ringKrullDim S = ringKrullDim R := by
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have : Algebra.HasGoingDown R S := inferInstance
  have h1 : ringKrullDim R ≤ ringKrullDim S := le_of_local_ring_alg_hom_lem R S
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  exact le_antisymm (le_of_local_ring_alg_hom_lem_4 R S hmax) h1

theorem of_local_ring_alg_hom_lem (R S : Type*) [CommRing R] [CommRing S]
    [IsLocalRing S] [IsNoetherianRing S] [_root_.IsRegularLocalRing R] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    [Module.Flat R S] :
    _root_.IsRegularLocalRing S := by
  have : IsLocalRing R := inferInstance
  have : IsNoetherianRing R := inferInstance
  have hdim : ringKrullDim S = ringKrullDim R := eq_of_local_ring_alg_hom_lem R S
  have hR : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    (isRegularLocalRing_iff R).mp inferInstance
  have hmax : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)).symm
  have h4 : (IsLocalRing.maximalIdeal S).spanFinrank
      ≤ (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [hmax]
    exact ideal_alg_hom_le_lem R S _
  have hh : (IsLocalRing.maximalIdeal S).height
      ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : ℕ∞) :=
    Ideal.height_le_spanFinrank _ (IsLocalRing.maximalIdeal.isMaximal S).ne_top
  have h_step_22516 : ringKrullDim S ≤ ((IsLocalRing.maximalIdeal S).spanFinrank : WithBot ℕ∞) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := S)]
    exact_mod_cast hh
  refine (isRegularLocalRing_iff S).mpr (le_antisymm ?_ h_step_22516)
  rw [hdim, ← hR]
  exact_mod_cast h4

private theorem of_scheme_ideal_lem_4 {X : Scheme.{u}} (R : Type u) [CommRing R]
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
  have aux_sym_7858 : ((Spec.structureSheaf R).presheaf.stalk y) ≃+* (X.presheaf.stalk x) :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  exact IsRegularLocalRing.of_ringEquiv aux_sym_7858

theorem scheme_lem_42 (k : Type u) [Field k] (n : Type u) [Finite n]
    (x : AffineSpace n (Spec (CommRingCat.of k))) :
    _root_.IsRegularLocalRing ((AffineSpace n (Spec (CommRingCat.of k))).presheaf.stalk x) :=
  of_scheme_ideal_lem_4 (MvPolynomial n k)
    (fun p hp => by have := hp; infer_instance)
    (AffineSpace.SpecIso n (CommRingCat.of k)) x

private theorem of_scheme_lem_361 {Y Z : Scheme.{u}} (f : Y ⟶ Z) (y : Y)
    (aux_sym_5944 : _root_.IsRegularLocalRing (Z.presheaf.stalk (f.base y)))
    (aux_sym_10493 : (f.stalkMap y).hom.Flat)
    (h_step_41369 : (f.stalkMap y).hom.EssFiniteType)
    (hfu : (f.stalkMap y).hom.FormallyUnramified) :
    _root_.IsRegularLocalRing (Y.presheaf.stalk y) := by
  have := aux_sym_5944
  let _ : Algebra (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) :=
    (f.stalkMap y).hom.toAlgebra
  have : IsLocalHom (algebraMap (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap y).hom)
  have : Module.Flat (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := aux_sym_10493
  have : Algebra.EssFiniteType (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := h_step_41369
  have : Algebra.FormallyUnramified (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y) := hfu
  have : IsNoetherianRing (Y.presheaf.stalk y) :=
    Algebra.EssFiniteType.isNoetherianRing
      (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)
  exact of_local_ring_alg_hom_lem
    (Z.presheaf.stalk (f.base y)) (Y.presheaf.stalk y)

private theorem of_scheme_lem_239 {X : Scheme.{u}} (U : X.Opens) (y : U)
    (h : _root_.IsRegularLocalRing (U.toScheme.presheaf.stalk y)) :
    _root_.IsRegularLocalRing (X.presheaf.stalk y.1) := by
  have := h
  exact IsRegularLocalRing.of_ringEquiv (U.stalkIso y).commRingCatIsoToRingEquiv

theorem of_scheme_lem_216 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨U, m, hxU, -, ⟨c⟩⟩ := aux_lem_10964 p x
  have := c.fld_2378
  have hreg : _root_.IsRegularLocalRing
      ((schemeDef_157 k m).presheaf.stalk (c.map.base (⟨x, hxU⟩ : U))) :=
    scheme_lem_42 k (ULift.{u} (Fin m)) _
  have h2 : _root_.IsRegularLocalRing (U.toScheme.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    of_scheme_lem_361 c.map (⟨x, hxU⟩ : U) hreg
      (AlgebraicGeometry.Flat.stalkMap c.map (⟨x, hxU⟩ : U))
      (AlgebraicGeometry.LocallyOfFiniteType.stalkMap c.map (⟨x, hxU⟩ : U))
      (AlgebraicGeometry.FormallyUnramified.stalkMap c.map (⟨x, hxU⟩ : U))
  exact of_scheme_lem_239 U (⟨x, hxU⟩ : U) h2

theorem of_scheme_lem_67 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  have : _root_.IsRegularLocalRing (X.presheaf.stalk x) :=
    of_scheme_lem_216 p x
  exact IsRegularLocalRing.aux_lem_594 _

theorem of_scheme_lem_10 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    _root_.IsRegularLocalRing (X.presheaf.stalk x) := by
  have := hp
  exact of_scheme_lem_216 p x

theorem of_scheme_lem_366 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    IsDomain (X.presheaf.stalk x) := by
  have := hp
  exact of_scheme_lem_67 p x

theorem of_scheme_lem_123 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] :
    IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := by
    intro x
    have := of_scheme_lem_67 p x
    infer_instance
  exact AlgebraicGeometry.isReduced_of_isReduced_stalk X

theorem of_scheme_lem_304 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) :
    IsReduced X := by
  have := hp
  exact of_scheme_lem_123 p

theorem of_scheme_lem_344 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p) (x : X) :
    _root_.IsReduced (X.presheaf.stalk x) := by
  have := of_scheme_lem_366 p hp x
  infer_instance

theorem scheme_sheaf_eq_lem_25 {k : Type u} [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (Z : P.IdealSheafData)
    (aux_sym_5944 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) :
    Scheme.IdealSheafData.vanishingIdeal Z.support = Z := by
  have := aux_sym_5944
  have : AlgebraicGeometry.IsReduced Z.subscheme := of_scheme_lem_123 (Z.subschemeι ≫ p)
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
    have h_step_3470 : (Z.ideal U).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).mpr hq
    exact le_antisymm h_step_3470 Ideal.le_radical
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  ext U x
  rw [Scheme.IdealSheafData.radical_ideal, key U]

private theorem ideal_ring_hom_eq_lem_5 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (N : ℕ) (M : Ideal S)
    (h : ∃ p : LTSeries (PrimeSpectrum S), p.length = N ∧ p.last.asIdeal = M) :
    ∃ p : LTSeries (PrimeSpectrum R), p.length = N ∧
      p.last.asIdeal = Ideal.comap (e : R →+* S) M := by
  obtain ⟨p, hl, hlast⟩ := h
  have hinj : Function.Injective (Ideal.comap (e : R →+* S)) :=
    Ideal.comap_injective_of_surjective _ e.surjective
  have aux_sym_4595 : StrictMono fun Q : PrimeSpectrum S => PrimeSpectrum.comap (e : R →+* S) Q := by
    intro x y hxy
    have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    show Ideal.comap (e : R →+* S) x.asIdeal < Ideal.comap (e : R →+* S) y.asIdeal
    exact lt_of_le_of_ne (Ideal.comap_mono h1.le) fun h_step_12015 => h1.ne (hinj h_step_12015)
  refine ⟨LTSeries.map p _ aux_sym_4595, hl, ?_⟩
  show Ideal.comap (e : R →+* S) p.last.asIdeal = Ideal.comap (e : R →+* S) M
  rw [hlast]

private theorem eq_of_poly_ideal_lem_2 {B : Type*} [CommRing B] {I J : Ideal B}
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

private noncomputable def polyIdealRingHomDef_2 {B : Type*} [CommRing B] (x : PrimeSpectrum B) :
    PrimeSpectrum (Polynomial B) :=
  ⟨Ideal.map (Polynomial.C : B →+* Polynomial B) x.asIdeal, by
    have := x.isPrime
    exact Ideal.isPrime_map_C_of_isPrime⟩

private theorem aux_lem_21949 {B : Type*} [CommRing B] :
    StrictMono (polyIdealRingHomDef_2 (B := B)) := by
  intro x y hxy
  have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
  refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
  show Ideal.map (Polynomial.C : B →+* Polynomial B) x.asIdeal
      < Ideal.map (Polynomial.C : B →+* Polynomial B) y.asIdeal
  exact lt_of_le_of_ne (Ideal.map_mono h1.le) fun h_step_12015 => h1.ne (eq_of_poly_ideal_lem_2 h_step_12015)

private theorem poly_eq_of_ideal_lem_3 {B : Type*} [CommRing B] [IsJacobsonRing B] (N : ℕ)
    (hB : ∀ p : Ideal B, p.IsMaximal →
      ∃ q : LTSeries (PrimeSpectrum B), q.length = N ∧ q.last.asIdeal = p)
    (P : Ideal (Polynomial B)) (hP : P.IsMaximal) :
    ∃ q : LTSeries (PrimeSpectrum (Polynomial B)), q.length = N + 1 ∧ q.last.asIdeal = P := by
  have := hP
  have h_step_15199 : (Ideal.comap (Polynomial.C : B →+* Polynomial B) P).IsMaximal :=
    Polynomial.isMaximal_comap_C_of_isJacobsonRing P
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := hB _ h_step_15199
  have hmaple : Ideal.map (Polynomial.C : B →+* Polynomial B)
      (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) ≤ P :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  have h_step_9552 : Ideal.map (Polynomial.C : B →+* Polynomial B)
      (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) ≠ P := by
    intro h_step_12015
    have hX : (Polynomial.X : Polynomial B) ∉ P := by
      rw [← h_step_12015]
      intro h_step_4508
      have h1 := Ideal.mem_map_C_iff.mp h_step_4508 1
      rw [Polynomial.coeff_X_one] at h1
      exact h_step_15199.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hsup : (1 : Polynomial B) ∈ P ⊔ Ideal.span {(Polynomial.X : Polynomial B)} := by
      by_contra h1
      have aux_sym_8036 : P ⊔ Ideal.span {(Polynomial.X : Polynomial B)} ≠ ⊤ := by
        intro htop
        apply h1
        rw [htop]
        exact Submodule.mem_top
      have h2 := hP.eq_of_le aux_sym_8036 le_sup_left
      apply hX
      rw [h2]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
    rw [Submodule.mem_sup] at hsup
    obtain ⟨a, ha, b, hb, hab⟩ := hsup
    rw [Ideal.mem_span_singleton] at hb
    obtain ⟨c, rfl⟩ := hb
    rw [← h_step_12015] at ha
    have hc := Ideal.mem_map_C_iff.mp ha 0
    have h0 : a.coeff 0 = 1 := by
      have h2 : (a + Polynomial.X * c).coeff 0 = (1 : Polynomial B).coeff 0 := by rw [hab]
      simpa [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero] using h2
    rw [h0] at hc
    exact h_step_15199.ne_top ((Ideal.eq_top_iff_one _).mpr hc)
  have h_step_3964 : (LTSeries.map q polyIdealRingHomDef_2 aux_lem_21949).last.asIdeal
      = Ideal.map (Polynomial.C : B →+* Polynomial B)
        (Ideal.comap (Polynomial.C : B →+* Polynomial B) P) := by
    show Ideal.map (Polynomial.C : B →+* Polynomial B) q.last.asIdeal = _
    rw [aux_sym_5010]
  have hlt : (LTSeries.map q polyIdealRingHomDef_2 aux_lem_21949).last
      < (⟨P, hP.isPrime⟩ : PrimeSpectrum (Polynomial B)) := by
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    rw [h_step_3964]
    exact lt_of_le_of_ne hmaple h_step_9552
  have hlen : (LTSeries.map q polyIdealRingHomDef_2 aux_lem_21949).length = N := aux_sym_1386
  refine ⟨RelSeries.snoc (LTSeries.map q polyIdealRingHomDef_2 aux_lem_21949)
    ⟨P, hP.isPrime⟩ hlt, ?_, ?_⟩
  · rw [RelSeries.snoc_length, hlen]
  · rw [RelSeries.last_snoc]

private theorem mvpoly_ideal_eq_lem_14 (K : Type u) [Field K] :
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
      have h_step_2512 : (Ideal.comap
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K))
          M).IsMaximal :=
        Ideal.comap_isMaximal_of_surjective _ hsurj
      obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := poly_eq_of_ideal_lem_3 N ih _ h_step_2512
      obtain ⟨pp, hp1, hp2⟩ := ideal_ring_hom_eq_lem_5 E (N + 1) _ ⟨q, aux_sym_1386, aux_sym_5010⟩
      refine ⟨pp, hp1, ?_⟩
      have hcomp :
          ((E.symm : Polynomial (MvPolynomial (Fin N) K) →+* MvPolynomial (Fin (N + 1)) K).comp
            (E : MvPolynomial (Fin (N + 1)) K →+* Polynomial (MvPolynomial (Fin N) K)))
            = RingHom.id _ :=
        RingHom.ext fun x => by simp
      rw [hp2, Ideal.comap_comap, hcomp, Ideal.comap_id]

private theorem mvpoly_card_eq_of_ideal_lem (k : Type u) [Field k] (n : Type u) [Finite n]
    (m : Ideal (MvPolynomial n k)) (hm : m.IsMaximal) :
    ∃ p : LTSeries (PrimeSpectrum (MvPolynomial n k)), p.length = Nat.card n ∧
      p.last.asIdeal = m := by
  have := hm
  have E : MvPolynomial n k ≃+* MvPolynomial (Fin (Nat.card n)) k :=
    (MvPolynomial.renameEquiv k (Finite.equivFin n)).toRingEquiv
  have hsurj : Function.Surjective
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k)) :=
    E.symm.surjective
  have h_step_3182 : (Ideal.comap
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k)) m).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ hsurj
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := mvpoly_ideal_eq_lem_14 k (Nat.card n) _ h_step_3182
  obtain ⟨pp, hp1, hp2⟩ := ideal_ring_hom_eq_lem_5 E (Nat.card n) _ ⟨q, aux_sym_1386, aux_sym_5010⟩
  refine ⟨pp, hp1, ?_⟩
  have hcomp :
      ((E.symm : MvPolynomial (Fin (Nat.card n)) k →+* MvPolynomial n k).comp
        (E : MvPolynomial n k →+* MvPolynomial (Fin (Nat.card n)) k)) = RingHom.id _ :=
    RingHom.ext fun x => by simp
  rw [hp2, Ideal.comap_comap, hcomp, Ideal.comap_id]

private theorem localization_le_of_ideal_lem {A : Type*} [CommRing A] (m : Ideal A) [m.IsPrime] :
    ringKrullDim (Localization.AtPrime m) ≤ ringKrullDim A := by
  have hinj : Function.Injective
      (Ideal.comap (algebraMap A (Localization.AtPrime m))) := by
    intro I J h
    have hI : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) I) = I :=
      IsLocalization.map_under m.primeCompl (Localization.AtPrime m) I
    have aux_sym_5952 : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) J) = J :=
      IsLocalization.map_under m.primeCompl (Localization.AtPrime m) J
    have h2 : Ideal.map (algebraMap A (Localization.AtPrime m))
        (Ideal.comap (algebraMap A (Localization.AtPrime m)) I)
        = Ideal.map (algebraMap A (Localization.AtPrime m))
          (Ideal.comap (algebraMap A (Localization.AtPrime m)) J) := by rw [h]
    rwa [hI, aux_sym_5952] at h2
  have aux_sym_4595 : StrictMono fun Q : PrimeSpectrum (Localization.AtPrime m) =>
      PrimeSpectrum.comap (algebraMap A (Localization.AtPrime m)) Q := by
    intro x y hxy
    have h1 : x.asIdeal < y.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hxy
    refine (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp ?_
    show Ideal.comap (algebraMap A (Localization.AtPrime m)) x.asIdeal
        < Ideal.comap (algebraMap A (Localization.AtPrime m)) y.asIdeal
    exact lt_of_le_of_ne (Ideal.comap_mono h1.le) fun h_step_12015 => h1.ne (hinj h_step_12015)
  exact Order.krullDim_le_of_strictMono _ aux_sym_4595

private theorem localization_le_of_ideal_lem_2 {A : Type*} [CommRing A] (m : Ideal A)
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
        intro h_step_12015
        have h_step_682 : Ideal.map (algebraMap A (Localization.AtPrime m))
            (p.toFun i.castSucc).asIdeal
            = Ideal.map (algebraMap A (Localization.AtPrime m)) (p.toFun i.succ).asIdeal := h_step_12015
        apply h1.ne
        rw [← hcomap i.castSucc, ← hcomap i.succ, h_step_682] }
  exact Order.LTSeries.length_le_krullDim r

theorem card_eq_of_mvpoly_ideal_lem_3 (k : Type u) [Field k] (n : Type u) [Finite n]
    (m : Ideal (MvPolynomial n k)) (hm : m.IsMaximal) :
    m.height = (Nat.card n : ℕ∞) := by
  have := hm
  have := hm.isPrime
  have hdim : ringKrullDim (MvPolynomial n k) = (Nat.card n : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add, ENat.card_eq_coe_natCard n]
    rfl
  obtain ⟨p, aux_sym_7039, h_step_24513⟩ := mvpoly_card_eq_of_ideal_lem k n m hm
  have h1 : ((m.height : ℕ∞) : WithBot ℕ∞) = ringKrullDim (Localization.AtPrime m) :=
    (IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)).symm
  have aux_sym_10764 : ringKrullDim (Localization.AtPrime m) ≤ ((Nat.card n : ℕ) : WithBot ℕ∞) := by
    rw [← hdim]
    exact localization_le_of_ideal_lem m
  have aux_sym_8976 : ((Nat.card n : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime m) := by
    have h2 := localization_le_of_ideal_lem_2 m p h_step_24513
    rwa [aux_sym_7039] at h2
  have hfin : ((m.height : ℕ∞) : WithBot ℕ∞) = ((Nat.card n : ℕ) : WithBot ℕ∞) := by
    rw [h1]
    exact le_antisymm aux_sym_10764 aux_sym_8976
  exact_mod_cast hfin

theorem mvpoly_localization_eq_of_ideal_lem (k : Type u) [Field k] (n : Type u)
    [Finite n] (m : Ideal (MvPolynomial n k)) (hm : m.IsPrime)
    (hmax : m.IsMaximal) :
    ringKrullDim (@Localization.AtPrime (MvPolynomial n k) _ m hm) = (Nat.card n : WithBot ℕ∞) := by
  have := hm
  have h : ringKrullDim (Localization.AtPrime m) = (m.height : WithBot ℕ∞) :=
    IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)
  rw [card_eq_of_mvpoly_ideal_lem_3 k n m hmax] at h
  exact_mod_cast h

private noncomputable def schemeDef_165 {Y : Scheme.{u}} (R : CommRingCat.{u}) (e : Y ≅ Spec R) (y : Y) :
    PrimeSpectrum ↥R :=
  e.hom.base y

private theorem localization_of_scheme_lem {X : Scheme.{u}} (R : CommRingCat.{u})
    (e : X ≅ Spec R) (x : X) :
    ringKrullDim (X.presheaf.stalk x) =
      ringKrullDim (Localization.AtPrime (schemeDef_165 R e x).asIdeal) := by
  let y : PrimeSpectrum ↥R := schemeDef_165 R e x
  have hp : y.asIdeal.IsPrime := y.isPrime
  have h2 : IsLocalization.AtPrime ((Spec.structureSheaf ↥R).presheaf.stalk y) y.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ↥R y
  have e2 : Localization.AtPrime y.asIdeal ≃+* ((Spec.structureSheaf ↥R).presheaf.stalk y) :=
    (IsLocalization.algEquiv y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
      ((Spec.structureSheaf ↥R).presheaf.stalk y)).toRingEquiv
  have h4 : IsIso (e.hom.stalkMap x) := inferInstance
  have aux_sym_7858 : ((Spec.structureSheaf ↥R).presheaf.stalk y) ≃+* (X.presheaf.stalk x) :=
    (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv
  have a := ringKrullDim_eq_of_ringEquiv e2
  have b := ringKrullDim_eq_of_ringEquiv aux_sym_7858
  exact (a.trans b).symm

theorem scheme_card_eq_lem (k : Type u) [Field k] (n : Type u) [Finite n]
    (x : AffineSpace n (Spec (CommRingCat.of k)))
    (hx : IsClosed ({x} : Set (AffineSpace n (Spec (CommRingCat.of k))))) :
    ringKrullDim ((AffineSpace n (Spec (CommRingCat.of k))).presheaf.stalk x)
      = (Nat.card n : WithBot ℕ∞) := by
  let e := AffineSpace.SpecIso n (CommRingCat.of k)
  have hyc : IsClosed ({schemeDef_165 (CommRingCat.of (MvPolynomial n k)) e x} :
      Set (PrimeSpectrum ↥(CommRingCat.of (MvPolynomial n k)))) := by
    have h := (Scheme.homeoOfIso e).isClosedMap {x} hx
    rw [Set.image_singleton] at h
    exact h
  have hmax : (schemeDef_165 (CommRingCat.of (MvPolynomial n k)) e x).asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hyc
  rw [localization_of_scheme_lem (CommRingCat.of (MvPolynomial n k)) e x]
  exact mvpoly_localization_eq_of_ideal_lem k n
    (schemeDef_165 (CommRingCat.of (MvPolynomial n k)) e x).asIdeal
    (schemeDef_165 (CommRingCat.of (MvPolynomial n k)) e x).isPrime hmax

theorem aux_eq_lem_15787 (k : Type u) [Field k] (m : ℕ)
    (x : schemeDef_157 k m)
    (hx : IsClosed ({x} : Set (schemeDef_157 k m))) :
    ringKrullDim ((schemeDef_157 k m).presheaf.stalk x) = (m : WithBot ℕ∞) := by
  have h := scheme_card_eq_lem k (ULift.{u} (Fin m)) x hx
  have hc : Nat.card (ULift.{u} (Fin m)) = m := by simp [Nat.card_eq_fintype_card]
  rw [hc] at h
  exact h

private theorem aux_eq_lem_13799 {α : Type*} [TopologicalSpace α]
    {V : Set α} (hVopen : IsOpen V) (h_step_3761 : IsIrreducible V) {T : Set α}
    (hT : T ∈ irreducibleComponents α) {x : α} (hxV : x ∈ V) (h_step_14262 : x ∈ T) : T = closure V := by
  have hsub : T ⊆ closure V := by
    intro y hy
    rw [mem_closure_iff]
    intro o ho hyo
    obtain ⟨z, -, h_step_49849, hzV⟩ := hT.1.2 o V ho hVopen ⟨y, hy, hyo⟩ ⟨x, h_step_14262, hxV⟩
    exact ⟨z, h_step_49849, hzV⟩
  exact le_antisymm hsub (hT.2 h_step_3761.closure hsub)

private theorem aux_mem_lem_1508 {α : Type*} [TopologicalSpace α]
    (hfin : (irreducibleComponents α).Finite) {T₀ : Set α} (hT₀ : IsIrreducible T₀) {z : α}
    (h_step_26041 : z ∈ T₀) (huniq : ∀ T ∈ irreducibleComponents α, z ∈ T → T = T₀) :
    ∃ W : Set α, IsOpen W ∧ IsIrreducible W ∧ z ∈ W := by
  have h_step_39743 : Set.Finite {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T} :=
    Set.Finite.subset hfin (fun T hT => hT.1)
  have hScl : IsClosed (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T}) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion h_step_39743
      (fun T hT => isClosed_of_mem_irreducibleComponents _ hT.1)
  have h_step_52143 : z ∈ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ := by
    intro hcon
    obtain ⟨T, hTS, h_step_36618⟩ := hcon
    exact hTS.2 h_step_36618
  have h_step_54597 : (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ ⊆ T₀ := by
    intro y hy
    have hc : irreducibleComponent y ∈ irreducibleComponents α :=
      irreducibleComponent_mem_irreducibleComponents y
    have aux_sym_1439 : z ∈ irreducibleComponent y := by
      by_contra hcon
      exact hy ⟨irreducibleComponent y, ⟨hc, hcon⟩, mem_irreducibleComponent⟩
    rw [← huniq _ hc aux_sym_1439]
    exact mem_irreducibleComponent
  refine ⟨_, hScl.isOpen_compl, ⟨⟨z, h_step_52143⟩, ?_⟩, h_step_52143⟩
  intro u v hu aux_sym_6589 hu' hv'
  obtain ⟨a, h_step_24638, hau⟩ := hu'
  obtain ⟨b, h_step_55926, hbv⟩ := hv'
  obtain ⟨c, -, ⟨hcu, h_step_37944⟩, h_step_8070, -⟩ :=
    hT₀.2 (u ∩ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ)
      (v ∩ (⋃₀ {T : Set α | T ∈ irreducibleComponents α ∧ z ∉ T})ᶜ)
      (hu.inter hScl.isOpen_compl) (aux_sym_6589.inter hScl.isOpen_compl)
      ⟨a, h_step_54597 h_step_24638, hau, h_step_24638⟩ ⟨b, h_step_54597 h_step_55926, hbv, h_step_55926⟩
  exact ⟨c, h_step_37944, hcu, h_step_8070⟩

private theorem mem_of_ideal_lem_54 {A : Type u} [CommRing A]
    [IsNoetherianRing A] (P : PrimeSpectrum A) (K : Ideal A) (hK : K.IsPrime)
    (aux_sym_2099 : ∀ q : Ideal A, q.IsPrime → q ≤ P.asIdeal → K ≤ q) :
    ∃ W : Set (PrimeSpectrum A), IsOpen W ∧ IsIrreducible W ∧ P ∈ W := by
  have h_step_43092 : IsIrreducible (PrimeSpectrum.zeroLocus (K : Set A)) := by
    rw [PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, hK.radical]
    exact hK
  have h_step_1413 : P ∈ PrimeSpectrum.zeroLocus (K : Set A) := by
    rw [PrimeSpectrum.mem_zeroLocus]
    exact fun a ha => aux_sym_2099 P.asIdeal P.isPrime le_rfl ha
  have hcomp : ∀ T ∈ irreducibleComponents (PrimeSpectrum A), P ∈ T →
      T = PrimeSpectrum.zeroLocus (K : Set A) := by
    intro T hT h_step_44540
    have h_step_19373 : IsClosed T := isClosed_of_mem_irreducibleComponents _ hT
    have hq : (PrimeSpectrum.vanishingIdeal T).IsPrime :=
      PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hT.1
    have h_step_54640 : PrimeSpectrum.zeroLocus ((PrimeSpectrum.vanishingIdeal T : Ideal A) : Set A)
        = T := by
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, h_step_19373.closure_eq]
    have h_step_38416 : PrimeSpectrum.vanishingIdeal T ≤ P.asIdeal := fun a ha =>
      (PrimeSpectrum.mem_vanishingIdeal T a).mp ha P h_step_44540
    have h_step_47465 : K ≤ PrimeSpectrum.vanishingIdeal T := aux_sym_2099 _ hq h_step_38416
    have h_step_50408 : T ⊆ PrimeSpectrum.zeroLocus (K : Set A) := by
      rw [← h_step_54640]
      exact PrimeSpectrum.zeroLocus_anti_mono (SetLike.coe_subset_coe.mpr h_step_47465)
    exact le_antisymm h_step_50408 (hT.2 h_step_43092 h_step_50408)
  have hfin : (irreducibleComponents (PrimeSpectrum A)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  exact aux_mem_lem_1508 hfin h_step_43092 h_step_1413 hcomp

private theorem scheme_ring_hom_lem {X : Scheme.{u}} {k : Type u} [Field k]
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

private theorem aux_lem_14163 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (V : X.Opens)
    (hV : IsAffineOpen V) : IsNoetherianRing ↥Γ(V.toScheme, ⊤) := by
  have hft := scheme_ring_hom_lem p V hV
  let _ : Algebra ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤) :=
    (CommRingCat.Hom.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      Scheme.Hom.appTop (V.ι ≫ p))).toAlgebra
  have : Algebra.FiniteType ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤) := hft
  have : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  exact Algebra.FiniteType.isNoetherianRing ↥(CommRingCat.of k) ↥Γ(V.toScheme, ⊤)

private theorem localization_of_scheme_lem_2 {Y : Scheme.{u}} (R : CommRingCat.{u})
    (e : Y ≅ Spec R) (y : Y) (hdom : IsDomain ↥(Y.presheaf.stalk y)) :
    IsDomain (Localization.AtPrime (schemeDef_165 R e y).asIdeal) := by
  have := hdom
  have hp : (schemeDef_165 R e y).asIdeal.IsPrime := (schemeDef_165 R e y).isPrime
  have h2 : IsLocalization.AtPrime
      ((Spec.structureSheaf ↥R).presheaf.stalk (schemeDef_165 R e y))
      (schemeDef_165 R e y).asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ↥R (schemeDef_165 R e y)
  have e2 : Localization.AtPrime (schemeDef_165 R e y).asIdeal ≃+*
      ((Spec.structureSheaf ↥R).presheaf.stalk (schemeDef_165 R e y)) :=
    (IsLocalization.algEquiv (schemeDef_165 R e y).asIdeal.primeCompl
      (Localization.AtPrime (schemeDef_165 R e y).asIdeal)
      ((Spec.structureSheaf ↥R).presheaf.stalk (schemeDef_165 R e y))).toRingEquiv
  have h4 : IsIso (e.hom.stalkMap y) := inferInstance
  have aux_sym_7858 : ((Spec.structureSheaf ↥R).presheaf.stalk (schemeDef_165 R e y)) ≃+*
      ↥(Y.presheaf.stalk y) :=
    (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  exact (e2.trans aux_sym_7858).toMulEquiv.isDomain _

private theorem mem_of_scheme_lem_21 {Y : Scheme.{u}} (R : CommRingCat.{u})
    [IsNoetherianRing ↥R] (e : Y ≅ Spec R) (y : Y)
    (hdom : IsDomain ↥(Y.presheaf.stalk y)) :
    ∃ V : Set Y, IsOpen V ∧ IsIrreducible V ∧ y ∈ V := by
  have hPp : (schemeDef_165 R e y).asIdeal.IsPrime := (schemeDef_165 R e y).isPrime
  have h_step_19936 : IsDomain (Localization.AtPrime (schemeDef_165 R e y).asIdeal) :=
    localization_of_scheme_lem_2 R e y hdom
  have hbot : (⊥ : Ideal (Localization.AtPrime (schemeDef_165 R e y).asIdeal)).IsPrime :=
    Ideal.isPrime_bot
  have h_step_19372 : (Ideal.comap
      (algebraMap ↥R (Localization.AtPrime (schemeDef_165 R e y).asIdeal))
      (⊥ : Ideal (Localization.AtPrime (schemeDef_165 R e y).asIdeal))).IsPrime :=
    Ideal.comap_isPrime _ _
  have aux_sym_2099 : ∀ q : Ideal ↥R, q.IsPrime → q ≤ (schemeDef_165 R e y).asIdeal →
      Ideal.comap (algebraMap ↥R (Localization.AtPrime (schemeDef_165 R e y).asIdeal))
        (⊥ : Ideal (Localization.AtPrime (schemeDef_165 R e y).asIdeal)) ≤ q := by
    intro q hq h_step_38416 a ha
    have h0 : algebraMap ↥R (Localization.AtPrime (schemeDef_165 R e y).asIdeal) a = 0 := by
      simpa [Ideal.mem_comap, Submodule.mem_bot] using ha
    have h1 : algebraMap ↥R (Localization.AtPrime (schemeDef_165 R e y).asIdeal) a
        = algebraMap ↥R (Localization.AtPrime (schemeDef_165 R e y).asIdeal) 0 := by
      rw [h0, map_zero]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists
      (schemeDef_165 R e y).asIdeal.primeCompl
      (Localization.AtPrime (schemeDef_165 R e y).asIdeal)).mp h1
    rw [mul_zero] at hc
    have hmem : (c : ↥R) * a ∈ q := by
      rw [hc]
      exact q.zero_mem
    rcases hq.mem_or_mem hmem with h | h
    · exact absurd (h_step_38416 h) c.2
    · exact h
  obtain ⟨W, h_step_39023, h_step_23898, h_step_42658⟩ :=
    mem_of_ideal_lem_54 (schemeDef_165 R e y)
      (Ideal.comap (algebraMap ↥R (Localization.AtPrime (schemeDef_165 R e y).asIdeal))
        (⊥ : Ideal (Localization.AtPrime (schemeDef_165 R e y).asIdeal))) h_step_19372 aux_sym_2099
  refine ⟨(Scheme.homeoOfIso e).symm '' W,
    (Scheme.homeoOfIso e).symm.isOpenMap W h_step_39023,
    h_step_23898.image _ (Scheme.homeoOfIso e).symm.continuous.continuousOn,
    ⟨schemeDef_165 R e y, h_step_42658, (Scheme.homeoOfIso e).symm_apply_apply y⟩⟩

private theorem mem_of_scheme_lem_23 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    ∃ V : Set X, IsOpen V ∧ IsIrreducible V ∧ x ∈ V := by
  obtain ⟨U, hxU, hU'⟩ := Scheme.mem_of_scheme_lem_32 x
  have : IsAffine U.toScheme := hU'
  have h_step_16721 : IsNoetherianRing ↥Γ(U.toScheme, ⊤) := aux_lem_14163 p U hU'
  have h_step_5035 : IsDomain ↥(X.presheaf.stalk x) := of_scheme_lem_67 p x
  have h_step_14047 : IsDomain ↥(U.toScheme.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    (U.stalkIso (⟨x, hxU⟩ : U)).commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  obtain ⟨V, hVopen, h_step_3761, hyV⟩ :=
    mem_of_scheme_lem_21 Γ(U.toScheme, ⊤) U.toScheme.isoSpec
      (⟨x, hxU⟩ : U) h_step_14047
  have h_step_23859 := U.ι.isOpenEmbedding
  exact ⟨U.ι.base '' V, h_step_23859.isOpenMap V hVopen,
    h_step_3761.image _ h_step_23859.continuous.continuousOn, ⟨(⟨x, hxU⟩ : U), hyV, rfl⟩⟩

theorem eq_of_scheme_lem_88 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T T' : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) (hT' : T' ∈ irreducibleComponents ↥X)
    {x : ↥X} (hx : x ∈ T) (hx' : x ∈ T') : T = T' := by
  have := hp
  obtain ⟨V, hVopen, h_step_3761, hxV⟩ := mem_of_scheme_lem_23 p x
  rw [aux_eq_lem_13799 hVopen h_step_3761 hT hxV hx,
    aux_eq_lem_13799 hVopen h_step_3761 hT' hxV hx']

theorem of_scheme_lem_104 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsClopen T := by
  have := hp
  have hclosed : IsClosed T := isClosed_of_mem_irreducibleComponents _ hT
  have hopen : IsOpen T := by
    rw [isOpen_iff_forall_mem_open]
    intro z h_step_36618
    obtain ⟨W, h_step_39023, h_step_23898, h_step_52143⟩ := mem_of_scheme_lem_23 p z
    refine ⟨W, ?_, h_step_39023, h_step_52143⟩
    rw [aux_eq_lem_13799 h_step_39023 h_step_23898 hT h_step_52143 h_step_36618]
    exact subset_closure
  exact ⟨hclosed, hopen⟩

theorem of_scheme_lem_227 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsClosed T :=
  (of_scheme_lem_104 p hp hT).isClosed

theorem of_scheme_lem_333 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    {T : Set ↥X} (hT : T ∈ irreducibleComponents ↥X) : IsOpen T :=
  (of_scheme_lem_104 p hp hT).isOpen

end AuxNs6572
