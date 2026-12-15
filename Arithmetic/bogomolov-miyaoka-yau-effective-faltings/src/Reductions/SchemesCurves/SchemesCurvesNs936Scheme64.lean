import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdeal
import Reductions.MatrixLinear.SchemesCurvesNs936IdealMem226
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace SchemesCurvesNs936

universe u

def schemeDef_64 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) : A →+* ↥Γ(W, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom

theorem scheme_eq_lem_78 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (r : A) :
    schemeDef_64 g V r =
      (g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) := rfl

theorem schemes_curves_eq_of_scheme_lem_1188 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) {V V' : W.Opens} (hV : V' ≤ V) (r : A) :
    schemeDef_64 g V' r =
      (W.presheaf.map (homOfLE hV).op).hom (schemeDef_64 g V r) := by
  have mvpoly_poly_coeff_eq_lem_106 : W.presheaf.map
        (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
      = W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op ≫
        W.presheaf.map (homOfLE hV).op :=
    W.presheaf.map_comp
      (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op
      (homOfLE hV).op
  have key : g.appLE ⊤ V' (le_top.trans (Scheme.Hom.preimage_top g).ge) =
      g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge) ≫
        W.presheaf.map (homOfLE hV).op := by
    show g.app ⊤ ≫ W.presheaf.map
          (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V' ≤ g ⁻¹ᵁ ⊤)).op
        = (g.app ⊤ ≫ W.presheaf.map
            (homOfLE (le_top.trans (Scheme.Hom.preimage_top g).ge : V ≤ g ⁻¹ᵁ ⊤)).op) ≫
          W.presheaf.map (homOfLE hV).op
    rw [Category.assoc, ← mvpoly_poly_coeff_eq_lem_106]
  exact congrArg
    (fun φ : Γ(Spec (CommRingCat.of A), (⊤ : (Spec (CommRingCat.of A)).Opens)) ⟶ Γ(W, V') =>
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r)) key

theorem ideal_eq_of_scheme_lem_30 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of R)) (V : W.affineOpens) :
    ((idealSchemeIdealDef_16 I).comap g).ideal V = Ideal.map (schemeDef_64 g (V : W.Opens)) I := by
  have h1 := Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 (idealSchemeIdealDef_16 I) g
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ V
      (le_top.trans (Scheme.Hom.preimage_top g).ge)
  rw [ideal_scheme_eq_lem_56, Ideal.map_map] at h1
  exact h1

private theorem schemes_curves_eq_lem_558 {A : Type u} [CommRing A] (S : Submonoid A) (x : A)
    (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap, map_pow]

private theorem schemes_curves_eq_of_ideal_lem_498 {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I) (r : R) :
    (idealDef_158 I a r).val =
      Localization.mk ((idealBijIdealDef I r : ↥(polySubmoduleIdealDef I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (polyIdealIdealDef I a))) := by
  rw [schemes_curves_eq_of_ideal_lem_404]
  rfl

theorem schemes_curves_exists_of_ideal_lem_24 {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) :
    ∃ (n : ℕ) (r : R), z * idealDef_158 I a (a : R) ^ n = idealDef_158 I a r := by
  obtain ⟨k, hk⟩ := z.den_mem
  obtain ⟨s, hs, hnum⟩ := (poly_iff_of_ideal_lem I z.deg z.num).mp z.num_mem_deg
  have h_poly_hyp_28 : ((z.den : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial k ((a : R) ^ k) := by
    rw [← hk]
    simp [poly_eq_of_ideal_lem_4, Polynomial.monomial_pow]
  by_cases hik : z.deg = k
  · refine ⟨k, s, ?_⟩
    apply HomogeneousLocalization.val_injective
    have key : z.num * ((idealBijIdealDef I (a : R) : ↥(polySubmoduleIdealDef I 0)) : ↥(reesAlgebra I)) ^ k
        = z.den * ((idealBijIdealDef I s : ↥(polySubmoduleIdealDef I 0)) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      push_cast
      rw [hnum, h_poly_hyp_28, hik, poly_eq_of_ideal_lem_10, poly_eq_of_ideal_lem_10,
        ← Polynomial.C_pow, ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, mul_comm]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, schemes_curves_eq_of_ideal_lem_498, schemes_curves_eq_lem_558, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simpa using key⟩
  · refine ⟨0, 0, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hak : (a : R) ^ k = 0 := by
      have h0 := (coeff_iff_of_ideal_lem I z.deg z.den).mp z.den_mem_deg k (Ne.symm hik)
      rw [h_poly_hyp_28] at h0
      simpa using h0
    have h_ne_zero_hyp_1164 : (z.den : ↥(reesAlgebra I)) = 0 := by
      apply Subtype.ext
      rw [h_poly_hyp_28, hak]
      simp
    have h_step_hyp_48054 : (0 : ↥(reesAlgebra I)) ∈ Submonoid.powers (polyIdealIdealDef I a) := ⟨k, hk.trans h_ne_zero_hyp_1164⟩
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, schemes_curves_eq_of_ideal_lem_498, schemes_curves_eq_lem_558, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨0, h_step_hyp_48054⟩, by simp [h_ne_zero_hyp_1164]⟩

def idealSchemeDef_74 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ idealSchemeIdealDef_6 I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (idealDef_34 I b ''ᵁ ⊤)) :
    HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I b) →+* ↥Γ(W, V) :=
  ((idealDef_298 I b).hom ≫ h.appLE (idealDef_34 I b ''ᵁ ⊤) V hV).hom

theorem schemes_curves_eq_of_ideal_scheme_lem_436 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ idealSchemeIdealDef_6 I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (idealDef_34 I b ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I b)) :
    idealSchemeDef_74 I h b V hV z =
      (h.appLE (idealDef_34 I b ''ᵁ ⊤) V hV).hom ((idealDef_298 I b).hom.hom z) :=
  rfl

theorem schemes_curves_eq_of_ideal_scheme_lem_406 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ idealSchemeIdealDef_6 I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (idealDef_34 I b ''ᵁ ⊤)) (r : R) :
    idealSchemeDef_74 I h b V hV (idealDef_158 I b r) =
      schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) V r := by
  have key : CommRingCat.ofHom (idealDef_158 I b) ≫ ((idealDef_298 I b).hom ≫
        h.appLE (idealDef_34 I b ''ᵁ ⊤) V hV)
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (h ≫ SchemesCurvesNs310.idealDef_60 I).appLE ⊤ V
          (le_top.trans (Scheme.Hom.preimage_top (h ≫ SchemesCurvesNs310.idealDef_60 I)).ge) := by
    rw [← Category.assoc, scheme_eq_of_ideal_lem_30, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : CommRingCat.of R ⟶ Γ(W, V) => φ.hom r) key

theorem ideal_eq_of_scheme_lem_48 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ idealSchemeIdealDef_6 I) (a : ↥I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ h ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤)) :
    ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal V =
      Ideal.span
        {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)} := by
  have hfac : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens)
      = RingHom.comp (idealSchemeDef_74 I h a (V : W.Opens) hV) (idealDef_158 I a) := by
    ext r
    exact (schemes_curves_eq_of_ideal_scheme_lem_406 I h a (V : W.Opens) hV r).symm
  have h2 : Ideal.map (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens)) I
      = Ideal.span
          {idealSchemeDef_74 I h a (V : W.Opens) hV (idealDef_158 I a (a : R))} := by
    rw [hfac, ← Ideal.map_map, ideal_eq_lem_132 I a, Ideal.map_span, Set.image_singleton]
  rw [ideal_eq_of_scheme_lem_30 I (h ≫ SchemesCurvesNs310.idealDef_60 I) V, h2,
    schemes_curves_eq_of_ideal_scheme_lem_406 I h a (V : W.Opens) hV (a : R)]

private theorem schemes_curves_mem_of_ideal_lem_40 {B : Type u} [CommRing B] {s t : B}
    (hs : s ∈ nonZeroDivisors B)
    (hst : Ideal.span ({s} : Set B) = Ideal.span ({t} : Set B)) :
    t ∈ nonZeroDivisors B := by
  obtain ⟨hs1, det_eq_lem_132⟩ := mem_nonZeroDivisors_iff.mp hs
  have h1 : t ∈ Ideal.span ({s} : Set B) := by
    rw [hst]; exact Ideal.mem_span_singleton_self t
  have h2 : s ∈ Ideal.span ({t} : Set B) := by
    rw [← hst]; exact Ideal.mem_span_singleton_self s
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := Ideal.mem_span_singleton'.mp h2
  have h3 : v * (u * s) = s := by rw [hu, core_arithmetic_eq_lem_15176]
  have hss : s * (1 - v * u) = 0 := by linear_combination -h3
  have h4 : (1 : B) - v * u = 0 := hs1 _ hss
  have hvu : v * u = 1 := by linear_combination -h4
  have key : ∀ y : B, t * y = 0 → y = 0 := by
    intro y hy
    have h5 : s * (u * y) = 0 := by linear_combination hy + y * hu
    have core_arithmetic_eq_lem_23628 : u * y = 0 := hs1 _ h5
    linear_combination v * core_arithmetic_eq_lem_23628 - y * hvu
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun y hy => key y (by rw [mul_comm]; exact hy)⟩

private theorem ideal_eq_of_scheme_lem_18 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) {V V' : W.Opens} (hV : V' ≤ V) :
    Ideal.map (schemeDef_64 g V') I
      = Ideal.map (W.presheaf.map (homOfLE hV).op).hom (Ideal.map (schemeDef_64 g V) I) := by
  have e : (W.presheaf.map (homOfLE hV).op).hom.comp (schemeDef_64 g V) = schemeDef_64 g V' :=
    RingHom.ext fun x => (schemes_curves_eq_of_scheme_lem_1188 g hV x).symm
  rw [Ideal.map_map, e]

private theorem schemes_curves_mem_of_ideal_lem_4 {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(idealSchemeIdealDef_6 I)) :
    ∃ c : ↥I, p ∈ (idealDef_34 I c).opensRange := by
  have hcov : (⨆ c : ↥I, (idealDef_34 I c).opensRange) = ⊤ := by
    simp only [schemes_curves_eq_of_ideal_lem_378]
    exact schemes_curves_eq_of_ideal_lem_116 I
  have hp : p ∈ (⨆ c : ↥I, (idealDef_34 I c).opensRange) := by
    rw [hcov]; trivial
  simpa using hp

private theorem schemes_curves_mem_of_scheme_lem_32 {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r)
    ↥Γ(W, W.basicOpen r) hs

private theorem schemes_curves_eq_of_ideal_lem_72 {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (ideal_mem_lem_16 I c) (ideal_mem_lem_16 I a)
      = idealDef_84 I c a := by
  apply HomogeneousLocalization.val_injective
  rw [schemes_curves_eq_of_ideal_lem_168]
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.val_mk, pow_one]

private theorem prime_eq_of_ideal_lem_10 {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c)) :
    idealDef_34 I c ⁻¹ᵁ
        ((idealSchemeIdealDef_6 I).basicOpen ((idealDef_298 I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  have e : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c)))).Opens)
      ≤ idealDef_34 I c ⁻¹ᵁ (idealDef_34 I c ''ᵁ ⊤) := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have happ : (idealDef_34 I c).appLE (idealDef_34 I c ''ᵁ ⊤) ⊤ e
      = ((idealDef_34 I c).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]
    rfl
  have hiso : (((idealDef_34 I c).appIso ⊤).hom).hom ((idealDef_298 I c).hom.hom z)
      = (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c)))).inv.hom z := by
    rw [scheme_eq_of_ideal_lem_2]
    exact congrArg
      (fun φ : Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c))), ⊤) ⟶
          Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c))), ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c)))).inv.hom z))
      ((idealDef_34 I c).appIso ⊤).inv_hom_id
  have h2 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c)))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c)))).inv.hom z)
      = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c))) z
  have h1 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c)))).basicOpen
        (((idealDef_34 I c).appLE (idealDef_34 I c ''ᵁ ⊤) ⊤ e).hom
          ((idealDef_298 I c).hom.hom z))
      = ⊤ ⊓ idealDef_34 I c ⁻¹ᵁ
          ((idealSchemeIdealDef_6 I).basicOpen ((idealDef_298 I c).hom.hom z)) :=
    Scheme.basicOpen_appLE (idealDef_34 I c) ⊤ (idealDef_34 I c ''ᵁ ⊤) e
      ((idealDef_298 I c).hom.hom z)
  rw [happ, hiso, h2, top_inf_eq] at h1
  exact h1.symm

private theorem schemes_curves_le_of_ideal_lem_20 {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (idealSchemeIdealDef_6 I).basicOpen ((idealDef_298 I c).hom.hom (idealDef_84 I c a))
      ≤ (idealDef_34 I a).opensRange := by
  have hpre : idealDef_34 I c ⁻¹ᵁ (idealDef_34 I a).opensRange
      = PrimeSpectrum.basicOpen (idealDef_84 I c a) := by
    rw [schemes_curves_eq_of_ideal_lem_378, schemes_curves_eq_of_ideal_lem_322, ← schemes_curves_eq_of_ideal_lem_72 I c a]
    exact Proj.awayι_preimage_basicOpen (polySubmoduleIdealDef I) (ideal_mem_lem_16 I c) Nat.one_pos
      (ideal_mem_lem_16 I a) Nat.one_pos
  intro p hp
  have hsub : (idealSchemeIdealDef_6 I).basicOpen ((idealDef_298 I c).hom.hom (idealDef_84 I c a))
      ≤ idealDef_34 I c ''ᵁ ⊤ := Scheme.basicOpen_le _ _
  obtain ⟨q, -, hq⟩ := hsub hp
  rw [← hq] at hp
  have norm_le_lem_540 : q ∈ idealDef_34 I c ⁻¹ᵁ
      ((idealSchemeIdealDef_6 I).basicOpen ((idealDef_298 I c).hom.hom (idealDef_84 I c a))) := hp
  rw [prime_eq_of_ideal_lem_10, ← hpre] at norm_le_lem_540
  rw [← hq]
  exact norm_le_lem_540

private theorem schemes_curves_eq_of_ideal_scheme_lem_212 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ idealSchemeIdealDef_6 I) (c : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (idealDef_34 I c ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I c)) :
    W.basicOpen (idealSchemeDef_74 I h c V hV z)
      = V ⊓ h ⁻¹ᵁ ((idealSchemeIdealDef_6 I).basicOpen ((idealDef_298 I c).hom.hom z)) := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_436]
  exact Scheme.basicOpen_appLE h V (idealDef_34 I c ''ᵁ ⊤) hV
    ((idealDef_298 I c).hom.hom z)

private theorem schemes_curves_mem_of_ideal_scheme_lem_10 {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ idealSchemeIdealDef_6 I) (c a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (idealDef_34 I c ''ᵁ ⊤)) {w : ↥W}
    (hw : w ∈ W.basicOpen (idealSchemeDef_74 I h c V hV (idealDef_84 I c a))) :
    h.base w ∈ (idealDef_34 I a).opensRange := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_212 I h c V hV (idealDef_84 I c a)] at hw
  have core_arithmetic_exists_lem_718 : h.base w ∈
      (idealSchemeIdealDef_6 I).basicOpen ((idealDef_298 I c).hom.hom (idealDef_84 I c a)) := hw.2
  exact schemes_curves_le_of_ideal_lem_20 I c a core_arithmetic_exists_lem_718

theorem schemes_curves_mem_of_ideal_scheme_lem_28 {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ idealSchemeIdealDef_6 I)
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)))
    (w : ↥W) (a : ↥I)
    (hex : ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
      ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal V =
        Ideal.span
          {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)}) :
    h.base w ∈ (idealDef_34 I a).opensRange := by
  obtain ⟨V, hwV, h_step_hyp_59656⟩ := hex
  obtain ⟨c, hc⟩ := schemes_curves_mem_of_ideal_lem_4 I (h.base w)
  obtain ⟨h_step_hyp_26188, g, h_mem_hyp_2694, h_step_hyp_49736, h_step_hyp_30698⟩ := h_step_hyp_53988 w
  have h_mem_hyp_3604 : w ∈ ((V : W.Opens) ⊓ h ⁻¹ᵁ (idealDef_34 I c ''ᵁ ⊤) : W.Opens) := by
    refine ⟨hwV, ?_⟩
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hc
  obtain ⟨r, h_card_le_hyp_374, hwr⟩ := h_step_hyp_26188.2.exists_basicOpen_le
    (⟨w, h_mem_hyp_3604⟩ : ↥((V : W.Opens) ⊓ h ⁻¹ᵁ (idealDef_34 I c ''ᵁ ⊤) : W.Opens)) h_mem_hyp_2694
  have h_step_hyp_39638 : IsAffineOpen (W.basicOpen r) := h_step_hyp_26188.2.basicOpen r
  have h_exp_le_hyp_62 : W.basicOpen r ≤ (V : W.Opens) := le_trans h_card_le_hyp_374 inf_le_left
  have hVc : W.basicOpen r ≤ h ⁻¹ᵁ (idealDef_34 I c ''ᵁ ⊤) := le_trans h_card_le_hyp_374 inf_le_right
  have hVU : W.basicOpen r ≤ (h_step_hyp_26188 : W.Opens) := W.basicOpen_le r
  have val_fld_6084 : Ideal.map (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r)) I
      = Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r) (c : R)} := by
    have e1 := ideal_eq_of_scheme_lem_30 I (h ≫ SchemesCurvesNs310.idealDef_60 I)
      (⟨W.basicOpen r, h_step_hyp_39638⟩ : W.affineOpens)
    have e2 := ideal_eq_of_scheme_lem_48 I h c
      (⟨W.basicOpen r, h_step_hyp_39638⟩ : W.affineOpens) hVc
    exact e1.symm.trans e2
  have h_le_hyp_7922 : Ideal.map (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r)) I
      = Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r) (a : R)} := by
    have e1 : Ideal.map (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens)) I
        = Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)} :=
      (ideal_eq_of_scheme_lem_30 I (h ≫ SchemesCurvesNs310.idealDef_60 I) V).symm.trans h_step_hyp_59656
    rw [ideal_eq_of_scheme_lem_18 I (h ≫ SchemesCurvesNs310.idealDef_60 I) h_exp_le_hyp_62, e1, Ideal.map_span,
      Set.image_singleton, ← schemes_curves_eq_of_scheme_lem_1188 (h ≫ SchemesCurvesNs310.idealDef_60 I) h_exp_le_hyp_62 (a : R)]
  have val_fld_4034 : Ideal.map (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r)) I
      = Ideal.span {(W.presheaf.map (homOfLE hVU).op).hom g} := by
    have e1 : Ideal.map (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (h_step_hyp_26188 : W.Opens)) I
        = Ideal.span {g} :=
      (ideal_eq_of_scheme_lem_30 I (h ≫ SchemesCurvesNs310.idealDef_60 I) h_step_hyp_26188).symm.trans h_step_hyp_30698
    rw [ideal_eq_of_scheme_lem_18 I (h ≫ SchemesCurvesNs310.idealDef_60 I) hVU, e1, Ideal.map_span,
      Set.image_singleton]
  have h_step_hyp_58526 : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r) (c : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) :=
    schemes_curves_mem_of_ideal_lem_40 (schemes_curves_mem_of_scheme_lem_32 h_step_hyp_26188.2 r h_step_hyp_49736 hVU)
      (val_fld_4034.symm.trans val_fld_6084)
  have h_eq_hyp_322 : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r) (a : R)
      = idealSchemeDef_74 I h c (W.basicOpen r) hVc (idealDef_84 I c a) *
        schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r) (c : R) := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_406 I h c (W.basicOpen r) hVc (a : R),
      ← schemes_curves_eq_of_ideal_scheme_lem_406 I h c (W.basicOpen r) hVc (c : R), ← map_mul,
      schemes_curves_eq_of_ideal_lem_294 I c a]
  have h_mem_hyp_1790 : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r) (c : R)
      ∈ Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r) (a : R)} := by
    rw [← h_le_hyp_7922]
    exact Ideal.mem_map_of_mem _ c.2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h_mem_hyp_1790
  have hnz := mem_nonZeroDivisors_iff.mp h_step_hyp_58526
  have h1 : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen r) (c : R) *
      (1 - d * idealSchemeDef_74 I h c (W.basicOpen r) hVc (idealDef_84 I c a)) = 0 := by
    linear_combination -hd + d * h_eq_hyp_322
  have h2 : (1 : ↥Γ(W, W.basicOpen r)) -
      d * idealSchemeDef_74 I h c (W.basicOpen r) hVc (idealDef_84 I c a) = 0 := hnz.1 _ h1
  have hunit : IsUnit (idealSchemeDef_74 I h c (W.basicOpen r) hVc (idealDef_84 I c a)) :=
    ⟨⟨idealSchemeDef_74 I h c (W.basicOpen r) hVc (idealDef_84 I c a), d,
      by linear_combination -h2, by linear_combination -h2⟩, rfl⟩
  have hmem : w ∈ W.basicOpen (idealSchemeDef_74 I h c (W.basicOpen r) hVc (idealDef_84 I c a)) := by
    rw [W.basicOpen_of_isUnit hunit]
    exact hwr
  exact schemes_curves_mem_of_ideal_scheme_lem_10 I h c a (W.basicOpen r) hVc hmem

private theorem ideal_mem_of_scheme_lem_4 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ idealSchemeIdealDef_6 I)
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)))
    (a : ↥I) (w : ↥W) :
    w ∈ h ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤) ↔
      ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
        ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal V =
          Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R)} := by
  constructor
  · intro hw
    have hw' : w ∈ ((h ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤) : W.Opens) : Set ↥W) := hw
    obtain ⟨v, core_arithmetic_eq_lem_15176, hwV, h_step_hyp_33630⟩ :=
      (W.isBasis_affineOpens).exists_subset_of_mem_open hw'
        (TopologicalSpace.Opens.isOpen (h ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤)))
    obtain ⟨V, h_step_hyp_35314, rfl⟩ := core_arithmetic_eq_lem_15176
    have hle : ((⟨V, h_step_hyp_35314⟩ : W.affineOpens) : W.Opens)
        ≤ h ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤) := SetLike.coe_subset_coe.mp h_step_hyp_33630
    exact ⟨⟨V, h_step_hyp_35314⟩, hwV, ideal_eq_of_scheme_lem_48 I h a ⟨V, h_step_hyp_35314⟩ hle⟩
  · intro hex
    have hmem := schemes_curves_mem_of_ideal_scheme_lem_28 I h h_step_hyp_53988 w a hex
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hmem

theorem schemes_curves_eq_of_ideal_scheme_lem_910 {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ idealSchemeIdealDef_6 I)
    (he : h₁ ≫ SchemesCurvesNs310.idealDef_60 I = h₂ ≫ SchemesCurvesNs310.idealDef_60 I)
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap (h₁ ≫ SchemesCurvesNs310.idealDef_60 I)))
    (a : ↥I) :
    h₁ ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤) = h₂ ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤) := by
  have h_step_hyp_43878 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap (h₂ ≫ SchemesCurvesNs310.idealDef_60 I)) := by
    rw [← he]
    exact h_step_hyp_53988
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro w
  have e1 := ideal_mem_of_scheme_lem_4 I h₁ h_step_hyp_53988 a w
  have e2 := ideal_mem_of_scheme_lem_4 I h₂ h_step_hyp_43878 a w
  rw [he] at e1
  exact e1.trans e2.symm

theorem schemes_curves_exists_of_ideal_scheme_lem_12 {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ idealSchemeIdealDef_6 I)
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)))
    (w : ↥W) :
    ∃ (a : ↥I) (V : W.affineOpens), w ∈ (V : W.Opens) ∧
      (V : W.Opens) ≤ h ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤) ∧
      schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (V : W.Opens) (a : R) ∈
        nonZeroDivisors ↥Γ(W, (V : W.Opens)) := by
  obtain ⟨a, ha⟩ := schemes_curves_mem_of_ideal_lem_4 I (h.base w)
  have h_mem_hyp_1676 : w ∈ h ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤) := by
    have h1 := ha
    rw [← Scheme.Hom.image_top_eq_opensRange (idealDef_34 I a)] at h1
    exact h1
  obtain ⟨U, c, h_mem_hyp_2694, h_step_hyp_58526, h_ideal_norm_ideal_le_hyp_10⟩ := h_step_hyp_53988 w
  have h_step_hyp_37136 : IsAffineOpen (U : W.Opens) := U.2
  obtain ⟨t, h_norm_le_hyp_118, hwt⟩ :=
    h_step_hyp_37136.exists_basicOpen_le (V := h ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤)) ⟨w, h_mem_hyp_1676⟩ h_mem_hyp_2694
  have h_le_hyp_1834 : w ∈ W.basicOpen t := hwt
  have : IsLocalization.Away t ↥Γ(W, W.basicOpen t) := h_step_hyp_37136.isLocalization_basicOpen t
  have hres : schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen t)
      = RingHom.comp (algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)))
          (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (U : W.Opens)) := by
    ext r
    exact schemes_curves_eq_of_scheme_lem_1188 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen_le t) r
  have h_ideal_hyp_90 : Ideal.map (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (U : W.Opens)) I
      = Ideal.span {c} := by
    rw [← ideal_eq_of_scheme_lem_30 I (h ≫ SchemesCurvesNs310.idealDef_60 I) U]
    exact h_ideal_norm_ideal_le_hyp_10
  have h_eq_hyp_8790 : Ideal.map (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen t)) I
      = Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c} := by
    rw [hres, ← Ideal.map_map, h_ideal_hyp_90, Ideal.map_span, Set.image_singleton]
  have e1 : ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal
        ⟨W.basicOpen t, h_step_hyp_37136.basicOpen t⟩
      = Ideal.map (schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen t)) I :=
    ideal_eq_of_scheme_lem_30 I (h ≫ SchemesCurvesNs310.idealDef_60 I) ⟨W.basicOpen t, h_step_hyp_37136.basicOpen t⟩
  have e2 : ((idealSchemeIdealDef_16 I).comap (h ≫ SchemesCurvesNs310.idealDef_60 I)).ideal
        ⟨W.basicOpen t, h_step_hyp_37136.basicOpen t⟩
      = Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen t) (a : R)} :=
    ideal_eq_of_scheme_lem_48 I h a ⟨W.basicOpen t, h_step_hyp_37136.basicOpen t⟩ h_norm_le_hyp_118
  have h_mem_hyp_2074 : Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c}
      = Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen t) (a : R)} :=
    h_eq_hyp_8790.symm.trans (e1.symm.trans e2)
  have h_mem_hyp_668 : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ Ideal.span {schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen t) (a : R)} := by
    rw [← h_mem_hyp_2074]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h_mem_hyp_668
  have h_step_hyp_32102 : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers t)
      ↥Γ(W, W.basicOpen t) h_step_hyp_58526
  have h_step_hyp_31362 : d * schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) (W.basicOpen t) (a : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) := by
    rw [hd]
    exact h_step_hyp_32102
  exact ⟨a, ⟨W.basicOpen t, h_step_hyp_37136.basicOpen t⟩, h_le_hyp_1834, h_norm_le_hyp_118,
    (mul_mem_nonZeroDivisors.mp h_step_hyp_31362).2⟩

private theorem schemes_curves_eq_of_ideal_scheme_lem_170 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ idealSchemeIdealDef_6 I) (a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) (n : ℕ) (r : R)
    (hnr : z * idealDef_158 I a (a : R) ^ n = idealDef_158 I a r) :
    idealSchemeDef_74 I h a V hV z * schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) V (a : R) ^ n
      = schemeDef_64 (h ≫ SchemesCurvesNs310.idealDef_60 I) V r := by
  have deriv_coeff_nat_deg_le_lem_6 : idealSchemeDef_74 I h a V hV (idealDef_158 I a (a : R) ^ n)
      = idealSchemeDef_74 I h a V hV (idealDef_158 I a (a : R)) ^ n :=
    map_pow (idealSchemeDef_74 I h a V hV) (idealDef_158 I a (a : R)) n
  have h0 : idealSchemeDef_74 I h a V hV (z * idealDef_158 I a (a : R) ^ n)
      = idealSchemeDef_74 I h a V hV (idealDef_158 I a r) := by rw [hnr]
  rw [map_mul, deriv_coeff_nat_deg_le_lem_6, schemes_curves_eq_of_ideal_scheme_lem_406, schemes_curves_eq_of_ideal_scheme_lem_406] at h0
  exact h0

private def schemeDef_116 {W : Scheme.{u}} (submoduleDef_46 : ↥W → W.Opens)
    (h_step_hyp_28078 : ∀ w : ↥W, IsAffineOpen (submoduleDef_46 w)) (hmem : ∀ w : ↥W, w ∈ submoduleDef_46 w) : W.OpenCover :=
  Scheme.Cover.mkOfCovers ↥W (fun w => Spec Γ(W, submoduleDef_46 w)) (fun w => (h_step_hyp_28078 w).fromSpec)
    (fun x => by
      have hx : x ∈ Set.range ((h_step_hyp_28078 x).fromSpec).base := by
        rw [(h_step_hyp_28078 x).range_fromSpec]
        exact hmem x
      obtain ⟨y, hy⟩ := hx
      exact ⟨x, y, hy⟩)
    (fun w => inferInstance)

private theorem schemes_curves_eq_of_ideal_scheme_lem_1104 {R : Type u} [CommRing R] {I : Ideal R}
    {W : Scheme.{u}} (h₁ h₂ : W ⟶ idealSchemeIdealDef_6 I)
    (he : h₁ ≫ SchemesCurvesNs310.idealDef_60 I = h₂ ≫ SchemesCurvesNs310.idealDef_60 I)
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap (h₁ ≫ SchemesCurvesNs310.idealDef_60 I)))
    (a : ↥I) (V : W.Opens) (h_step_hyp_28078 : IsAffineOpen V)
    (hle : V ≤ h₁ ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤))
    (hnzd : schemeDef_64 (h₁ ≫ SchemesCurvesNs310.idealDef_60 I) V (a : R) ∈
      nonZeroDivisors ↥Γ(W, V)) :
    h_step_hyp_28078.fromSpec ≫ h₁ = h_step_hyp_28078.fromSpec ≫ h₂ := by
  have hle₂ : V ≤ h₂ ⁻¹ᵁ (idealDef_34 I a ''ᵁ ⊤) := by
    rw [← schemes_curves_eq_of_ideal_scheme_lem_910 h₁ h₂ he h_step_hyp_53988 a]
    exact hle
  have h_step_hyp_6972 : IsAffineOpen (idealDef_34 I a ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion (idealDef_34 I a)
  have hcp : idealSchemeDef_74 I h₁ a V hle = idealSchemeDef_74 I h₂ a V hle₂ := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, r, hnr⟩ := schemes_curves_exists_of_ideal_lem_24 I a z
    have linear_recurrence_eq_lem_486 := schemes_curves_eq_of_ideal_scheme_lem_170 I h₁ a V hle z n r hnr
    have linear_recurrence_eq_lem_500 := schemes_curves_eq_of_ideal_scheme_lem_170 I h₂ a V hle₂ z n r hnr
    rw [← he] at linear_recurrence_eq_lem_500
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem hnzd n)).mp (linear_recurrence_eq_lem_486.trans linear_recurrence_eq_lem_500.symm)
  have h_eq_hyp_5218 : (idealDef_298 I a).hom ≫ h₁.appLE (idealDef_34 I a ''ᵁ ⊤) V hle
      = (idealDef_298 I a).hom ≫ h₂.appLE (idealDef_34 I a ''ᵁ ⊤) V hle₂ :=
    CommRingCat.hom_ext hcp
  have happ : h₁.appLE (idealDef_34 I a ''ᵁ ⊤) V hle
      = h₂.appLE (idealDef_34 I a ''ᵁ ⊤) V hle₂ := by
    calc h₁.appLE (idealDef_34 I a ''ᵁ ⊤) V hle
        = (idealDef_298 I a).inv ≫ (idealDef_298 I a).hom ≫
            h₁.appLE (idealDef_34 I a ''ᵁ ⊤) V hle := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (idealDef_298 I a).inv ≫ (idealDef_298 I a).hom ≫
            h₂.appLE (idealDef_34 I a ''ᵁ ⊤) V hle₂ := by rw [h_eq_hyp_5218]
      _ = h₂.appLE (idealDef_34 I a ''ᵁ ⊤) V hle₂ := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have E₁ := IsAffineOpen.SpecMap_appLE_fromSpec h₁ h_step_hyp_6972 h_step_hyp_28078 hle
  have E₂ := IsAffineOpen.SpecMap_appLE_fromSpec h₂ h_step_hyp_6972 h_step_hyp_28078 hle₂
  rw [← E₁, ← E₂, happ]

theorem schemes_curves_eq_of_ideal_scheme_lem_28 {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ idealSchemeIdealDef_6 I)
    (he : h₁ ≫ SchemesCurvesNs310.idealDef_60 I = h₂ ≫ SchemesCurvesNs310.idealDef_60 I)
    (h_step_hyp_53988 : SchemesCurvesNs714 ((idealSchemeIdealDef_16 I).comap (h₁ ≫ SchemesCurvesNs310.idealDef_60 I))) :
    h₁ = h₂ := by
  classical
  choose matrix_linear_eq_lem_2192 submoduleDef_46 hmem hle hnzd using schemes_curves_exists_of_ideal_scheme_lem_12 I h₁ h_step_hyp_53988
  refine (schemeDef_116 (fun w => (submoduleDef_46 w : W.Opens)) (fun w => (submoduleDef_46 w).2) hmem).hom_ext
    h₁ h₂ fun w => ?_
  exact schemes_curves_eq_of_ideal_scheme_lem_1104 h₁ h₂ he h_step_hyp_53988 (matrix_linear_eq_lem_2192 w) ((submoduleDef_46 w : W.Opens)) (submoduleDef_46 w).2
    (hle w) (hnzd w)

end SchemesCurvesNs936
