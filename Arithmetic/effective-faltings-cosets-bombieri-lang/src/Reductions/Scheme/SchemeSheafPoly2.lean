import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Scheme.SchemeSheafIdeal12
import Reductions.Polynomial.PolySubmoduleLinearMapMem
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafIdeal8

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace AuxNs6572

universe u

def schemeRingHomDef_10 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) : A →+* ↥Γ(W, V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
    g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom

theorem scheme_lem_29 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (r : A) :
    schemeRingHomDef_10 g V r =
      (g.appLE ⊤ V (le_top.trans (Scheme.Hom.preimage_top g).ge)).hom
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r) := rfl

theorem of_scheme_lem_516 {A : Type u} [CommRing A] {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of A)) {V V' : W.Opens} (hV : V' ≤ V) (r : A) :
    schemeRingHomDef_10 g V' r =
      (W.presheaf.map (homOfLE hV).op).hom (schemeRingHomDef_10 g V r) := by
  have aux_sym_5060 : W.presheaf.map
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
    rw [Category.assoc, ← aux_sym_5060]
  exact congrArg
    (fun φ : Γ(Spec (CommRingCat.of A), (⊤ : (Spec (CommRingCat.of A)).Opens)) ⟶ Γ(W, V') =>
      φ.hom ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom r)) key

theorem ideal_comap_eq_of_scheme_lem {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (g : W ⟶ Spec (CommRingCat.of R)) (V : W.affineOpens) :
    ((schemeSheafIdealDef_3 I).comap g).ideal V = Ideal.map (schemeRingHomDef_10 g (V : W.Opens)) I := by
  have h1 := Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13 (schemeSheafIdealDef_3 I) g
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ V
      (le_top.trans (Scheme.Hom.preimage_top g).ge)
  rw [scheme_ideal_lem_2, Ideal.map_map] at h1
  exact h1

private theorem localization_eq_of_submonoid_lem_2 {A : Type u} [CommRing A] (S : Submonoid A) (x : A)
    (n : ℕ) :
    Localization.mk x (1 : S) ^ n = Localization.mk (x ^ n) (1 : S) := by
  rw [Localization.mk_one_eq_algebraMap, Localization.mk_one_eq_algebraMap, map_pow]

private theorem localization_submonoid_of_ideal_lem {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I) (r : R) :
    (ringHomDef_81 I a r).val =
      Localization.mk ((idealRingHomDef_13 I r : ↥(polySubmoduleLinearMapDef I 0)) : ↥(reesAlgebra I))
        (1 : ↥(Submonoid.powers (idealDef_40 I a))) := by
  rw [submonoid_of_ideal_lem]
  rfl

theorem eq_of_ideal_lem_43 {R : Type u} [CommRing R] (I : Ideal R) (a : ↥I)
    (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) :
    ∃ (n : ℕ) (r : R), z * ringHomDef_81 I a (a : R) ^ n = ringHomDef_81 I a r := by
  obtain ⟨k, hk⟩ := z.den_mem
  obtain ⟨s, hs, hnum⟩ := (poly_iff_of_ideal_lem I z.deg z.num).mp z.num_mem_deg
  have h_step_18944 : ((z.den : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial k ((a : R) ^ k) := by
    rw [← hk]
    simp [poly_eq_of_ideal_lem_2, Polynomial.monomial_pow]
  by_cases hik : z.deg = k
  · refine ⟨k, s, ?_⟩
    apply HomogeneousLocalization.val_injective
    have key : z.num * ((idealRingHomDef_13 I (a : R) : ↥(polySubmoduleLinearMapDef I 0)) : ↥(reesAlgebra I)) ^ k
        = z.den * ((idealRingHomDef_13 I s : ↥(polySubmoduleLinearMapDef I 0)) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      push_cast
      rw [hnum, h_step_18944, hik, poly_eq_of_ideal_lem_5, poly_eq_of_ideal_lem_5,
        ← Polynomial.C_pow, ← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial, mul_comm]
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, localization_submonoid_of_ideal_lem, localization_eq_of_submonoid_lem_2, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simpa using key⟩
  · refine ⟨0, 0, ?_⟩
    apply HomogeneousLocalization.val_injective
    have hak : (a : R) ^ k = 0 := by
      have h0 := (poly_coeff_iff_of_ideal_lem I z.deg z.den).mp z.den_mem_deg k (Ne.symm hik)
      rw [h_step_18944] at h0
      simpa using h0
    have h_step_31994 : (z.den : ↥(reesAlgebra I)) = 0 := by
      apply Subtype.ext
      rw [h_step_18944, hak]
      simp
    have h_step_42514 : (0 : ↥(reesAlgebra I)) ∈ Submonoid.powers (idealDef_40 I a) := ⟨k, hk.trans h_step_31994⟩
    simp only [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      z.eq_num_div_den, localization_submonoid_of_ideal_lem, localization_eq_of_submonoid_lem_2, Localization.mk_mul, mul_one]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨⟨0, h_step_42514⟩, by simp [h_step_31994]⟩

def schemeIdealRingHomDef_3 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ schemeIdealDef_5 I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (schemeIdealDef I b ''ᵁ ⊤)) :
    HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I b) →+* ↥Γ(W, V) :=
  ((schemeIdealDef_6 I b).hom ≫ h.appLE (schemeIdealDef I b ''ᵁ ⊤) V hV).hom

theorem of_scheme_ideal_lem_2 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ schemeIdealDef_5 I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (schemeIdealDef I b ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I b)) :
    schemeIdealRingHomDef_3 I h b V hV z =
      (h.appLE (schemeIdealDef I b ''ᵁ ⊤) V hV).hom ((schemeIdealDef_6 I b).hom.hom z) :=
  rfl

theorem of_scheme_ideal_lem {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ schemeIdealDef_5 I) (b : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (schemeIdealDef I b ''ᵁ ⊤)) (r : R) :
    schemeIdealRingHomDef_3 I h b V hV (ringHomDef_81 I b r) =
      schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) V r := by
  have key : CommRingCat.ofHom (ringHomDef_81 I b) ≫ ((schemeIdealDef_6 I b).hom ≫
        h.appLE (schemeIdealDef I b ''ᵁ ⊤) V hV)
      = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (h ≫ SchemePolyNs.schemeIdealRingHomDef I).appLE ⊤ V
          (le_top.trans (Scheme.Hom.preimage_top (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ge) := by
    rw [← Category.assoc, scheme_of_ideal_lem_2, Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun φ : CommRingCat.of R ⟶ Γ(W, V) => φ.hom r) key

theorem ideal_comap_of_scheme_lem {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ schemeIdealDef_5 I) (a : ↥I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ h ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤)) :
    ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal V =
      Ideal.span
        {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)} := by
  have hfac : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens)
      = RingHom.comp (schemeIdealRingHomDef_3 I h a (V : W.Opens) hV) (ringHomDef_81 I a) := by
    ext r
    exact (of_scheme_ideal_lem I h a (V : W.Opens) hV r).symm
  have h2 : Ideal.map (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens)) I
      = Ideal.span
          {schemeIdealRingHomDef_3 I h a (V : W.Opens) hV (ringHomDef_81 I a (a : R))} := by
    rw [hfac, ← Ideal.map_map, ideal_eq_lem_19 I a, Ideal.map_span, Set.image_singleton]
  rw [ideal_comap_eq_of_scheme_lem I (h ≫ SchemePolyNs.schemeIdealRingHomDef I) V, h2,
    of_scheme_ideal_lem I h a (V : W.Opens) hV (a : R)]

private theorem mem_of_ideal_lem_26 {B : Type u} [CommRing B] {s t : B}
    (hs : s ∈ nonZeroDivisors B)
    (hst : Ideal.span ({s} : Set B) = Ideal.span ({t} : Set B)) :
    t ∈ nonZeroDivisors B := by
  obtain ⟨hs1, aux_sym_4074⟩ := mem_nonZeroDivisors_iff.mp hs
  have h1 : t ∈ Ideal.span ({s} : Set B) := by
    rw [hst]; exact Ideal.mem_span_singleton_self t
  have h2 : s ∈ Ideal.span ({t} : Set B) := by
    rw [← hst]; exact Ideal.mem_span_singleton_self s
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨v, aux_sym_6589⟩ := Ideal.mem_span_singleton'.mp h2
  have h3 : v * (u * s) = s := by rw [hu, aux_sym_6589]
  have hss : s * (1 - v * u) = 0 := by linear_combination -h3
  have h4 : (1 : B) - v * u = 0 := hs1 _ hss
  have hvu : v * u = 1 := by linear_combination -h4
  have key : ∀ y : B, t * y = 0 → y = 0 := by
    intro y hy
    have h5 : s * (u * y) = 0 := by linear_combination hy + y * hu
    have aux_sym_10106 : u * y = 0 := hs1 _ h5
    linear_combination v * aux_sym_10106 - y * hvu
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun y hy => key y (by rw [mul_comm]; exact hy)⟩

private theorem ideal_eq_of_scheme_lem {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) {V V' : W.Opens} (hV : V' ≤ V) :
    Ideal.map (schemeRingHomDef_10 g V') I
      = Ideal.map (W.presheaf.map (homOfLE hV).op).hom (Ideal.map (schemeRingHomDef_10 g V) I) := by
  have e : (W.presheaf.map (homOfLE hV).op).hom.comp (schemeRingHomDef_10 g V) = schemeRingHomDef_10 g V' :=
    RingHom.ext fun x => (of_scheme_lem_516 g hV x).symm
  rw [Ideal.map_map, e]

private theorem mem_of_ideal_lem_6 {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(schemeIdealDef_5 I)) :
    ∃ c : ↥I, p ∈ (schemeIdealDef I c).opensRange := by
  have hcov : (⨆ c : ↥I, (schemeIdealDef I c).opensRange) = ⊤ := by
    simp only [of_ideal_lem_87]
    exact i_sup_eq_of_ideal_lem I
  have hp : p ∈ (⨆ c : ↥I, (schemeIdealDef I c).opensRange) := by
    rw [hcov]; trivial
  simpa using hp

private theorem mem_of_scheme_lem_29 {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r)
    ↥Γ(W, W.basicOpen r) hs

private theorem eq_of_ideal_lem_13 {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (mem_of_ideal_lem_8 I c) (mem_of_ideal_lem_8 I a)
      = idealDef_32 I c a := by
  apply HomogeneousLocalization.val_injective
  rw [of_ideal_lem_36]
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.val_mk, pow_one]

private theorem eq_of_ideal_lem_90 {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c)) :
    schemeIdealDef I c ⁻¹ᵁ
        ((schemeIdealDef_5 I).basicOpen ((schemeIdealDef_6 I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  have e : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c)))).Opens)
      ≤ schemeIdealDef I c ⁻¹ᵁ (schemeIdealDef I c ''ᵁ ⊤) := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have happ : (schemeIdealDef I c).appLE (schemeIdealDef I c ''ᵁ ⊤) ⊤ e
      = ((schemeIdealDef I c).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]
    rfl
  have hiso : (((schemeIdealDef I c).appIso ⊤).hom).hom ((schemeIdealDef_6 I c).hom.hom z)
      = (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c)))).inv.hom z := by
    rw [scheme_of_ideal_lem]
    exact congrArg
      (fun φ : Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c))), ⊤) ⟶
          Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c))), ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c)))).inv.hom z))
      ((schemeIdealDef I c).appIso ⊤).inv_hom_id
  have h2 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c)))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c)))).inv.hom z)
      = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c))) z
  have h1 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c)))).basicOpen
        (((schemeIdealDef I c).appLE (schemeIdealDef I c ''ᵁ ⊤) ⊤ e).hom
          ((schemeIdealDef_6 I c).hom.hom z))
      = ⊤ ⊓ schemeIdealDef I c ⁻¹ᵁ
          ((schemeIdealDef_5 I).basicOpen ((schemeIdealDef_6 I c).hom.hom z)) :=
    Scheme.basicOpen_appLE (schemeIdealDef I c) ⊤ (schemeIdealDef I c ''ᵁ ⊤) e
      ((schemeIdealDef_6 I c).hom.hom z)
  rw [happ, hiso, h2, top_inf_eq] at h1
  exact h1.symm

private theorem le_of_ideal_lem_20 {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (schemeIdealDef_5 I).basicOpen ((schemeIdealDef_6 I c).hom.hom (idealDef_32 I c a))
      ≤ (schemeIdealDef I a).opensRange := by
  have hpre : schemeIdealDef I c ⁻¹ᵁ (schemeIdealDef I a).opensRange
      = PrimeSpectrum.basicOpen (idealDef_32 I c a) := by
    rw [of_ideal_lem_87, of_ideal_lem_76, ← eq_of_ideal_lem_13 I c a]
    exact Proj.awayι_preimage_basicOpen (polySubmoduleLinearMapDef I) (mem_of_ideal_lem_8 I c) Nat.one_pos
      (mem_of_ideal_lem_8 I a) Nat.one_pos
  intro p hp
  have hsub : (schemeIdealDef_5 I).basicOpen ((schemeIdealDef_6 I c).hom.hom (idealDef_32 I c a))
      ≤ schemeIdealDef I c ''ᵁ ⊤ := Scheme.basicOpen_le _ _
  obtain ⟨q, -, hq⟩ := hsub hp
  rw [← hq] at hp
  have aux_sym_5010 : q ∈ schemeIdealDef I c ⁻¹ᵁ
      ((schemeIdealDef_5 I).basicOpen ((schemeIdealDef_6 I c).hom.hom (idealDef_32 I c a))) := hp
  rw [eq_of_ideal_lem_90, ← hpre] at aux_sym_5010
  rw [← hq]
  exact aux_sym_5010

private theorem eq_of_scheme_ideal_lem_3 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ schemeIdealDef_5 I) (c : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (schemeIdealDef I c ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I c)) :
    W.basicOpen (schemeIdealRingHomDef_3 I h c V hV z)
      = V ⊓ h ⁻¹ᵁ ((schemeIdealDef_5 I).basicOpen ((schemeIdealDef_6 I c).hom.hom z)) := by
  rw [of_scheme_ideal_lem_2]
  exact Scheme.basicOpen_appLE h V (schemeIdealDef I c ''ᵁ ⊤) hV
    ((schemeIdealDef_6 I c).hom.hom z)

private theorem mem_of_scheme_ideal_lem {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ schemeIdealDef_5 I) (c a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (schemeIdealDef I c ''ᵁ ⊤)) {w : ↥W}
    (hw : w ∈ W.basicOpen (schemeIdealRingHomDef_3 I h c V hV (idealDef_32 I c a))) :
    h.base w ∈ (schemeIdealDef I a).opensRange := by
  rw [eq_of_scheme_ideal_lem_3 I h c V hV (idealDef_32 I c a)] at hw
  have aux_sym_5848 : h.base w ∈
      (schemeIdealDef_5 I).basicOpen ((schemeIdealDef_6 I c).hom.hom (idealDef_32 I c a)) := hw.2
  exact le_of_ideal_lem_20 I c a aux_sym_5848

theorem mem_of_scheme_ideal_lem_3 {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ schemeIdealDef_5 I)
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)))
    (w : ↥W) (a : ↥I)
    (hex : ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
      ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal V =
        Ideal.span
          {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)}) :
    h.base w ∈ (schemeIdealDef I a).opensRange := by
  obtain ⟨V, hwV, h_step_52801⟩ := hex
  obtain ⟨c, hc⟩ := mem_of_ideal_lem_6 I (h.base w)
  obtain ⟨h_step_23148, g, h_step_34755, h_step_44039, h_step_27101⟩ := h_step_47782 w
  have h_step_46320 : w ∈ ((V : W.Opens) ⊓ h ⁻¹ᵁ (schemeIdealDef I c ''ᵁ ⊤) : W.Opens) := by
    refine ⟨hwV, ?_⟩
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hc
  obtain ⟨r, h_step_48368, hwr⟩ := h_step_23148.2.exists_basicOpen_le
    (⟨w, h_step_46320⟩ : ↥((V : W.Opens) ⊓ h ⁻¹ᵁ (schemeIdealDef I c ''ᵁ ⊤) : W.Opens)) h_step_34755
  have h_step_34998 : IsAffineOpen (W.basicOpen r) := h_step_23148.2.basicOpen r
  have h_step_29830 : W.basicOpen r ≤ (V : W.Opens) := le_trans h_step_48368 inf_le_left
  have hVc : W.basicOpen r ≤ h ⁻¹ᵁ (schemeIdealDef I c ''ᵁ ⊤) := le_trans h_step_48368 inf_le_right
  have hVU : W.basicOpen r ≤ (h_step_23148 : W.Opens) := W.basicOpen_le r
  have aux_sym_9959 : Ideal.map (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r)) I
      = Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r) (c : R)} := by
    have e1 := ideal_comap_eq_of_scheme_lem I (h ≫ SchemePolyNs.schemeIdealRingHomDef I)
      (⟨W.basicOpen r, h_step_34998⟩ : W.affineOpens)
    have e2 := ideal_comap_of_scheme_lem I h c
      (⟨W.basicOpen r, h_step_34998⟩ : W.affineOpens) hVc
    exact e1.symm.trans e2
  have h_step_28357 : Ideal.map (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r)) I
      = Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r) (a : R)} := by
    have e1 : Ideal.map (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens)) I
        = Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)} :=
      (ideal_comap_eq_of_scheme_lem I (h ≫ SchemePolyNs.schemeIdealRingHomDef I) V).symm.trans h_step_52801
    rw [ideal_eq_of_scheme_lem I (h ≫ SchemePolyNs.schemeIdealRingHomDef I) h_step_29830, e1, Ideal.map_span,
      Set.image_singleton, ← of_scheme_lem_516 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) h_step_29830 (a : R)]
  have aux_sym_6735 : Ideal.map (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r)) I
      = Ideal.span {(W.presheaf.map (homOfLE hVU).op).hom g} := by
    have e1 : Ideal.map (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (h_step_23148 : W.Opens)) I
        = Ideal.span {g} :=
      (ideal_comap_eq_of_scheme_lem I (h ≫ SchemePolyNs.schemeIdealRingHomDef I) h_step_23148).symm.trans h_step_27101
    rw [ideal_eq_of_scheme_lem I (h ≫ SchemePolyNs.schemeIdealRingHomDef I) hVU, e1, Ideal.map_span,
      Set.image_singleton]
  have h_step_51811 : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r) (c : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) :=
    mem_of_ideal_lem_26 (mem_of_scheme_lem_29 h_step_23148.2 r h_step_44039 hVU)
      (aux_sym_6735.symm.trans aux_sym_9959)
  have h_step_2030 : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r) (a : R)
      = schemeIdealRingHomDef_3 I h c (W.basicOpen r) hVc (idealDef_32 I c a) *
        schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r) (c : R) := by
    rw [← of_scheme_ideal_lem I h c (W.basicOpen r) hVc (a : R),
      ← of_scheme_ideal_lem I h c (W.basicOpen r) hVc (c : R), ← map_mul,
      eq_of_ideal_lem_59 I c a]
  have h_step_22292 : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r) (c : R)
      ∈ Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r) (a : R)} := by
    rw [← h_step_28357]
    exact Ideal.mem_map_of_mem _ c.2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h_step_22292
  have hnz := mem_nonZeroDivisors_iff.mp h_step_51811
  have h1 : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen r) (c : R) *
      (1 - d * schemeIdealRingHomDef_3 I h c (W.basicOpen r) hVc (idealDef_32 I c a)) = 0 := by
    linear_combination -hd + d * h_step_2030
  have h2 : (1 : ↥Γ(W, W.basicOpen r)) -
      d * schemeIdealRingHomDef_3 I h c (W.basicOpen r) hVc (idealDef_32 I c a) = 0 := hnz.1 _ h1
  have hunit : IsUnit (schemeIdealRingHomDef_3 I h c (W.basicOpen r) hVc (idealDef_32 I c a)) :=
    ⟨⟨schemeIdealRingHomDef_3 I h c (W.basicOpen r) hVc (idealDef_32 I c a), d,
      by linear_combination -h2, by linear_combination -h2⟩, rfl⟩
  have hmem : w ∈ W.basicOpen (schemeIdealRingHomDef_3 I h c (W.basicOpen r) hVc (idealDef_32 I c a)) := by
    rw [W.basicOpen_of_isUnit hunit]
    exact hwr
  exact mem_of_scheme_ideal_lem I h c a (W.basicOpen r) hVc hmem

private theorem ideal_comap_iff_of_scheme_lem {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ schemeIdealDef_5 I)
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)))
    (a : ↥I) (w : ↥W) :
    w ∈ h ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤) ↔
      ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
        ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal V =
          Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R)} := by
  constructor
  · intro hw
    have hw' : w ∈ ((h ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤) : W.Opens) : Set ↥W) := hw
    obtain ⟨v, aux_sym_6589, hwV, h_step_29619⟩ :=
      (W.isBasis_affineOpens).exists_subset_of_mem_open hw'
        (TopologicalSpace.Opens.isOpen (h ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤)))
    obtain ⟨V, h_step_31131, rfl⟩ := aux_sym_6589
    have hle : ((⟨V, h_step_31131⟩ : W.affineOpens) : W.Opens)
        ≤ h ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤) := SetLike.coe_subset_coe.mp h_step_29619
    exact ⟨⟨V, h_step_31131⟩, hwV, ideal_comap_of_scheme_lem I h a ⟨V, h_step_31131⟩ hle⟩
  · intro hex
    have hmem := mem_of_scheme_ideal_lem_3 I h h_step_47782 w a hex
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hmem

theorem eq_of_scheme_ideal_lem_10 {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ schemeIdealDef_5 I)
    (he : h₁ ≫ SchemePolyNs.schemeIdealRingHomDef I = h₂ ≫ SchemePolyNs.schemeIdealRingHomDef I)
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap (h₁ ≫ SchemePolyNs.schemeIdealRingHomDef I)))
    (a : ↥I) :
    h₁ ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤) = h₂ ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤) := by
  have h_step_38766 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap (h₂ ≫ SchemePolyNs.schemeIdealRingHomDef I)) := by
    rw [← he]
    exact h_step_47782
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro w
  have e1 := ideal_comap_iff_of_scheme_lem I h₁ h_step_47782 a w
  have e2 := ideal_comap_iff_of_scheme_lem I h₂ h_step_38766 a w
  rw [he] at e1
  exact e1.trans e2.symm

theorem le_of_scheme_ideal_lem {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (h : W ⟶ schemeIdealDef_5 I)
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)))
    (w : ↥W) :
    ∃ (a : ↥I) (V : W.affineOpens), w ∈ (V : W.Opens) ∧
      (V : W.Opens) ≤ h ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤) ∧
      schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (V : W.Opens) (a : R) ∈
        nonZeroDivisors ↥Γ(W, (V : W.Opens)) := by
  obtain ⟨a, ha⟩ := mem_of_ideal_lem_6 I (h.base w)
  have h_step_20855 : w ∈ h ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤) := by
    have h1 := ha
    rw [← Scheme.Hom.image_top_eq_opensRange (schemeIdealDef I a)] at h1
    exact h1
  obtain ⟨U, c, h_step_34755, h_step_51811, h_step_30888⟩ := h_step_47782 w
  have h_step_32797 : IsAffineOpen (U : W.Opens) := U.2
  obtain ⟨t, h_step_37723, hwt⟩ :=
    h_step_32797.exists_basicOpen_le (V := h ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤)) ⟨w, h_step_20855⟩ h_step_34755
  have h_step_6816 : w ∈ W.basicOpen t := hwt
  have : IsLocalization.Away t ↥Γ(W, W.basicOpen t) := h_step_32797.isLocalization_basicOpen t
  have hres : schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen t)
      = RingHom.comp (algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)))
          (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (U : W.Opens)) := by
    ext r
    exact of_scheme_lem_516 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen_le t) r
  have h_step_34839 : Ideal.map (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (U : W.Opens)) I
      = Ideal.span {c} := by
    rw [← ideal_comap_eq_of_scheme_lem I (h ≫ SchemePolyNs.schemeIdealRingHomDef I) U]
    exact h_step_30888
  have h_step_50201 : Ideal.map (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen t)) I
      = Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c} := by
    rw [hres, ← Ideal.map_map, h_step_34839, Ideal.map_span, Set.image_singleton]
  have e1 : ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal
        ⟨W.basicOpen t, h_step_32797.basicOpen t⟩
      = Ideal.map (schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen t)) I :=
    ideal_comap_eq_of_scheme_lem I (h ≫ SchemePolyNs.schemeIdealRingHomDef I) ⟨W.basicOpen t, h_step_32797.basicOpen t⟩
  have e2 : ((schemeSheafIdealDef_3 I).comap (h ≫ SchemePolyNs.schemeIdealRingHomDef I)).ideal
        ⟨W.basicOpen t, h_step_32797.basicOpen t⟩
      = Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen t) (a : R)} :=
    ideal_comap_of_scheme_lem I h a ⟨W.basicOpen t, h_step_32797.basicOpen t⟩ h_step_37723
  have h_step_26873 : Ideal.span {algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c}
      = Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen t) (a : R)} :=
    h_step_50201.symm.trans (e1.symm.trans e2)
  have h_step_8116 : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ Ideal.span {schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen t) (a : R)} := by
    rw [← h_step_26873]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h_step_8116
  have h_step_28317 : algebraMap (↥Γ(W, (U : W.Opens))) (↥Γ(W, W.basicOpen t)) c
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) :=
    IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers t)
      ↥Γ(W, W.basicOpen t) h_step_51811
  have h_step_27664 : d * schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) (W.basicOpen t) (a : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen t) := by
    rw [hd]
    exact h_step_28317
  exact ⟨a, ⟨W.basicOpen t, h_step_32797.basicOpen t⟩, h_step_6816, h_step_37723,
    (mul_mem_nonZeroDivisors.mp h_step_27664).2⟩

private theorem eq_of_scheme_ideal_lem_2 {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ schemeIdealDef_5 I) (a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (polySubmoduleLinearMapDef I) (idealDef_40 I a)) (n : ℕ) (r : R)
    (hnr : z * ringHomDef_81 I a (a : R) ^ n = ringHomDef_81 I a r) :
    schemeIdealRingHomDef_3 I h a V hV z * schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) V (a : R) ^ n
      = schemeRingHomDef_10 (h ≫ SchemePolyNs.schemeIdealRingHomDef I) V r := by
  have aux_sym_5406 : schemeIdealRingHomDef_3 I h a V hV (ringHomDef_81 I a (a : R) ^ n)
      = schemeIdealRingHomDef_3 I h a V hV (ringHomDef_81 I a (a : R)) ^ n :=
    map_pow (schemeIdealRingHomDef_3 I h a V hV) (ringHomDef_81 I a (a : R)) n
  have h0 : schemeIdealRingHomDef_3 I h a V hV (z * ringHomDef_81 I a (a : R) ^ n)
      = schemeIdealRingHomDef_3 I h a V hV (ringHomDef_81 I a r) := by rw [hnr]
  rw [map_mul, aux_sym_5406, of_scheme_ideal_lem, of_scheme_ideal_lem] at h0
  exact h0

private def schemeDef_129 {W : Scheme.{u}} (aux_sym_1378 : ↥W → W.Opens)
    (h_step_24819 : ∀ w : ↥W, IsAffineOpen (aux_sym_1378 w)) (hmem : ∀ w : ↥W, w ∈ aux_sym_1378 w) : W.OpenCover :=
  Scheme.Cover.mkOfCovers ↥W (fun w => Spec Γ(W, aux_sym_1378 w)) (fun w => (h_step_24819 w).fromSpec)
    (fun x => by
      have hx : x ∈ Set.range ((h_step_24819 x).fromSpec).base := by
        rw [(h_step_24819 x).range_fromSpec]
        exact hmem x
      obtain ⟨y, hy⟩ := hx
      exact ⟨x, y, hy⟩)
    (fun w => inferInstance)

private theorem eq_of_scheme_ideal_lem_11 {R : Type u} [CommRing R] {I : Ideal R}
    {W : Scheme.{u}} (h₁ h₂ : W ⟶ schemeIdealDef_5 I)
    (he : h₁ ≫ SchemePolyNs.schemeIdealRingHomDef I = h₂ ≫ SchemePolyNs.schemeIdealRingHomDef I)
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap (h₁ ≫ SchemePolyNs.schemeIdealRingHomDef I)))
    (a : ↥I) (V : W.Opens) (h_step_24819 : IsAffineOpen V)
    (hle : V ≤ h₁ ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤))
    (hnzd : schemeRingHomDef_10 (h₁ ≫ SchemePolyNs.schemeIdealRingHomDef I) V (a : R) ∈
      nonZeroDivisors ↥Γ(W, V)) :
    h_step_24819.fromSpec ≫ h₁ = h_step_24819.fromSpec ≫ h₂ := by
  have hle₂ : V ≤ h₂ ⁻¹ᵁ (schemeIdealDef I a ''ᵁ ⊤) := by
    rw [← eq_of_scheme_ideal_lem_10 h₁ h₂ he h_step_47782 a]
    exact hle
  have h_step_6097 : IsAffineOpen (schemeIdealDef I a ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion (schemeIdealDef I a)
  have hcp : schemeIdealRingHomDef_3 I h₁ a V hle = schemeIdealRingHomDef_3 I h₂ a V hle₂ := by
    refine RingHom.ext fun z => ?_
    obtain ⟨n, r, hnr⟩ := eq_of_ideal_lem_43 I a z
    have aux_sym_5336 := eq_of_scheme_ideal_lem_2 I h₁ a V hle z n r hnr
    have aux_sym_5555 := eq_of_scheme_ideal_lem_2 I h₂ a V hle₂ z n r hnr
    rw [← he] at aux_sym_5555
    exact (mul_cancel_right_mem_nonZeroDivisors (pow_mem hnzd n)).mp (aux_sym_5336.trans aux_sym_5555.symm)
  have h_step_30233 : (schemeIdealDef_6 I a).hom ≫ h₁.appLE (schemeIdealDef I a ''ᵁ ⊤) V hle
      = (schemeIdealDef_6 I a).hom ≫ h₂.appLE (schemeIdealDef I a ''ᵁ ⊤) V hle₂ :=
    CommRingCat.hom_ext hcp
  have happ : h₁.appLE (schemeIdealDef I a ''ᵁ ⊤) V hle
      = h₂.appLE (schemeIdealDef I a ''ᵁ ⊤) V hle₂ := by
    calc h₁.appLE (schemeIdealDef I a ''ᵁ ⊤) V hle
        = (schemeIdealDef_6 I a).inv ≫ (schemeIdealDef_6 I a).hom ≫
            h₁.appLE (schemeIdealDef I a ''ᵁ ⊤) V hle := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (schemeIdealDef_6 I a).inv ≫ (schemeIdealDef_6 I a).hom ≫
            h₂.appLE (schemeIdealDef I a ''ᵁ ⊤) V hle₂ := by rw [h_step_30233]
      _ = h₂.appLE (schemeIdealDef I a ''ᵁ ⊤) V hle₂ := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have E₁ := IsAffineOpen.SpecMap_appLE_fromSpec h₁ h_step_6097 h_step_24819 hle
  have E₂ := IsAffineOpen.SpecMap_appLE_fromSpec h₂ h_step_6097 h_step_24819 hle₂
  rw [← E₁, ← E₂, happ]

theorem eq_of_scheme_ideal_lem {R : Type u} [CommRing R] {I : Ideal R} {W : Scheme.{u}}
    (h₁ h₂ : W ⟶ schemeIdealDef_5 I)
    (he : h₁ ≫ SchemePolyNs.schemeIdealRingHomDef I = h₂ ≫ SchemePolyNs.schemeIdealRingHomDef I)
    (h_step_47782 : AuxNs5008 ((schemeSheafIdealDef_3 I).comap (h₁ ≫ SchemePolyNs.schemeIdealRingHomDef I))) :
    h₁ = h₂ := by
  classical
  choose aux_sym_1895 aux_sym_1378 hmem hle hnzd using le_of_scheme_ideal_lem I h₁ h_step_47782
  refine (schemeDef_129 (fun w => (aux_sym_1378 w : W.Opens)) (fun w => (aux_sym_1378 w).2) hmem).hom_ext
    h₁ h₂ fun w => ?_
  exact eq_of_scheme_ideal_lem_11 h₁ h₂ he h_step_47782 (aux_sym_1895 w) ((aux_sym_1378 w : W.Opens)) (aux_sym_1378 w).2
    (hle w) (hnzd w)

end AuxNs6572
