import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.MatrixLinear.SchemesCurvesNs936IdealMem226

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

universe u v

section Ring

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

def polyDef_128 (φ : R →+* S) (s : S) : Polynomial R →+* Localization.Away s :=
  Polynomial.eval₂RingHom
    (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
    (Localization.Away.invSelf s)

theorem poly_eq_lem_178 (φ : R →+* S) (s : S) (n : ℕ) (r : R) :
    polyDef_128 φ s (Polynomial.monomial n r) =
      algebraMap S (Localization.Away s) (φ r) * Localization.Away.invSelf s ^ n := by
  simp [polyDef_128]

theorem schemes_curves_eq_of_ideal_lem_66 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ∃ c : S, φ r = c * s ^ n := by
  have hmem : φ r ∈ Ideal.span {s ^ n} := by
    have h1 : φ r ∈ Ideal.map φ (I ^ n) := Ideal.mem_map_of_mem φ hr
    rwa [Ideal.map_pow, hI, Ideal.span_singleton_pow] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨c, by rw [hc, mul_comm]⟩

private theorem schemes_curves_eq_lem_294 {T : Type v} [CommRing T] (t : T) :
    algebraMap T (Localization.Away t) t * Localization.Away.invSelf t = 1 := by
  have h : Localization.Away.invSelf t
      = Localization.mk 1 ⟨t, Submonoid.mem_powers t⟩ := rfl
  rw [h, Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec, map_one]

theorem poly_eq_of_ideal_lem_8 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (p : ↥(reesAlgebra I)) :
    ∃ c : S, algebraMap S (Localization.Away s) c = polyDef_128 φ s (p : Polynomial R) := by
  have hmem : ∀ i : ℕ, (p : Polynomial R).coeff i ∈ I ^ i := by
    have hp := p.2
    rw [mem_reesAlgebra_iff] at hp
    exact hp
  have key : ∀ i : ℕ, ∃ c : S, φ ((p : Polynomial R).coeff i) = c * s ^ i := fun i =>
    schemes_curves_eq_of_ideal_lem_66 I φ s hI i ((p : Polynomial R).coeff i) (hmem i)
  choose c hc using key
  refine ⟨∑ i ∈ Finset.range ((p : Polynomial R).natDegree + 1), c i, ?_⟩
  have h_step_hyp_38680 : polyDef_128 φ s (p : Polynomial R) =
      Polynomial.eval₂
        (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
        (Localization.Away.invSelf s) (p : Polynomial R) := rfl
  rw [map_sum, h_step_hyp_38680, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, hc i, map_mul, map_pow, mul_assoc, ← mul_pow,
    schemes_curves_eq_lem_294 s, one_pow, mul_one]

def idealDef_262 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (_hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) : S :=
  (poly_eq_of_ideal_lem_8 I φ s hI p).choose

theorem poly_eq_of_ideal_lem_12 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    algebraMap S (Localization.Away s) (idealDef_262 I φ s hI hs p) =
      polyDef_128 φ s (p : Polynomial R) :=
  (poly_eq_of_ideal_lem_8 I φ s hI p).choose_spec

private theorem schemes_curves_eq_of_ideal_lem_420 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    idealDef_262 I φ s hI hs 1 = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [poly_eq_of_ideal_lem_12 I φ s hI hs 1]
  simp

private theorem schemes_curves_eq_of_ideal_lem_232 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    idealDef_262 I φ s hI hs (p * q) = idealDef_262 I φ s hI hs p * idealDef_262 I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p * q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) * (q : Polynomial R) := rfl
  rw [map_mul, poly_eq_of_ideal_lem_12, poly_eq_of_ideal_lem_12, poly_eq_of_ideal_lem_12, hcoe, map_mul]

private theorem schemes_curves_eq_zero_of_ideal_lem (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    idealDef_262 I φ s hI hs 0 = 0 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [poly_eq_of_ideal_lem_12 I φ s hI hs 0]
  simp

private theorem schemes_curves_eq_of_ideal_lem_518 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    idealDef_262 I φ s hI hs (p + q) = idealDef_262 I φ s hI hs p + idealDef_262 I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p + q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) + (q : Polynomial R) := rfl
  rw [map_add, poly_eq_of_ideal_lem_12, poly_eq_of_ideal_lem_12, poly_eq_of_ideal_lem_12, hcoe, map_add]

def idealDef_176 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    ↥(reesAlgebra I) →+* S where
  toFun := idealDef_262 I φ s hI hs
  map_one' := schemes_curves_eq_of_ideal_lem_420 I φ s hI hs
  map_mul' := schemes_curves_eq_of_ideal_lem_232 I φ s hI hs
  map_zero' := schemes_curves_eq_zero_of_ideal_lem I φ s hI hs
  map_add' := schemes_curves_eq_of_ideal_lem_518 I φ s hI hs

theorem schemes_curves_eq_of_ideal_lem_522 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    idealDef_176 I φ s hI hs p = idealDef_262 I φ s hI hs p := rfl

theorem schemes_curves_eq_of_ideal_lem_484 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) (r : R) :
    idealDef_176 I φ s hI hs (algebraMap R ↥(reesAlgebra I) r) = φ r := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [schemes_curves_eq_of_ideal_lem_522, poly_eq_of_ideal_lem_12 I φ s hI hs]
  have hcoe : ((algebraMap R ↥(reesAlgebra I) r : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.C r := rfl
  rw [hcoe]
  simp [polyDef_128]

theorem schemes_curves_eq_of_ideal_lem_312 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (b : R) (hb : b ∈ I) (hbs : φ b = s) :
    idealDef_176 I φ s hI hs (polyIdealIdealDef_2 I b hb) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [schemes_curves_eq_of_ideal_lem_522, poly_eq_of_ideal_lem_12 I φ s hI hs, map_one, poly_eq_of_ideal_lem_14,
    poly_eq_lem_178, hbs, pow_one]
  exact schemes_curves_eq_lem_294 s

theorem schemes_curves_eq_of_ideal_lem_8 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (a : ↥I) (ha : φ (a : R) = s) :
    idealDef_176 I φ s hI hs (polyIdealIdealDef I a) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [schemes_curves_eq_of_ideal_lem_522, poly_eq_of_ideal_lem_12 I φ s hI hs, poly_eq_of_ideal_lem_4, poly_eq_lem_178, ha,
    pow_one, schemes_curves_eq_lem_294,
    map_one (algebraMap S (Localization.Away s))]

end Ring

section Scheme

variable {R : Type u} [CommRing R]

def schemeSchemeDef_34 {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) : R →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom

theorem scheme_eq_lem_98 {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) :
    schemeSchemeDef_34 g = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom := rfl

private def idealDef_130 {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J) :
    HomogeneousLocalization.Away (polySubmoduleIdealDef J) (polyIdealIdealDef J a) →+*
      Localization.Away (polyIdealIdealDef J a) where
  toFun := HomogeneousLocalization.val
  map_one' := by simp
  map_mul' := fun p q => by simp
  map_zero' := by simp
  map_add' := fun p q => by simp

private theorem schemes_curves_eq_of_ideal_lem_342 {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J)
    (p : HomogeneousLocalization.Away (polySubmoduleIdealDef J) (polyIdealIdealDef J a)) :
    idealDef_130 J a p = HomogeneousLocalization.val p := rfl

private theorem schemes_curves_prop_of_ideal_lem_224 {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    ∀ y : Submonoid.powers (polyIdealIdealDef J a),
      IsUnit (idealDef_176 J φ (φ (a : B)) hgen hnzd (y : ↥(reesAlgebra J))) := by
  intro y
  obtain ⟨n, hn⟩ := y.2
  have hy : (y : ↥(reesAlgebra J)) = polyIdealIdealDef J a ^ n := hn.symm
  rw [hy, map_pow, schemes_curves_eq_of_ideal_lem_8 J φ (φ (a : B)) hgen hnzd a rfl, one_pow]
  exact isUnit_one

private def idealDef_230 {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    HomogeneousLocalization.Away (polySubmoduleIdealDef J) (polyIdealIdealDef J a) →+* T :=
  RingHom.comp
    (IsLocalization.lift (S := Localization.Away (polyIdealIdealDef J a))
      (g := idealDef_176 J φ (φ (a : B)) hgen hnzd) (schemes_curves_prop_of_ideal_lem_224 J φ a hgen hnzd))
    (idealDef_130 J a)

private theorem schemes_curves_eq_of_ideal_lem_44 {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) (r : B) :
    idealDef_230 J φ a hgen hnzd (idealDef_158 J a r) = φ r := by
  have hcoe : ((algebraMap B ↥(reesAlgebra J) r : ↥(reesAlgebra J)) : Polynomial B)
      = Polynomial.C r := rfl
  have h1 : ((idealBijIdealDef J r : ↥(polySubmoduleIdealDef J 0)) : ↥(reesAlgebra J))
      = algebraMap B ↥(reesAlgebra J) r := by
    apply Subtype.ext
    rw [poly_eq_of_ideal_lem_10, hcoe]
  have hz : HomogeneousLocalization.val
        (HomogeneousLocalization.fromZeroRingHom (polySubmoduleIdealDef J)
          (Submonoid.powers (polyIdealIdealDef J a)) (idealBijIdealDef J r))
      = Localization.mk ((idealBijIdealDef J r : ↥(polySubmoduleIdealDef J 0)) : ↥(reesAlgebra J)) 1 := rfl
  have zmodDef_48 : HomogeneousLocalization.val (idealDef_158 J a r)
      = algebraMap ↥(reesAlgebra J) (Localization.Away (polyIdealIdealDef J a))
          (algebraMap B ↥(reesAlgebra J) r) := by
    rw [schemes_curves_eq_of_ideal_lem_404, hz, h1, Localization.mk_one_eq_algebraMap]
  unfold idealDef_230
  rw [RingHom.comp_apply, schemes_curves_eq_of_ideal_lem_342, zmodDef_48, IsLocalization.lift_eq,
    schemes_curves_eq_of_ideal_lem_484]

theorem schemes_curves_subset_of_ideal_scheme_lem_10 (I : Ideal R) {W : Scheme.{u}} [IsAffine W]
    (g : W ⟶ Spec (CommRingCat.of R)) (a : ↥I)
    (hgen : Ideal.map (schemeSchemeDef_34 g) I = Ideal.span {schemeSchemeDef_34 g (a : R)})
    (hnzd : schemeSchemeDef_34 g (a : R) ∈ nonZeroDivisors Γ(W, ⊤)) :
    ∃ h : W ⟶ idealSchemeIdealDef_6 I,
      h ≫ SchemesCurvesNs310.idealDef_60 I = g ∧
        Set.range h.base ⊆ Set.range (idealDef_34 I a).base := by
  refine ⟨W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (idealDef_230 I (schemeSchemeDef_34 g) a hgen hnzd)) ≫
        idealDef_34 I a, ?_, ?_⟩
  · have h2 : idealDef_34 I a ≫ SchemesCurvesNs310.idealDef_60 I
        = Spec.map (CommRingCat.ofHom (idealDef_158 I a)) := by
      rw [schemes_curves_eq_of_ideal_lem_82, schemes_curves_eq_of_ideal_lem_300]
    have h3 : CommRingCat.ofHom (idealDef_158 I a) ≫
          CommRingCat.ofHom (idealDef_230 I (schemeSchemeDef_34 g) a hgen hnzd)
        = CommRingCat.ofHom (schemeSchemeDef_34 g) := by
      rw [← CommRingCat.ofHom_comp]
      exact congrArg CommRingCat.ofHom
        (RingHom.ext fun r => schemes_curves_eq_of_ideal_lem_44 I (schemeSchemeDef_34 g) a hgen hnzd r)
    have nat : W.toSpecΓ ≫ Spec.map g.appTop = g ≫ (Spec (CommRingCat.of R)).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality]
    have det_eq_lem_342 : (Spec (CommRingCat.of R)).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = 𝟙 (Spec (CommRingCat.of R)) := by
      simp
    rw [Category.assoc, Category.assoc, h2, ← Spec.map_comp, h3, scheme_eq_lem_98,
      CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc, nat, Category.assoc, det_eq_lem_342,
      Category.comp_id]
  · rintro x ⟨w, rfl⟩
    exact ⟨(W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (idealDef_230 I (schemeSchemeDef_34 g) a hgen hnzd))).base w,
      by simp⟩

end Scheme

end SchemesCurvesNs936
