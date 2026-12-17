import Mathlib
import Reductions.Scheme.SchemePolyIdeal
import Reductions.Polynomial.PolySubmoduleLinearMapMem

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

universe u v

section Ring

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

def polyLocalizationRingHomDef_2 (φ : R →+* S) (s : S) : Polynomial R →+* Localization.Away s :=
  Polynomial.eval₂RingHom
    (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
    (Localization.Away.invSelf s)

theorem poly_localization_of_ring_hom_lem (φ : R →+* S) (s : S) (n : ℕ) (r : R) :
    polyLocalizationRingHomDef_2 φ s (Polynomial.monomial n r) =
      algebraMap S (Localization.Away s) (φ r) * Localization.Away.invSelf s ^ n := by
  simp [polyLocalizationRingHomDef_2]

theorem eq_of_ideal_ring_hom_lem_3 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ∃ c : S, φ r = c * s ^ n := by
  have hmem : φ r ∈ Ideal.span {s ^ n} := by
    have h1 : φ r ∈ Ideal.map φ (I ^ n) := Ideal.mem_map_of_mem φ hr
    rwa [Ideal.map_pow, hI, Ideal.span_singleton_pow] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨c, by rw [hc, mul_comm]⟩

private theorem localization_alg_hom_eq_lem {T : Type v} [CommRing T] (t : T) :
    algebraMap T (Localization.Away t) t * Localization.Away.invSelf t = 1 := by
  have h : Localization.Away.invSelf t
      = Localization.mk 1 ⟨t, Submonoid.mem_powers t⟩ := rfl
  rw [h, Localization.mk_eq_mk', mul_comm, IsLocalization.mk'_spec, map_one]

theorem poly_localization_eq_of_ideal_lem (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (p : ↥(reesAlgebra I)) :
    ∃ c : S, algebraMap S (Localization.Away s) c = polyLocalizationRingHomDef_2 φ s (p : Polynomial R) := by
  have hmem : ∀ i : ℕ, (p : Polynomial R).coeff i ∈ I ^ i := by
    have hp := p.2
    rw [mem_reesAlgebra_iff] at hp
    exact hp
  have key : ∀ i : ℕ, ∃ c : S, φ ((p : Polynomial R).coeff i) = c * s ^ i := fun i =>
    eq_of_ideal_ring_hom_lem_3 I φ s hI i ((p : Polynomial R).coeff i) (hmem i)
  choose c hc using key
  refine ⟨∑ i ∈ Finset.range ((p : Polynomial R).natDegree + 1), c i, ?_⟩
  have h_step_34158 : polyLocalizationRingHomDef_2 φ s (p : Polynomial R) =
      Polynomial.eval₂
        (((algebraMap S (Localization.Away s)) : S →+* Localization.Away s).comp φ)
        (Localization.Away.invSelf s) (p : Polynomial R) := rfl
  rw [map_sum, h_step_34158, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.comp_apply, hc i, map_mul, map_pow, mul_assoc, ← mul_pow,
    localization_alg_hom_eq_lem s, one_pow, mul_one]

def idealRingHomDef_17 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (_hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) : S :=
  (poly_localization_eq_of_ideal_lem I φ s hI p).choose

theorem poly_localization_of_ideal_lem (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    algebraMap S (Localization.Away s) (idealRingHomDef_17 I φ s hI hs p) =
      polyLocalizationRingHomDef_2 φ s (p : Polynomial R) :=
  (poly_localization_eq_of_ideal_lem I φ s hI p).choose_spec

private theorem eq_of_ideal_ring_hom_lem_19 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    idealRingHomDef_17 I φ s hI hs 1 = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [poly_localization_of_ideal_lem I φ s hI hs 1]
  simp

private theorem eq_of_ideal_ring_hom_lem_10 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    idealRingHomDef_17 I φ s hI hs (p * q) = idealRingHomDef_17 I φ s hI hs p * idealRingHomDef_17 I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p * q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) * (q : Polynomial R) := rfl
  rw [map_mul, poly_localization_of_ideal_lem, poly_localization_of_ideal_lem, poly_localization_of_ideal_lem, hcoe, map_mul]

private theorem eq_zero_of_ideal_ring_hom_lem (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    idealRingHomDef_17 I φ s hI hs 0 = 0 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [poly_localization_of_ideal_lem I φ s hI hs 0]
  simp

private theorem eq_of_ideal_ring_hom_lem_21 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p q : ↥(reesAlgebra I)) :
    idealRingHomDef_17 I φ s hI hs (p + q) = idealRingHomDef_17 I φ s hI hs p + idealRingHomDef_17 I φ s hI hs q := by
  have hM : Submonoid.powers s ≤ nonZeroDivisors S := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact pow_mem hs n
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (S := Localization.Away s) (M := Submonoid.powers s) hM
  apply hinj
  have hcoe : ((p + q : ↥(reesAlgebra I)) : Polynomial R)
      = (p : Polynomial R) + (q : Polynomial R) := rfl
  rw [map_add, poly_localization_of_ideal_lem, poly_localization_of_ideal_lem, poly_localization_of_ideal_lem, hcoe, map_add]

def idealRingHomDef_12 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) :
    ↥(reesAlgebra I) →+* S where
  toFun := idealRingHomDef_17 I φ s hI hs
  map_one' := eq_of_ideal_ring_hom_lem_19 I φ s hI hs
  map_mul' := eq_of_ideal_ring_hom_lem_10 I φ s hI hs
  map_zero' := eq_zero_of_ideal_ring_hom_lem I φ s hI hs
  map_add' := eq_of_ideal_ring_hom_lem_21 I φ s hI hs

theorem eq_of_ideal_ring_hom_lem_22 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (p : ↥(reesAlgebra I)) :
    idealRingHomDef_12 I φ s hI hs p = idealRingHomDef_17 I φ s hI hs p := rfl

theorem alg_hom_eq_of_ideal_ring_hom_lem (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S) (r : R) :
    idealRingHomDef_12 I φ s hI hs (algebraMap R ↥(reesAlgebra I) r) = φ r := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [eq_of_ideal_ring_hom_lem_22, poly_localization_of_ideal_lem I φ s hI hs]
  have hcoe : ((algebraMap R ↥(reesAlgebra I) r : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.C r := rfl
  rw [hcoe]
  simp [polyLocalizationRingHomDef_2]

theorem eq_of_ideal_ring_hom_lem_17 (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (b : R) (hb : b ∈ I) (hbs : φ b = s) :
    idealRingHomDef_12 I φ s hI hs (idealDef_61 I b hb) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [eq_of_ideal_ring_hom_lem_22, poly_localization_of_ideal_lem I φ s hI hs, map_one, poly_eq_of_ideal_lem_6,
    poly_localization_of_ring_hom_lem, hbs, pow_one]
  exact localization_alg_hom_eq_lem s

theorem eq_of_ideal_ring_hom_lem (I : Ideal R) (φ : R →+* S) (s : S)
    (hI : Ideal.map φ I = Ideal.span {s}) (hs : s ∈ nonZeroDivisors S)
    (a : ↥I) (ha : φ (a : R) = s) :
    idealRingHomDef_12 I φ s hI hs (idealDef_40 I a) = 1 := by
  have hinj : Function.Injective (algebraMap S (Localization.Away s)) :=
    IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
  apply hinj
  rw [eq_of_ideal_ring_hom_lem_22, poly_localization_of_ideal_lem I φ s hI hs, poly_eq_of_ideal_lem_2, poly_localization_of_ring_hom_lem, ha,
    pow_one, localization_alg_hom_eq_lem,
    map_one (algebraMap S (Localization.Away s))]

end Ring

section Scheme

variable {R : Type u} [CommRing R]

def schemeRingHomDef_19 {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) : R →+* Γ(W, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom

theorem scheme_eq_lem_21 {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) :
    schemeRingHomDef_19 g = ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ g.appTop).hom := rfl

private def idealLocalizationRingHomDef_2 {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J) :
    HomogeneousLocalization.Away (polySubmoduleLinearMapDef J) (idealDef_40 J a) →+*
      Localization.Away (idealDef_40 J a) where
  toFun := HomogeneousLocalization.val
  map_one' := by simp
  map_mul' := fun p q => by simp
  map_zero' := by simp
  map_add' := fun p q => by simp

private theorem eq_of_ideal_lem_69 {B : Type u} [CommRing B] (J : Ideal B) (a : ↥J)
    (p : HomogeneousLocalization.Away (polySubmoduleLinearMapDef J) (idealDef_40 J a)) :
    idealLocalizationRingHomDef_2 J a p = HomogeneousLocalization.val p := rfl

private theorem submonoid_of_ideal_ring_hom_lem {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    ∀ y : Submonoid.powers (idealDef_40 J a),
      IsUnit (idealRingHomDef_12 J φ (φ (a : B)) hgen hnzd (y : ↥(reesAlgebra J))) := by
  intro y
  obtain ⟨n, hn⟩ := y.2
  have hy : (y : ↥(reesAlgebra J)) = idealDef_40 J a ^ n := hn.symm
  rw [hy, map_pow, eq_of_ideal_ring_hom_lem J φ (φ (a : B)) hgen hnzd a rfl, one_pow]
  exact isUnit_one

private def auxDef_10133 {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) :
    HomogeneousLocalization.Away (polySubmoduleLinearMapDef J) (idealDef_40 J a) →+* T :=
  RingHom.comp
    (IsLocalization.lift (S := Localization.Away (idealDef_40 J a))
      (g := idealRingHomDef_12 J φ (φ (a : B)) hgen hnzd) (submonoid_of_ideal_ring_hom_lem J φ a hgen hnzd))
    (idealLocalizationRingHomDef_2 J a)

private theorem aux_eq_lem_2203 {B : Type u} [CommRing B] (J : Ideal B)
    {T : Type v} [CommRing T] (φ : B →+* T) (a : ↥J)
    (hgen : Ideal.map φ J = Ideal.span {φ (a : B)})
    (hnzd : φ (a : B) ∈ nonZeroDivisors T) (r : B) :
    auxDef_10133 J φ a hgen hnzd (ringHomDef_81 J a r) = φ r := by
  have hcoe : ((algebraMap B ↥(reesAlgebra J) r : ↥(reesAlgebra J)) : Polynomial B)
      = Polynomial.C r := rfl
  have h1 : ((idealRingHomDef_13 J r : ↥(polySubmoduleLinearMapDef J 0)) : ↥(reesAlgebra J))
      = algebraMap B ↥(reesAlgebra J) r := by
    apply Subtype.ext
    rw [poly_eq_of_ideal_lem_5, hcoe]
  have hz : HomogeneousLocalization.val
        (HomogeneousLocalization.fromZeroRingHom (polySubmoduleLinearMapDef J)
          (Submonoid.powers (idealDef_40 J a)) (idealRingHomDef_13 J r))
      = Localization.mk ((idealRingHomDef_13 J r : ↥(polySubmoduleLinearMapDef J 0)) : ↥(reesAlgebra J)) 1 := rfl
  have aux_sym_1515 : HomogeneousLocalization.val (ringHomDef_81 J a r)
      = algebraMap ↥(reesAlgebra J) (Localization.Away (idealDef_40 J a))
          (algebraMap B ↥(reesAlgebra J) r) := by
    rw [submonoid_of_ideal_lem, hz, h1, Localization.mk_one_eq_algebraMap]
  unfold auxDef_10133
  rw [RingHom.comp_apply, eq_of_ideal_lem_69, aux_sym_1515, IsLocalization.lift_eq,
    alg_hom_eq_of_ideal_ring_hom_lem]

theorem eq_of_scheme_ideal_lem_4 (I : Ideal R) {W : Scheme.{u}} [IsAffine W]
    (g : W ⟶ Spec (CommRingCat.of R)) (a : ↥I)
    (hgen : Ideal.map (schemeRingHomDef_19 g) I = Ideal.span {schemeRingHomDef_19 g (a : R)})
    (hnzd : schemeRingHomDef_19 g (a : R) ∈ nonZeroDivisors Γ(W, ⊤)) :
    ∃ h : W ⟶ schemeIdealDef_5 I,
      h ≫ SchemePolyNs.schemeIdealRingHomDef I = g ∧
        Set.range h.base ⊆ Set.range (schemeIdealDef I a).base := by
  refine ⟨W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (auxDef_10133 I (schemeRingHomDef_19 g) a hgen hnzd)) ≫
        schemeIdealDef I a, ?_, ?_⟩
  · have h2 : schemeIdealDef I a ≫ SchemePolyNs.schemeIdealRingHomDef I
        = Spec.map (CommRingCat.ofHom (ringHomDef_81 I a)) := by
      rw [scheme_alg_hom_of_ideal_lem, alg_hom_of_ideal_lem_3]
    have h3 : CommRingCat.ofHom (ringHomDef_81 I a) ≫
          CommRingCat.ofHom (auxDef_10133 I (schemeRingHomDef_19 g) a hgen hnzd)
        = CommRingCat.ofHom (schemeRingHomDef_19 g) := by
      rw [← CommRingCat.ofHom_comp]
      exact congrArg CommRingCat.ofHom
        (RingHom.ext fun r => aux_eq_lem_2203 I (schemeRingHomDef_19 g) a hgen hnzd r)
    have nat : W.toSpecΓ ≫ Spec.map g.appTop = g ≫ (Spec (CommRingCat.of R)).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality]
    have aux_sym_9805 : (Spec (CommRingCat.of R)).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv = 𝟙 (Spec (CommRingCat.of R)) := by
      simp
    rw [Category.assoc, Category.assoc, h2, ← Spec.map_comp, h3, scheme_eq_lem_21,
      CommRingCat.ofHom_hom, Spec.map_comp, ← Category.assoc, nat, Category.assoc, aux_sym_9805,
      Category.comp_id]
  · rintro x ⟨w, rfl⟩
    exact ⟨(W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom (auxDef_10133 I (schemeRingHomDef_19 g) a hgen hnzd))).base w,
      by simp⟩

end Scheme

end AuxNs6572
