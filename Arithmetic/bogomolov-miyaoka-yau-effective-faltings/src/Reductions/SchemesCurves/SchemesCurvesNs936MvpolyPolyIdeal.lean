import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936PolyEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936RingPoly128
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme64
import Reductions.MatrixLinear.SchemesCurvesNs936IdealMem226

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

universe u v

def mvpolyPolyIdealDef_54 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ))

theorem mvpoly_poly_ideal_eq_lem_64 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) :
    mvpolyPolyIdealDef_54 R S = Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) := rfl

theorem mvpoly_poly_mem_lem_166 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) {i : σ}
    (hi : i ∈ S) : (MvPolynomial.X i : MvPolynomial σ R) ∈ mvpolyPolyIdealDef_54 R S :=
  Ideal.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩

def schemesCurvesDef_110 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ) (hi : i ∈ S) :
    ↥(mvpolyPolyIdealDef_54 R S) :=
  ⟨MvPolynomial.X i, mvpoly_poly_mem_lem_166 R S hi⟩

@[simp] theorem mvpoly_poly_eq_lem_290 (R : Type u) [CommRing R] {σ : Type v} (S : Finset σ) (i : σ)
    (hi : i ∈ S) :
    ((schemesCurvesDef_110 R S i hi : ↥(mvpolyPolyIdealDef_54 R S)) : MvPolynomial σ R) = MvPolynomial.X i := rfl

private theorem ideal_mem_lem_220 {A : Type u} [CommRing A] (s : Set A)
    (P : Ideal ↥(reesAlgebra (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, polyIdealIdealDef (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : polyIdealIdealDef (Ideal.span s) a ∈ P := by
  obtain ⟨r, hr⟩ := a
  induction hr using Submodule.span_induction with
  | mem x hx => exact hP x hx _
  | zero =>
      have e : polyIdealIdealDef (Ideal.span s) (0 : ↥(Ideal.span s)) = 0 := by
        apply Subtype.ext
        simp [poly_eq_of_ideal_lem_4]
      show polyIdealIdealDef (Ideal.span s) (0 : ↥(Ideal.span s)) ∈ P
      rw [e]
      exact P.zero_mem
  | add x y hx hy ihx ihy =>
      have e : polyIdealIdealDef (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩)
          = polyIdealIdealDef (Ideal.span s) ⟨x, hx⟩ + polyIdealIdealDef (Ideal.span s) ⟨y, hy⟩ := by
        apply Subtype.ext
        simp [poly_eq_of_ideal_lem_4]
      show polyIdealIdealDef (Ideal.span s) ((⟨x, hx⟩ : ↥(Ideal.span s)) + ⟨y, hy⟩) ∈ P
      rw [e]
      exact P.add_mem ihx ihy
  | smul c x hx ih =>
      have e : polyIdealIdealDef (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s)))
          = c • polyIdealIdealDef (Ideal.span s) ⟨x, hx⟩ := by
        apply Subtype.ext
        simp [poly_eq_of_ideal_lem_4, Polynomial.smul_monomial, smul_eq_mul]
      show polyIdealIdealDef (Ideal.span s) (c • (⟨x, hx⟩ : ↥(Ideal.span s))) ∈ P
      rw [e, Algebra.smul_def]
      exact Ideal.mul_mem_left P _ ih

private theorem ideal_mem_lem_126 {A : Type u} [CommRing A] (s : Set A)
    (P : HomogeneousIdeal (polySubmoduleIdealDef (Ideal.span s)))
    (hP : ∀ y ∈ s, ∀ hy : y ∈ Ideal.span s, polyIdealIdealDef (Ideal.span s) ⟨y, hy⟩ ∈ P)
    (a : ↥(Ideal.span s)) : polyIdealIdealDef (Ideal.span s) a ∈ P :=
  ideal_mem_lem_220 s P.toIdeal (fun y hy hy2 => hP y hy hy2) a

theorem scheme_eq_lem_308 (R : Type u) [CommRing R] {σ : Type v}
    (S : Finset σ) :
    (⨆ i : ↥S, Scheme.Hom.opensRange
        (idealDef_34 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S i.1 i.2)))
      = (⊤ : (idealSchemeIdealDef_6 (mvpolyPolyIdealDef_54 R S)).Opens) := by
  refine le_antisymm le_top ?_
  rw [SetLike.le_def]
  intro x _
  have h_ne_hyp_106 : x ∈ (⨆ a : ↥(mvpolyPolyIdealDef_54 R S),
      Proj.basicOpen (polySubmoduleIdealDef (mvpolyPolyIdealDef_54 R S)) (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) a)) := by
    rw [schemes_curves_eq_of_ideal_lem_116]
    trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp h_ne_hyp_106
  by_contra hxn
  refine (Proj.mem_basicOpen ..).mp ha ?_
  refine ideal_mem_lem_126
    ((MvPolynomial.X : σ → MvPolynomial σ R) '' (S : Set σ)) _ ?_ a
  intro y hy hy2
  obtain ⟨i, hiS, rfl⟩ := hy
  by_contra hcon
  refine hxn (TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, Finset.mem_coe.mp hiS⟩, ?_⟩)
  rw [schemes_curves_eq_of_ideal_lem_378]
  exact (Proj.mem_basicOpen ..).mpr hcon

theorem mvpoly_poly_mem_lem_182 (R : Type u) [CommRing R] {σ : Type v} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R) ∈ nonZeroDivisors (MvPolynomial σ R) := by
  have key : ∀ x : MvPolynomial σ R, x * MvPolynomial.X i = 0 → x = 0 := by
    intro x hx
    ext m
    have h := MvPolynomial.coeff_mul_X m i x
    rw [hx, MvPolynomial.coeff_zero] at h
    simp [← h]
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

def prime_prop_lem_6 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval fun i =>
    if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
    else MvPolynomial.X i

theorem mvpoly_poly_ne_lem_2 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ)
    (s : σ) (i : σ) :
    prime_prop_lem_6 R S s (MvPolynomial.X i) =
      if i ∈ S ∧ i ≠ s then (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s
      else MvPolynomial.X i :=
  MvPolynomial.aeval_X _ i

@[simp] theorem mvpoly_poly_eq_lem_1890 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (hi : i ∈ S) (coeff_ne_zero_of_val_lem : i ≠ s) :
    prime_prop_lem_6 R S s (MvPolynomial.X i) =
      (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s := by
  rw [mvpoly_poly_ne_lem_2, if_pos ⟨hi, coeff_ne_zero_of_val_lem⟩]

@[simp] theorem mvpoly_poly_eq_lem_2004 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) :
    prime_prop_lem_6 R S s (MvPolynomial.X s) = (MvPolynomial.X s : MvPolynomial σ R) := by
  rw [mvpoly_poly_ne_lem_2, if_neg]
  rintro ⟨-, h⟩
  exact h rfl

@[simp] theorem mvpoly_poly_eq_lem_2072 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) {i : σ} (h : ¬ (i ∈ S ∧ i ≠ s)) :
    prime_prop_lem_6 R S s (MvPolynomial.X i) = (MvPolynomial.X i : MvPolynomial σ R) := by
  rw [mvpoly_poly_ne_lem_2, if_neg h]

theorem mvpoly_poly_eq_lem_1696 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (r : R) :
    prime_prop_lem_6 R S s (MvPolynomial.C r) = (MvPolynomial.C r : MvPolynomial σ R) := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (prime_prop_lem_6 R S s).commutes r

theorem mvpoly_poly_ideal_eq_lem_80 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    Ideal.map (prime_prop_lem_6 R S s).toRingHom (mvpolyPolyIdealDef_54 R S)
      = Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)} := by
  apply le_antisymm
  · rw [mvpoly_poly_ideal_eq_lem_64, Ideal.map_span, Ideal.span_le]
    rintro y ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    show (prime_prop_lem_6 R S s).toRingHom (MvPolynomial.X i) ∈
      Ideal.span {(MvPolynomial.X s : MvPolynomial σ R)}
    by_cases h : i ∈ S ∧ i ≠ s
    · rw [show (prime_prop_lem_6 R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) * MvPolynomial.X s from
        mvpoly_poly_eq_lem_1890 R S s h.1 h.2]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · have h_step_hyp_58492 : i = s := by
        by_contra coeff_ne_zero_of_val_lem
        exact h ⟨Finset.mem_coe.mp hi, coeff_ne_zero_of_val_lem⟩
      rw [show (prime_prop_lem_6 R S s).toRingHom (MvPolynomial.X i)
          = (MvPolynomial.X i : MvPolynomial σ R) from mvpoly_poly_eq_lem_2072 R S s h, h_step_hyp_58492]
      exact Ideal.mem_span_singleton_self _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have h1 : (MvPolynomial.X s : MvPolynomial σ R) ∈ mvpolyPolyIdealDef_54 R S := mvpoly_poly_mem_lem_166 R S hs
    have h2 := Ideal.mem_map_of_mem ((prime_prop_lem_6 R S s).toRingHom) h1
    rw [show (prime_prop_lem_6 R S s).toRingHom (MvPolynomial.X s)
        = (MvPolynomial.X s : MvPolynomial σ R) from mvpoly_poly_eq_lem_2004 R S s] at h2
    exact h2

private theorem schemes_curves_eq_of_ideal_lem_368 {A : Type u} [CommRing A] (I : Ideal A) (r : A) :
    ((idealBijIdealDef I r : ↥(polySubmoduleIdealDef I 0)) : ↥(reesAlgebra I))
      = algebraMap A ↥(reesAlgebra I) r := by
  apply Subtype.ext
  rw [poly_eq_of_ideal_lem_10]
  simp [Polynomial.C_eq_algebraMap]

private def mvpolyPolyDef_1354 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ↥(reesAlgebra (mvpolyPolyIdealDef_54 R S)) →+* MvPolynomial σ R :=
  idealDef_176 (mvpolyPolyIdealDef_54 R S) (prime_prop_lem_6 R S s).toRingHom (MvPolynomial.X s)
    (mvpoly_poly_ideal_eq_lem_80 R S s hs) (mvpoly_poly_mem_lem_182 R s)

private theorem mvpoly_poly_eq_lem_216 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    mvpolyPolyDef_1354 R S s hs (algebraMap (MvPolynomial σ R) ↥(reesAlgebra (mvpolyPolyIdealDef_54 R S)) r)
      = prime_prop_lem_6 R S s r :=
  schemes_curves_eq_of_ideal_lem_484 (mvpolyPolyIdealDef_54 R S) (prime_prop_lem_6 R S s).toRingHom (MvPolynomial.X s)
    (mvpoly_poly_ideal_eq_lem_80 R S s hs) (mvpoly_poly_mem_lem_182 R s) r

private theorem schemes_curves_eq_lem_1238 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    mvpolyPolyDef_1354 R S s hs (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)) = 1 :=
  schemes_curves_eq_of_ideal_lem_8 (mvpolyPolyIdealDef_54 R S) (prime_prop_lem_6 R S s).toRingHom (MvPolynomial.X s)
    (mvpoly_poly_ideal_eq_lem_80 R S s hs) (mvpoly_poly_mem_lem_182 R s)
    (schemesCurvesDef_110 R S s hs) (by rw [mvpoly_poly_eq_lem_290]; exact mvpoly_poly_eq_lem_2004 R S s)

private theorem schemes_curves_prop_lem_496 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∀ y : ↥(Submonoid.powers (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs))),
      IsUnit (mvpolyPolyDef_1354 R S s hs (y : ↥(reesAlgebra (mvpolyPolyIdealDef_54 R S)))) := by
  rintro ⟨y, n, rfl⟩
  show IsUnit (mvpolyPolyDef_1354 R S s hs
    ((polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)) ^ n))
  rw [map_pow, schemes_curves_eq_lem_1238, one_pow]
  exact isUnit_one

private def idealDef_154 {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I) :
    HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a) →+*
      Localization (Submonoid.powers (polyIdealIdealDef I a)) :=
  algebraMap (HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a))
    (Localization (Submonoid.powers (polyIdealIdealDef I a)))

private theorem schemes_curves_eq_of_ideal_lem_416 {A : Type u} [CommRing A] (I : Ideal A) (a : ↥I)
    (z : HomogeneousLocalization.Away (polySubmoduleIdealDef I) (polyIdealIdealDef I a)) :
    idealDef_154 I a z = HomogeneousLocalization.val z :=
  HomogeneousLocalization.algebraMap_apply ..

private def idealDef_230 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    HomogeneousLocalization.Away (polySubmoduleIdealDef (mvpolyPolyIdealDef_54 R S))
        (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)) →+* MvPolynomial σ R :=
  (IsLocalization.lift (schemes_curves_prop_lem_496 R S s hs)).comp
    (idealDef_154 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs))

private theorem schemes_curves_eq_lem_3766 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S)
    (z : HomogeneousLocalization.Away (polySubmoduleIdealDef (mvpolyPolyIdealDef_54 R S))
      (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs))) :
    idealDef_230 R S s hs z =
      IsLocalization.lift (schemes_curves_prop_lem_496 R S s hs) (HomogeneousLocalization.val z) := by
  show IsLocalization.lift (schemes_curves_prop_lem_496 R S s hs)
      (idealDef_154 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) z) = _
  rw [schemes_curves_eq_of_ideal_lem_416]

private theorem schemes_curves_eq_of_ideal_lem_44 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : MvPolynomial σ R) :
    idealDef_230 R S s hs (idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) r)
      = prime_prop_lem_6 R S s r := by
  have zmodDef_48 : HomogeneousLocalization.val (idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) r)
      = Localization.mk
          ((idealBijIdealDef (mvpolyPolyIdealDef_54 R S) r : ↥(reesAlgebra (mvpolyPolyIdealDef_54 R S)))) 1 := rfl
  rw [schemes_curves_eq_lem_3766, zmodDef_48, Localization.mk_eq_mk', IsLocalization.mk'_one,
    IsLocalization.lift_eq, schemes_curves_eq_of_ideal_lem_368, mvpoly_poly_eq_lem_216]

private def mvpolyPolyDef_1272 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    MvPolynomial σ R →+* HomogeneousLocalization.Away (polySubmoduleIdealDef (mvpolyPolyIdealDef_54 R S))
      (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)) :=
  MvPolynomial.eval₂Hom
    ((idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)).comp
      (MvPolynomial.C : R →+* MvPolynomial σ R))
    (fun i => if h : i ∈ S ∧ i ≠ s then
        idealDef_84 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (schemesCurvesDef_110 R S i h.1)
      else idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (MvPolynomial.X i))

private theorem mvpoly_poly_eq_lem_1148 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (r : R) :
    mvpolyPolyDef_1272 R S s hs (MvPolynomial.C r)
      = idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (MvPolynomial.C r) :=
  MvPolynomial.eval₂Hom_C _ _ r

private theorem mvpoly_poly_ne_lem_6 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (i : σ) :
    mvpolyPolyDef_1272 R S s hs (MvPolynomial.X i)
      = if h : i ∈ S ∧ i ≠ s then
          idealDef_84 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (schemesCurvesDef_110 R S i h.1)
        else idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (MvPolynomial.X i) :=
  MvPolynomial.eval₂Hom_X' _ _ i

private theorem mvpoly_poly_eq_lem_1670 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    mvpolyPolyDef_1272 R S s hs (MvPolynomial.X s)
      = idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (MvPolynomial.X s) := by
  rw [mvpoly_poly_ne_lem_6, dif_neg]
  rintro ⟨-, h⟩
  exact h rfl

private theorem schemes_curves_eq_of_mvpoly_poly_lem_122 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    mvpolyPolyDef_1272 R S s hs (prime_prop_lem_6 R S s f)
      = idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) f := by
  have key : (mvpolyPolyDef_1272 R S s hs).comp ((prime_prop_lem_6 R S s).toRingHom)
      = idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show mvpolyPolyDef_1272 R S s hs (prime_prop_lem_6 R S s (MvPolynomial.C r)) = _
      rw [mvpoly_poly_eq_lem_1696, mvpoly_poly_eq_lem_1148]
    · intro i
      show mvpolyPolyDef_1272 R S s hs (prime_prop_lem_6 R S s (MvPolynomial.X i)) = _
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [mvpoly_poly_eq_lem_1890 R S s h.1 h.2, map_mul, mvpoly_poly_ne_lem_6, dif_pos h, mvpoly_poly_eq_lem_1670]
        have hb := schemes_curves_eq_of_ideal_lem_294 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)
          (schemesCurvesDef_110 R S i h.1)
        rw [mvpoly_poly_eq_lem_290, mvpoly_poly_eq_lem_290] at hb
        exact hb.symm
      · rw [mvpoly_poly_eq_lem_2072 R S s h, mvpoly_poly_ne_lem_6, dif_neg h]
  exact DFunLike.congr_fun key f

private theorem schemes_curves_eq_of_mvpoly_poly_lem_142 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    idealDef_230 R S s hs (mvpolyPolyDef_1272 R S s hs f) = f := by
  have key : (idealDef_230 R S s hs).comp (mvpolyPolyDef_1272 R S s hs) = RingHom.id (MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro r
      show idealDef_230 R S s hs (mvpolyPolyDef_1272 R S s hs (MvPolynomial.C r)) = MvPolynomial.C r
      rw [mvpoly_poly_eq_lem_1148, schemes_curves_eq_of_ideal_lem_44, mvpoly_poly_eq_lem_1696]
    · intro i
      show idealDef_230 R S s hs (mvpolyPolyDef_1272 R S s hs (MvPolynomial.X i)) = MvPolynomial.X i
      by_cases h : i ∈ S ∧ i ≠ s
      · rw [mvpoly_poly_ne_lem_6, dif_pos h]
        have hb := schemes_curves_eq_of_ideal_lem_294 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)
          (schemesCurvesDef_110 R S i h.1)
        rw [mvpoly_poly_eq_lem_290, mvpoly_poly_eq_lem_290] at hb
        have h2 := congrArg (idealDef_230 R S s hs) hb
        rw [schemes_curves_eq_of_ideal_lem_44, map_mul, schemes_curves_eq_of_ideal_lem_44,
          mvpoly_poly_eq_lem_1890 R S s h.1 h.2, mvpoly_poly_eq_lem_2004] at h2
        have hnzd := mvpoly_poly_mem_lem_182 R s
        exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h2.symm
      · rw [mvpoly_poly_ne_lem_6, dif_neg h, schemes_curves_eq_of_ideal_lem_44, mvpoly_poly_eq_lem_2072 R S s h]
  exact DFunLike.congr_fun key f

private theorem surj_prop_lem_24 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) : Function.Surjective (mvpolyPolyDef_1272 R S s hs) := by
  intro z
  obtain ⟨n, r, hr⟩ := schemes_curves_exists_of_ideal_lem_24 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) z
  have hLc : idealDef_230 R S s hs
      (idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)
        ((schemesCurvesDef_110 R S s hs : ↥(mvpolyPolyIdealDef_54 R S)) : MvPolynomial σ R))
      = (MvPolynomial.X s : MvPolynomial σ R) := by
    rw [schemes_curves_eq_of_ideal_lem_44, mvpoly_poly_eq_lem_290, mvpoly_poly_eq_lem_2004]
  have hpL : idealDef_230 R S s hs
      (idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)
        ((schemesCurvesDef_110 R S s hs : ↥(mvpolyPolyIdealDef_54 R S)) : MvPolynomial σ R) ^ n)
      = idealDef_230 R S s hs
        (idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)
          ((schemesCurvesDef_110 R S s hs : ↥(mvpolyPolyIdealDef_54 R S)) : MvPolynomial σ R)) ^ n :=
    map_pow (idealDef_230 R S s hs)
      (idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)
        ((schemesCurvesDef_110 R S s hs : ↥(mvpolyPolyIdealDef_54 R S)) : MvPolynomial σ R)) n
  have h2 : idealDef_230 R S s hs z * (MvPolynomial.X s : MvPolynomial σ R) ^ n
      = prime_prop_lem_6 R S s r := by
    have hcg := congrArg (idealDef_230 R S s hs) hr
    rw [map_mul, hpL, hLc, schemes_curves_eq_of_ideal_lem_44] at hcg
    exact hcg
  have h_step_hyp_43114 : mvpolyPolyDef_1272 R S s hs ((MvPolynomial.X s : MvPolynomial σ R) ^ n)
      = mvpolyPolyDef_1272 R S s hs (MvPolynomial.X s) ^ n :=
    map_pow (mvpolyPolyDef_1272 R S s hs) (MvPolynomial.X s) n
  have h3 : mvpolyPolyDef_1272 R S s hs (idealDef_230 R S s hs z) *
      idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (MvPolynomial.X s) ^ n
      = idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) r := by
    have hcg := congrArg (mvpolyPolyDef_1272 R S s hs) h2
    rw [map_mul, h_step_hyp_43114, mvpoly_poly_eq_lem_1670, schemes_curves_eq_of_mvpoly_poly_lem_122] at hcg
    exact hcg
  have h_step_hyp_54216 : idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (MvPolynomial.X s) ∈
      nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleIdealDef (mvpolyPolyIdealDef_54 R S))
        (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs))) :=
    schemes_curves_mem_of_ideal_lem_76 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)
  have hnzd : idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (MvPolynomial.X s) ^ n ∈
      nonZeroDivisors (HomogeneousLocalization.Away (polySubmoduleIdealDef (mvpolyPolyIdealDef_54 R S))
        (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs))) :=
    pow_mem h_step_hyp_54216 n
  refine ⟨idealDef_230 R S s hs z, ?_⟩
  have h : mvpolyPolyDef_1272 R S s hs (idealDef_230 R S s hs z) *
      idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (MvPolynomial.X s) ^ n
      = z * idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) (MvPolynomial.X s) ^ n := by
    rw [h3]
    exact hr.symm
  exact (mul_cancel_right_mem_nonZeroDivisors hnzd).mp h

private theorem mvpoly_poly_eq_lem_1290 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    ∃ e : HomogeneousLocalization.Away (polySubmoduleIdealDef (mvpolyPolyIdealDef_54 R S))
        (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)) ≃+* MvPolynomial σ R,
      e.symm.toRingHom.comp (prime_prop_lem_6 R S s).toRingHom
        = idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) := by
  have hL : Function.LeftInverse (idealDef_230 R S s hs) (mvpolyPolyDef_1272 R S s hs) :=
    fun f => schemes_curves_eq_of_mvpoly_poly_lem_142 R S s hs f
  refine ⟨(RingEquiv.ofBijective (mvpolyPolyDef_1272 R S s hs)
      ⟨hL.injective, surj_prop_lem_24 R S s hs⟩).symm, ?_⟩
  rw [RingEquiv.symm_symm]
  refine RingHom.ext fun f => ?_
  exact schemes_curves_eq_of_mvpoly_poly_lem_122 R S s hs f

def bijDef_20 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ] (S : Finset σ) (s : σ)
    (hs : s ∈ S) :
    HomogeneousLocalization.Away (polySubmoduleIdealDef (mvpolyPolyIdealDef_54 R S))
        (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)) ≃+* MvPolynomial σ R :=
  (mvpoly_poly_eq_lem_1290 R S s hs).choose

theorem schemes_curves_eq_lem_2020 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) :
    (bijDef_20 R S s hs).symm.toRingHom.comp (prime_prop_lem_6 R S s).toRingHom
      = idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) :=
  (mvpoly_poly_eq_lem_1290 R S s hs).choose_spec

theorem schemes_curves_eq_of_mvpoly_poly_lem_106 (R : Type u) [CommRing R] {σ : Type v} [DecidableEq σ]
    (S : Finset σ) (s : σ) (hs : s ∈ S) (f : MvPolynomial σ R) :
    bijDef_20 R S s hs (idealDef_158 (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs) f)
      = prime_prop_lem_6 R S s f := by
  have h := congrArg (fun g : MvPolynomial σ R →+*
      HomogeneousLocalization.Away (polySubmoduleIdealDef (mvpolyPolyIdealDef_54 R S))
        (polyIdealIdealDef (mvpolyPolyIdealDef_54 R S) (schemesCurvesDef_110 R S s hs)) => g f)
    (schemes_curves_eq_lem_2020 R S s hs)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe] at h
  rw [← h]
  exact (bijDef_20 R S s hs).apply_symm_apply _

end SchemesCurvesNs936
