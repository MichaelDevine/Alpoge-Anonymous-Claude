import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936AdaptedIdealMem86
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936CriterionSubmoduleNeCard
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves836
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.PolynomialRings.SchemesCurvesNs936SumIffPred30
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

namespace SchemesCurvesNs228

theorem schemes_curves_eq_of_mvpoly_poly_lem_162 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (T : Type*) [CommRing T] [Algebra k T] [Algebra (MvPolynomial ι k) T]
    [IsScalarTower k (MvPolynomial ι k) T] [Algebra.FormallyEtale (MvPolynomial ι k) T]
    (i j : ι) (a : T) :
    schemesCurvesDef_188 k ι T i (schemesCurvesDef_188 k ι T j a)
      = schemesCurvesDef_188 k ι T j (schemesCurvesDef_188 k ι T i a) := by
  have witt_subspace_eq_zero_lem_174 : ⁅schemesCurvesDef_188 k ι T i, schemesCurvesDef_188 k ι T j⁆ = (0 : Derivation k T T) := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_126 k ι T T _ _ ?_
    intro l
    rw [Derivation.commutator_apply]
    simp only [schemes_curves_eq_lem_1696]
    split_ifs <;> simp
  have h2 : ⁅schemesCurvesDef_188 k ι T i, schemesCurvesDef_188 k ι T j⁆ a = 0 := by
    rw [witt_subspace_eq_zero_lem_174]; simp
  rw [Derivation.commutator_apply] at h2
  linear_combination h2

end SchemesCurvesNs228

private theorem schemes_curves_eq_lem_788 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (A : Type*) [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    (e : Module.Basis ι A (KaehlerDifferential k A)) (w : ι → A)
    (diff_det_eq_of_matrix_lem_6 : IsUnit (e.det fun i : ι => KaehlerDifferential.D k A (w i))) :
    ∃ D : ι → Derivation k A A,
      (∀ i j : ι, D i (w j) = if i = j then 1 else 0) ∧
      (∀ i j : ι, ∀ a : A, D i (D j a) = D j (D i a)) := by
  let _ : Algebra (MvPolynomial ι k) A :=
    (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] A).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [RingHom.algebraMap_toAlgebra]
      simp [MvPolynomial.algebraMap_eq]
  have : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    SchemesCurvesNs228.mvpoly_poly_prop_of_det_lem_2 e w diff_det_eq_of_matrix_lem_6
  have h_step_hyp_46074 : ∀ i : ι, SchemesCurvesNs228.artinGaloisDef_50 k ι A i = w i := by
    intro i
    rw [SchemesCurvesNs228.schemes_curves_eq_lem_2450, RingHom.algebraMap_toAlgebra]
    simp
  refine ⟨fun i => SchemesCurvesNs228.schemesCurvesDef_188 k ι A i, ?_, ?_⟩
  · intro i j
    rw [← h_step_hyp_46074 j]
    exact SchemesCurvesNs228.schemes_curves_eq_lem_1696 k ι A i j
  · intro i j a
    exact SchemesCurvesNs228.schemes_curves_eq_of_mvpoly_poly_lem_162 k ι A i j a

theorem schemes_curves_prop_of_mvpoly_poly_lem_88 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra k S] [Algebra (MvPolynomial ι k) S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)] :
    ∃ (h : ℕ) (x : Fin h → A) (D : Fin h → Derivation k A A),
      Ideal.span (Set.range x) = IsLocalRing.maximalIdeal A ∧
      (∀ i j : Fin h, D i (x j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin h, ∀ a : A, D i (D j a) = D j (D i a)) := by
  obtain ⟨g, w, J, hgq, -, h_mem_hyp_2074, -, h_det_lt_hyp_8, -⟩ :=
    SchemesCurvesNs228.schemes_curves_prop_of_mvpoly_poly_lem_60 k ι S q A
  let _ : Algebra (MvPolynomial ι k) A :=
    ((algebraMap S A).comp (algebraMap (MvPolynomial ι k) S)).toAlgebra
  have halg : (algebraMap (MvPolynomial ι k) A)
      = (algebraMap S A).comp (algebraMap (MvPolynomial ι k) S) := rfl
  have : IsScalarTower (MvPolynomial ι k) S A :=
    IsScalarTower.of_algebraMap_eq fun z => by rw [halg]; rfl
  have : IsScalarTower k (MvPolynomial ι k) A :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply k (MvPolynomial ι k) S,
        ← IsScalarTower.algebraMap_apply k S A]
  have : Algebra.FormallyEtale S A := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have : Algebra.FormallyEtale (MvPolynomial ι k) A :=
    Algebra.FormallyEtale.comp (MvPolynomial ι k) S A
  have : Algebra.FormallySmooth k A := Algebra.FormallySmooth.comp k (MvPolynomial ι k) A
  obtain ⟨e, he⟩ : ∃ e : Module.Basis ι A (KaehlerDifferential k A),
      IsUnit (e.det fun i : ι => KaehlerDifferential.D k A (algebraMap S A (w i))) := by
    refine ⟨SchemesCurvesNs228.schemesCurvesDef_34 k ι A, ?_⟩
    rw [← SchemesCurvesNs228.schemes_curves_eq_of_det_lem k ι S A w, ← h_det_lt_hyp_8]
    exact IsLocalization.map_units (M := q.primeCompl) A ⟨g, hgq⟩
  obtain ⟨D, hD, h_eq_hyp_594⟩ :=
    schemes_curves_eq_lem_788 k ι A e (fun i => algebraMap S A (w i)) he
  obtain ⟨h, primeDef_258, hix, hrange⟩ :
      ∃ (h : ℕ) (primeDef_258 : Fin h → ι), Function.Injective primeDef_258 ∧ Set.range primeDef_258 = (↑J : Set ι) := by
    refine ⟨J.card, fun i => ((J.equivFin.symm i : {a : ι // a ∈ J}) : ι), ?_, ?_⟩
    · intro a b hab
      exact J.equivFin.symm.injective (Subtype.ext hab)
    · ext l
      simp only [Set.mem_range, Finset.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        exact (J.equivFin.symm i).2
      · intro hl
        exact ⟨J.equivFin ⟨l, hl⟩, by simp⟩
  have h_closed_hyp_32 : (algebraMap S A) '' (w '' (↑J : Set ι))
      = Set.range fun i => algebraMap S A (w (primeDef_258 i)) := by
    rw [← hrange]
    ext a
    constructor
    · rintro ⟨b, ⟨l, ⟨i, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨w (primeDef_258 i), ⟨primeDef_258 i, ⟨i, rfl⟩, rfl⟩, rfl⟩
  refine ⟨h, fun i => algebraMap S A (w (primeDef_258 i)), fun i => D (primeDef_258 i), ?_, ?_, ?_⟩
  · rw [← h_mem_hyp_2074, Ideal.map_span, h_closed_hyp_32]
  · intro i j
    rw [hD]
    simp only [show (primeDef_258 i = primeDef_258 j) ↔ (i = j) from ⟨fun hc => hix hc, fun hc => by rw [hc]⟩]
  · intro i j a
    exact h_eq_hyp_594 (primeDef_258 i) (primeDef_258 j) a

theorem schemes_curves_prop_of_scheme_lem_200 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := schemesCurvesDef_2 k p x
    ∃ (h : ℕ) (y : Fin h → X.presheaf.stalk x)
      (D : Fin h → Derivation k (X.presheaf.stalk x) (X.presheaf.stalk x)),
      Ideal.span (Set.range y) = IsLocalRing.maximalIdeal (X.presheaf.stalk x) ∧
      (∀ i j : Fin h, D i (y j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin h, ∀ a : X.presheaf.stalk x, D i (D j a) = D j (D i a)) := by
  let _ := schemesCurvesDef_2 k p x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p x
  let _ := schemesCurvesDef_540 k p U
  let _ := c.algebra
  let _ : DecidableEq (ULift.{u} (Fin m)) := Classical.decEq _
  have := c.mvpoly_poly_prop_lem_322 hU
  have := c.mvpoly_poly_prop_lem
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    schemes_curves_prop_of_scheme_lem_828 k p U x hxU (schemes_curves_eq_of_scheme_lem_832 k p U)
      (schemes_curves_eq_of_scheme_lem_1008 k p x) rfl
  have : IsLocalization ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal).primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have := schemes_curves_prop_of_scheme_lem_224 k p x
  let _ : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (schemeDef_52 k p x)).toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [IsLocalRing.ResidueField.algebraMap_eq]
      rfl
  have := schemes_curves_prop_of_scheme_lem_882 k p x rfl
  exact schemes_curves_prop_of_mvpoly_poly_lem_88 k (ULift.{u} (Fin m)) Γ(X, U)
    ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal) (X.presheaf.stalk x)

theorem schemes_curves_eq_of_ideal_scheme_lem_602 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I J : X.IdealSheafData) (x : X) :
    idealIdealDef_62 (I * J) x = idealIdealDef_62 I x + idealIdealDef_62 J x := by
  let _ := schemesCurvesDef_2 k p x
  have := schemes_curves_prop_of_scheme_lem_224 k p x
  obtain ⟨h, y, D, h_mem_hyp_2074, hD, h_eq_hyp_594⟩ := schemes_curves_prop_of_scheme_lem_200 k p x
  simp only [schemes_curves_eq_of_ideal_lem_52, schemes_curves_eq_of_ideal_lem_438]
  exact polynomial_rings_eq_of_ideal_lem_26 y D h_mem_hyp_2074 hD h_eq_hyp_594 (fun n hn => schemes_curves_prop_of_scheme_lem_448 k p x hn)
    (IsIdealPrimeAbsExistsPred4 I x) (IsIdealPrimeAbsExistsPred4 J x)

theorem schemes_curves_eq_of_ideal_scheme_lem_968 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) (c : ℕ) (x : X) :
    idealIdealDef_62 (I ^ c) x = (c : ℕ∞) * idealIdealDef_62 I x := by
  let _ := schemesCurvesDef_2 k p x
  have := schemes_curves_prop_of_scheme_lem_224 k p x
  obtain ⟨h, y, D, h_mem_hyp_2074, hD, h_eq_hyp_594⟩ := schemes_curves_prop_of_scheme_lem_200 k p x
  simp only [schemes_curves_eq_of_ideal_lem_52, schemes_curves_eq_of_ideal_lem_284]
  exact polynomial_rings_eq_of_ideal_lem_2 y D h_mem_hyp_2074 hD h_eq_hyp_594 (fun n hn => schemes_curves_prop_of_scheme_lem_448 k p x hn)
    (IsIdealPrimeAbsExistsPred4 I x) c

theorem schemes_curves_iff_lem_162 {c : ℕ} (hc : 1 ≤ c) (m : ℕ) (a : ℕ∞) :
    (c : ℕ∞) * (m : ℕ∞) ≤ (c : ℕ∞) * a ↔ (m : ℕ∞) ≤ a := by
  induction a using ENat.recTopCoe with
  | top =>
    have hc0 : (c : ℕ∞) ≠ 0 := by
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    have htop : (c : ℕ∞) * ⊤ = ⊤ := by simp [hc0]
    simp [htop]
  | coe n =>
    constructor
    · intro hle
      have h' : c * m ≤ c * n := by exact_mod_cast hle
      have h'' : m ≤ n := Nat.le_of_mul_le_mul_left h' (by omega)
      exact_mod_cast h''
    · intro hle
      have h' : m ≤ n := by exact_mod_cast hle
      have h'' : c * m ≤ c * n := Nat.mul_le_mul (le_refl c) h'
      exact_mod_cast h''

theorem schemes_curves_eq_of_ideal_scheme_lem_576 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    IsIdealAbsIdealIffPred2 (I ^ c) (c * m) = IsIdealAbsIdealIffPred2 I m := by
  ext x
  rw [schemes_curves_iff_of_ideal_lem_38, schemes_curves_iff_of_ideal_lem_38, schemes_curves_eq_of_ideal_scheme_lem_968 k p I c x, Nat.cast_mul]
  exact schemes_curves_iff_lem_162 hc m (idealIdealDef_62 I x)

end SchemesCurvesNs936
