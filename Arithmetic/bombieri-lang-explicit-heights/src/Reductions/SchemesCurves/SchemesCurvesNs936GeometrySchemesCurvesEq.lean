import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart76
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeEq76
import Reductions.SchemesCurves.SchemesCurvesNs936CriterionSubmoduleNeCard
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50
import Reductions.MatrixLinear.SchemesCurvesNs936MatrixLinear124
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq484
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

open scoped TensorProduct

namespace SchemesCurvesNs936

private theorem schemes_curves_eq_of_scheme_lem_200 {X : Scheme.{u}} {A B : X.Opens} (f g : B ⟶ A) :
    X.presheaf.map f.op = X.presheaf.map g.op := by
  rw [Subsingleton.elim f g]

private theorem schemes_curves_eq_of_scheme_lem_896 {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.hom.hom).comp (U.topIso.inv.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]

private theorem schemes_curves_eq_of_scheme_lem_324 {X : Scheme.{u}} (U : X.Opens) :
    (U.topIso.inv.hom).comp (U.topIso.hom.hom) = RingHom.id _ := by
  rw [← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id]

private theorem scheme_eq_lem_340 {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    Scheme.Hom.appLE U.ι U ⊤ h = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact schemes_curves_eq_of_scheme_lem_200 _ _

private theorem scheme_eq_lem_208 {X : Scheme.{u}} (U : X.Opens)
    (h : (⊤ : (↑U : Scheme.{u}).Opens) ≤ U.ι ⁻¹ᵁ U) :
    (U.topIso.hom.hom).comp ((Scheme.Hom.appLE U.ι U ⊤ h).hom) = RingHom.id _ := by
  rw [scheme_eq_lem_340]
  exact schemes_curves_eq_of_scheme_lem_896 U

private theorem det_eq_of_sum_lem {k : Type*} {S : Type*} [CommRing k] [CommRing S] [Algebra k S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι S (KaehlerDifferential k S))
    (y : ι → S) (hb : ∀ i, b i = KaehlerDifferential.D k S (y i))
    (i0 : ι) (z : S) (a : ι → S)
    (hz : KaehlerDifferential.D k S z = ∑ i, a i • b i) :
    b.det (fun i => KaehlerDifferential.D k S (Function.update y i0 z i)) = a i0 := by
  have h_eq_hyp_8270 : b.toMatrix (fun i => KaehlerDifferential.D k S (Function.update y i0 z i))
      = Matrix.updateCol (1 : Matrix ι ι S) i0 a := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Matrix.updateCol_apply]
    by_cases hj : j = i0
    · subst hj
      rw [if_pos rfl, Function.update_self, hz]
      simp [Finsupp.single_apply]
    · rw [if_neg hj, Function.update_of_ne hj, ← hb, Matrix.one_apply]
      simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  rw [Module.Basis.det_apply, h_eq_hyp_8270, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

section h_step_hyp_31088

private theorem ideal_ne_zero_lem_24 {A : Type*} [CommRing A] [IsLocalRing A]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (matrix_linear_eq_lem_2406 : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) ≠ 0 := by
  intro h
  apply matrix_linear_eq_lem_2406
  have det_exists_lem_30 : IsLocalRing.maximalIdeal A ≤ LinearMap.ker
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) := by
    intro b hb
    rw [LinearMap.mem_ker]
    ext y
    have hy : ((b • y : ↥(IsLocalRing.maximalIdeal A)) : A) ∈
        IsLocalRing.maximalIdeal A ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul hb y.2
    have h0 : (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) (b • y) = 0 :=
      (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) (b • y)).mpr hy
    rw [map_smul] at h0
    show b • (Ideal.toCotangent (IsLocalRing.maximalIdeal A)) y = 0
    exact h0
  have h' : (1 : A ⧸ IsLocalRing.maximalIdeal A) ⊗ₜ[A]
      (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A)) = 0 := h
  have key := congrArg (TensorProduct.lift
      (Submodule.liftQ (IsLocalRing.maximalIdeal A) _ det_exists_lem_30)) h'
  rw [TensorProduct.lift.tmul, map_zero] at key
  have h1 : (Submodule.liftQ (IsLocalRing.maximalIdeal A)
      (LinearMap.toSpanSingleton A
        (↥(IsLocalRing.maximalIdeal A) →ₗ[A] (IsLocalRing.maximalIdeal A).Cotangent)
        (Ideal.toCotangent (IsLocalRing.maximalIdeal A))) det_exists_lem_30)
      (1 : A ⧸ IsLocalRing.maximalIdeal A)
      = Ideal.toCotangent (IsLocalRing.maximalIdeal A) := by
    have e1 : (1 : A ⧸ IsLocalRing.maximalIdeal A) = Submodule.Quotient.mk (1 : A) := rfl
    rw [e1, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]
  rw [h1] at key
  exact (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal A) ⟨a, ha⟩).mp key

theorem schemes_curves_prop_lem_1680
    (k : Type*) (A : Type*) [CommRing k] [CommRing A] [Algebra k A] [IsLocalRing A]
    [IsNoetherianRing A] [Algebra.FormallySmooth k A]
    [Module.Free A (KaehlerDifferential k A)] [Module.Finite A (KaehlerDifferential k A)]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A)
    (matrix_linear_eq_lem_2406 : a ∉ IsLocalRing.maximalIdeal A ^ 2) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a) := by
  have key : LinearIndependent (IsLocalRing.ResidueField A)
      (fun _ : Fin 1 => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    rcases smul_eq_zero.mp hg with witt_subspace_eq_zero_lem_174 | witt_subspace_eq_zero_lem_174
    · rw [Subsingleton.elim i 0]
      exact witt_subspace_eq_zero_lem_174
    · exact absurd witt_subspace_eq_zero_lem_174 (ideal_ne_zero_lem_24 a ha matrix_linear_eq_lem_2406)
  exact lin_indep_eq_of_ideal_lem k A
    (fun _ : Fin 1 => (⟨a, ha⟩ : ↥(IsLocalRing.maximalIdeal A))) key

end h_step_hyp_31088

section Geometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))

theorem schemes_curves_iff_of_ideal_lem_8 {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : SchemesCurvesNs632 p U n) (j : Fin n) (J : X.IdealSheafData) :
    c.mvpolyPolyIdealDef_54 {j} ≤ idealSchemeIdealDef_4 J U ↔ c.artinGaloisDef_50 j ∈ J.ideal ⟨U, hU⟩ := by
  have : IsAffine (↑U : Scheme.{u}) := hU
  have htop : IsAffineOpen (⊤ : (↑U : Scheme.{u}).Opens) := isAffineOpen_top _
  obtain ⟨t, h_step_hyp_45322⟩ : ∃ t : Γ((↑U : Scheme.{u}), ⊤), t = (c.map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j)) := ⟨_, rfl⟩
  have h_step_hyp_46074 : c.artinGaloisDef_50 j = U.topIso.hom.hom t := by rw [h_step_hyp_45322]; rfl
  rw [SchemesCurvesNs632.schemes_curves_eq_of_scheme_lem_210, ideal_scheme_eq_lem_48, schemes_curves_eq_of_ideal_scheme_lem_962,
    Scheme.IdealSheafData.ideal_eq_lem_30]
  simp only [Ideal.map_span, Set.image_singleton, Finset.coe_singleton]
  rw [← h_step_hyp_45322]
  constructor
  · intro h
    have h2 := h ⟨⊤, htop⟩
    rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J U.ι ⟨U, hU⟩ ⟨⊤, htop⟩ (by simp),
      Scheme.IdealSheafData.ideal_scheme_eq_lem_24] at h2
    have ht := h2 (Ideal.mem_span_singleton_self t)
    have h_mem_hyp_668 := Ideal.mem_map_of_mem (U.topIso.hom.hom) ht
    rw [Ideal.map_map, scheme_eq_lem_208 U (by simp), Ideal.map_id] at h_mem_hyp_668
    rw [h_step_hyp_46074]
    exact h_mem_hyp_668
  · intro h V
    rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_278 J U.ι ⟨U, hU⟩ V (by simp),
      Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.span_le, Set.singleton_subset_iff]
    have h_scheme_hyp_50 : Scheme.Hom.appLE U.ι U (V : (↑U : Scheme.{u}).Opens) (by simp)
        = U.topIso.inv ≫ (↑U : Scheme.{u}).presheaf.map
          (homOfLE (le_top : (V : (↑U : Scheme.{u}).Opens) ≤ ⊤)).op := by
      rw [← scheme_eq_lem_340 U (by simp), Scheme.Hom.appLE_map]
    rw [h_scheme_hyp_50, CommRingCat.hom_comp, ← Ideal.map_map]
    refine Ideal.mem_map_of_mem _ ?_
    have e2 : U.topIso.inv.hom (c.artinGaloisDef_50 j) = t := by
      rw [h_step_hyp_46074]
      exact DFunLike.congr_fun (schemes_curves_eq_of_scheme_lem_324 U) t
    rw [← e2]
    exact Ideal.mem_map_of_mem _ h

variable [LocallyOfFiniteType p]

def IsIdealSchemePropPred16 (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : SchemesCurvesNs632 p U n) (j : Fin n) : Prop :=
  c.mvpolyPolyIdealDef_54 {j} ≤ idealSchemeIdealDef_4 (idealIdealDef_2 k p I m) U

theorem schemes_curves_iff_of_ideal_lem_26 (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : SchemesCurvesNs632 p U n) (j : Fin n) :
    IsIdealSchemePropPred16 k p I m c j ↔
      c.mvpolyPolyIdealDef_54 {j} ≤ idealSchemeIdealDef_4 (idealIdealDef_2 k p I m) U :=
  Iff.rfl

theorem schemes_curves_iff_of_ideal_lem_34 (I : X.IdealSheafData) {U : X.Opens} {n : ℕ}
    (c : SchemesCurvesNs632 p U n) (j : Fin n) :
    IsIdealSchemePropPred16 k p I 1 c j ↔ c.mvpolyPolyIdealDef_54 {j} ≤ idealSchemeIdealDef_4 I U := by
  rw [schemes_curves_iff_of_ideal_lem_26, ideal_eq_lem_126 k p I]

theorem schemes_curves_iff_of_ideal_lem_32 (I : X.IdealSheafData) (m : ℕ) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : SchemesCurvesNs632 p U n) (j : Fin n) :
    IsIdealSchemePropPred16 k p I m c j ↔ c.artinGaloisDef_50 j ∈ (idealIdealDef_2 k p I m).ideal ⟨U, hU⟩ :=
  schemes_curves_iff_of_ideal_lem_8 k p hU c j (idealIdealDef_2 k p I m)

variable [CharZero k] [AlgebraicGeometry.Smooth p]

theorem supp_mem_of_ideal_lem_2 (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : x ∈ IsIdealAbsIdealIffPred2 I m) :
    x ∈ (idealIdealDef_2 k p I m).support := by
  have h := supp_eq_of_ideal_scheme_lem_4 k p I hm
  have hx' : x ∈ ((idealAbsDef_28 k p (m - 1) I).support : Set X) := by
    rw [h]; exact hx
  exact hx'

theorem schemes_curves_eq_of_ideal_lem_466 (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) {x : X}
    (hx : idealIdealDef_62 I x = (m : ℕ∞)) :
    idealIdealDef_62 (idealIdealDef_2 k p I m) x = (1 : ℕ∞) := by
  have h := schemes_curves_eq_of_ideal_scheme_lem_842 k p I x hx (Nat.sub_le m 1)
  rw [schemes_curves_eq_of_ideal_lem_392, h, show m - (m - 1) = 1 from by omega, Nat.cast_one]

theorem ideal_le_lem_16 (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : idealIdealDef_62 I x = (m : ℕ∞)) :
    IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  have h1 : idealIdealDef_62 (idealIdealDef_2 k p I m) x = (1 : ℕ∞) :=
    schemes_curves_eq_of_ideal_lem_466 k p I hm hx
  have h2 := (ideal_iff_lem_20 (idealIdealDef_2 k p I m) x 1).mp (by rw [Nat.cast_one, h1])
  rw [pow_one] at h2
  exact h2

theorem ideal_exists_lem_72 (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) {x : X} (hx : idealIdealDef_62 I x = (m : ℕ∞)) {U : X.Opens} (hU : IsAffineOpen U)
    (hxU : x ∈ U) :
    ∃ s ∈ (idealIdealDef_2 k p I m).ideal ⟨U, hU⟩,
      (X.presheaf.germ U x hxU).hom s ∈ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ∧
        (X.presheaf.germ U x hxU).hom s ∉
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
  have h1 : idealIdealDef_62 (idealIdealDef_2 k p I m) x = (1 : ℕ∞) :=
    schemes_curves_eq_of_ideal_lem_466 k p I hm hx
  have hle : IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) :=
    ideal_le_lem_16 k p I hm hx
  have mvpoly_poly_coeff_eq_lem_106 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p I m) x =
      Ideal.map (X.presheaf.germ U x hxU).hom ((idealIdealDef_2 k p I m).ideal ⟨U, hU⟩) :=
    ideal_eq_lem_140 _ x ⟨U, hU⟩ hxU
  by_contra hno
  push Not at hno
  have h2 : IsIdealPrimeAbsExistsPred4 (idealIdealDef_2 k p I m) x ≤
      IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) ^ 2 := by
    rw [mvpoly_poly_coeff_eq_lem_106, Ideal.map_le_iff_le_comap]
    intro s hs
    simp only [Ideal.mem_comap]
    exact hno s hs (hle (schemes_curves_mem_of_ideal_lem_86 _ x ⟨U, hU⟩ hxU hs))
  have h3 := (ideal_iff_lem_20 (idealIdealDef_2 k p I m) x 2).mpr h2
  rw [h1] at h3
  simp at h3

theorem ideal_exists_lem_42 (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) (x : X)
    (hx : idealIdealDef_62 I x = (m : ℕ∞)) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hxU : x ∈ U) (n : ℕ) (c : SchemesCurvesNs632 p U n)
      (j : Fin n),
      IsIdealSchemePropPred16 k p I m c j ∧
        (X.presheaf.germ U x hxU).hom (c.artinGaloisDef_50 j) ∈
          IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x) := by
  classical
  obtain ⟨U, n, hxU, hU, ⟨c⟩⟩ := schemes_curves_exists_of_scheme_lem_12 p x
  obtain ⟨s, hs, hs1, det_eq_lem_132⟩ :=
    ideal_exists_lem_72 k p I hm hx hU hxU
  let h_step_hyp_5302 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  let h_step_hyp_26554 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.mvpoly_poly_prop_lem
  have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.mvpoly_poly_prop_lem_322 hU
  let h_step_hyp_62992 : Algebra k ↑(X.presheaf.stalk x) := schemesCurvesDef_2 k p x
  let h_step_hyp_27896 : Algebra Γ(X, U) ↑(X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) ↑(X.presheaf.stalk x) :=
    schemes_curves_prop_of_scheme_lem_828 k p U x hxU (schemes_curves_eq_of_scheme_lem_832 k p U)
      (schemes_curves_eq_of_scheme_lem_1008 k p x) rfl
  have : IsNoetherianRing ↑(X.presheaf.stalk x) := schemes_curves_prop_of_scheme_lem_224 k p x
  have : Algebra.FormallySmooth k ↑(X.presheaf.stalk x) := schemes_curves_prop_of_scheme_lem_794 k p x
  have : Module.Finite ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    schemes_curves_prop_of_scheme_lem_394 k p x
  have : Module.Free ↑(X.presheaf.stalk x) (KaehlerDifferential k ↑(X.presheaf.stalk x)) :=
    schemes_curves_prop_of_scheme_lem_300 k p x
  let h_step_hyp_60292 : Algebra k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    ((IsLocalRing.residue ↑(X.presheaf.stalk x)).comp (schemeDef_52 k p x)).toAlgebra
  have : IsScalarTower k ↑(X.presheaf.stalk x)
      (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k (IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) :=
    schemes_curves_prop_of_scheme_lem_882 k p x rfl
  have hli := schemes_curves_prop_lem_1680 k ↑(X.presheaf.stalk x)
    ((X.presheaf.germ U x hxU).hom s) hs1 det_eq_lem_132
  have coeff_ne_zero_of_val_lem : (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        ((X.presheaf.germ U x hxU).hom s) ≠ 0 := hli.ne_zero 0
  obtain ⟨a, ha⟩ : ∃ a : ULift.{u} (Fin n) → Γ(X, U), ∀ i,
      a i = (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U)).repr
        (KaehlerDifferential.D k Γ(X, U) s) i := ⟨_, fun i => rfl⟩
  have h_step_hyp_27416 : KaehlerDifferential.D k Γ(X, U) s
      = ∑ i, a i • (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    have h := (Module.Basis.sum_repr
      (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U))
      (KaehlerDifferential.D k Γ(X, U) s)).symm
    simpa only [← ha] using h
  have hex : ∃ i : ULift.{u} (Fin n), IsUnit ((X.presheaf.germ U x hxU).hom (a i)) := by
    by_contra hcon
    push Not at hcon
    apply coeff_ne_zero_of_val_lem
    show (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) ⊗ₜ[↑(X.presheaf.stalk x)]
      KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s) = 0
    have h0 : KaehlerDifferential.D k ↑(X.presheaf.stalk x)
        (algebraMap Γ(X, U) ↑(X.presheaf.stalk x) s)
        = ∑ i, (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (a i • (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
      rw [← KaehlerDifferential.map_D k k Γ(X, U) ↑(X.presheaf.stalk x) s, h_step_hyp_27416, map_sum]
    rw [h0, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
        (a i • (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U) i))
        = ((X.presheaf.germ U x hxU).hom (a i)) •
          (KaehlerDifferential.map k k Γ(X, U) ↑(X.presheaf.stalk x))
            (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U) i) := by
      rw [map_smul]
      exact (algebraMap_smul (↑(X.presheaf.stalk x)) (a i) _).symm
    rw [h1, ← TensorProduct.smul_tmul]
    have h2 : ((X.presheaf.germ U x hxU).hom (a i)) •
        (1 : IsLocalRing.ResidueField ↑(X.presheaf.stalk x)) = 0 := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff]
      exact (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr (hcon i))
    rw [h2, TensorProduct.zero_tmul]
  obtain ⟨i0, hunit⟩ := hex
  have hV : IsAffineOpen (X.basicOpen (a i0)) := hU.basicOpen (a i0)
  have hxV : x ∈ X.basicOpen (a i0) :=
    (X.toLocallyRingedSpace.toRingedSpace.mem_basicOpen (a i0) x hxU).mpr hunit
  let h_step_hyp_57846 : Algebra k Γ(X, X.basicOpen (a i0)) :=
    schemesCurvesDef_540 k p (X.basicOpen (a i0))
  let h_step_hyp_4856 : Algebra Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    schemes_curves_prop_lem_1158 k p U (a i0) (schemes_curves_eq_of_scheme_lem_832 k p U)
      (schemes_curves_eq_of_scheme_lem_832 k p (X.basicOpen (a i0))) rfl
  have : IsLocalization.Away (a i0) Γ(X, X.basicOpen (a i0)) :=
    hU.isLocalization_basicOpen (a i0)
  have : Algebra.FormallyEtale Γ(X, U) Γ(X, X.basicOpen (a i0)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (a i0))
  have : Algebra.FormallySmooth k Γ(X, X.basicOpen (a i0)) :=
    schemes_curves_prop_of_scheme_lem_160 k p (X.basicOpen (a i0)) hV
      (schemes_curves_eq_of_scheme_lem_832 k p (X.basicOpen (a i0)))
  obtain ⟨e, he⟩ : ∃ e : Module.Basis (ULift.{u} (Fin n)) Γ(X, X.basicOpen (a i0))
      (KaehlerDifferential k Γ(X, X.basicOpen (a i0))),
      e = SchemesCurvesCoordNs.schemesCurvesDef_332 k (ULift.{u} (Fin n)) Γ(X, U)
        Γ(X, X.basicOpen (a i0))
        (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U)) := ⟨_, rfl⟩
  have h_step_hyp_10450 : ∀ i, e i = (KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen (a i0)))
      (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U) i) := by
    intro i
    rw [he]
    exact SchemesCurvesCoordNs.schemes_curves_eq_lem_720 k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U)) i
  have h_step_hyp_6868 : ∀ i, e i = KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) Γ(X, U) i)) := by
    intro i
    rw [he]
    exact SchemesCurvesCoordNs.schemes_curves_eq_lem_1132 k (ULift.{u} (Fin n)) Γ(X, U)
      Γ(X, X.basicOpen (a i0))
      (SchemesCurvesNs228.schemesCurvesDef_34 k (ULift.{u} (Fin n)) Γ(X, U))
      (fun i => SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) Γ(X, U) i)
      (fun i => SchemesCurvesNs228.schemes_curves_eq_lem_2342 k (ULift.{u} (Fin n)) Γ(X, U) i) i
  have hz : KaehlerDifferential.D k Γ(X, X.basicOpen (a i0))
      (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
      = ∑ i, (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) • e i := by
    rw [← KaehlerDifferential.map_D k k Γ(X, U) Γ(X, X.basicOpen (a i0)) s, h_step_hyp_27416, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, h_step_hyp_10450 i, algebraMap_smul]
  obtain ⟨w, hw⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, X.basicOpen (a i0)),
      w = Function.update (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0))
        (SchemesCurvesNs228.artinGaloisDef_50 k (ULift.{u} (Fin n)) Γ(X, U) i)) i0
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s) := ⟨_, rfl⟩
  have h_matrix_det_eq_zero_hyp : (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i))
      = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i0) := by
    rw [hw]
    exact det_eq_of_sum_lem e _ h_step_hyp_6868 i0 _
      (fun i => algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) (a i)) hz
  have diff_det_eq_of_matrix_lem_6 : IsUnit (e.det fun i => KaehlerDifferential.D k Γ(X, X.basicOpen (a i0)) (w i)) := by
    rw [h_matrix_det_eq_zero_hyp]
    exact IsLocalization.map_units Γ(X, X.basicOpen (a i0))
      (⟨a i0, Submonoid.mem_powers _⟩ : Submonoid.powers (a i0))
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen (a i0)),
      f = (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom := ⟨_, rfl⟩
  have hC : ∀ b : k, f (MvPolynomial.C b) = schemeDef_282 k p (X.basicOpen (a i0)) b := by
    intro b
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.C b) = _
    rw [MvPolynomial.aeval_C, schemes_curves_eq_of_scheme_lem_832]
  have h_card_eq_hyp_30 : ∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i := by
    intro i
    rw [hf]
    show MvPolynomial.aeval w (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
  have h_step_hyp_25072 : f.Etale := by
    subst hf
    let inst : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)) :=
      (MvPolynomial.aeval w :
        MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] Γ(X, X.basicOpen (a i0))).toRingHom.toAlgebra
    have : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) _ _ inst :=
      SchemesCurvesNs228.mvpoly_poly_prop_of_det_lem_2 e w diff_det_eq_of_matrix_lem_6
    have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      IsScalarTower.of_algebraMap_eq fun r => (hC r).symm
    have : Algebra.FiniteType k Γ(X, X.basicOpen (a i0)) :=
      SchemeStruct38 k p ⟨X.basicOpen (a i0), hV⟩
        (schemes_curves_eq_of_scheme_lem_832 k p (X.basicOpen (a i0)))
    have : Algebra.FiniteType (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) :=
      Algebra.FiniteType.of_restrictScalars_finiteType k
        (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0))
    have : Algebra.FinitePresentation (MvPolynomial (ULift.{u} (Fin n)) k)
        Γ(X, X.basicOpen (a i0)) := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact (⟨inferInstance, inferInstance⟩ :
      Algebra.Etale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen (a i0)))
  obtain ⟨c', hc'⟩ := schemes_curves_eq_of_mvpoly_poly_lem_46 p hV w f hC h_card_eq_hyp_30 h_step_hyp_25072
  have hwi : w (ULift.up i0.down) = algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s := by
    rw [ULift.up_down, hw, Function.update_self]
  refine ⟨X.basicOpen (a i0), hV, hxV, n, c', i0.down, ?_, ?_⟩
  · rw [schemes_curves_iff_of_ideal_lem_32 k p I m hV c' i0.down, hc' i0.down, hwi]
    have h2 : Ideal.map ((X.presheaf.map (homOfLE (X.basicOpen_le (a i0))).op).hom)
        ((idealIdealDef_2 k p I m).ideal ⟨U, hU⟩)
        = (idealIdealDef_2 k p I m).ideal ⟨X.basicOpen (a i0), hV⟩ :=
      Scheme.IdealSheafData.map_ideal_basicOpen _ ⟨U, hU⟩ (a i0)
    rw [← h2]
    exact Ideal.mem_map_of_mem _ hs
  · rw [hc' i0.down, hwi]
    have h3 := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (X.presheaf.germ_res (homOfLE (X.basicOpen_le (a i0))) x hxV)) s
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h3
    have h4 : (X.presheaf.germ (X.basicOpen (a i0)) x hxV).hom
        (algebraMap Γ(X, U) Γ(X, X.basicOpen (a i0)) s)
        = (X.presheaf.germ U x hxU).hom s := h3
    rw [h4]
    exact hs1

end Geometry

end SchemesCurvesNs936
