import Mathlib
import Reductions.MatrixLinear.SchemesCurvesNs936MatrixLinear124
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealLe82
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.MatrixLinear.SchemesCurvesNs936IdealAbsIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.MatrixLinear.SchemesCurvesNs936MatrixLinear1246

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemesCurvesNs936

noncomputable def schemeDef_52 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x (Opens.mem_top x)).hom.comp (schemeDef_282 k p ⊤)

@[reducible] noncomputable def schemesCurvesDef_2 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) : Algebra k (X.presheaf.stalk x) :=
  (schemeDef_52 k p x).toAlgebra

theorem schemes_curves_eq_of_scheme_lem_1008 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) :
    @algebraMap k (X.presheaf.stalk x) _ _ (schemesCurvesDef_2 k p x) = schemeDef_52 k p x :=
  rfl

theorem schemes_curves_eq_of_scheme_lem_112 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (schemeDef_282 k p U) = schemeDef_52 k p x := by
  have hle : U ≤ (⊤ : X.Opens) := le_top
  have key : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ U x hx
      = X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x) := by
    simp
  have artin_galois_eq_lem_4406 : (X.presheaf.germ U x hx).hom.comp (X.presheaf.map (homOfLE hle).op).hom
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom := by
    rw [← CommRingCat.hom_comp, key]
  show (X.presheaf.germ U x hx).hom.comp (schemeDef_282 k p U)
      = (X.presheaf.germ (⊤ : X.Opens) x (Opens.mem_top x)).hom.comp (schemeDef_282 k p ⊤)
  rw [← artin_galois_eq_lem_4406, RingHom.comp_assoc, schemes_curves_eq_of_scheme_lem_606 k p hle]

theorem schemes_curves_eq_of_scheme_lem_152 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U) (a : k) :
    (X.presheaf.germ U x hx).hom (schemeDef_282 k p U a) = schemeDef_52 k p x a :=
  DFunLike.congr_fun (schemes_curves_eq_of_scheme_lem_112 k p U x hx) a

theorem schemes_curves_prop_of_scheme_lem_828 (k : Type u) [CommRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (x : X) (hx : x ∈ U)
    [Algebra k Γ(X, U)] [Algebra k (X.presheaf.stalk x)] [Algebra Γ(X, U) (X.presheaf.stalk x)]
    (hU : algebraMap k Γ(X, U) = schemeDef_282 k p U)
    (h_step_hyp_11550 : algebraMap k (X.presheaf.stalk x) = schemeDef_52 k p x)
    (h_step_hyp_46676 : algebraMap Γ(X, U) (X.presheaf.stalk x) = (X.presheaf.germ U x hx).hom) :
    IsScalarTower k Γ(X, U) (X.presheaf.stalk x) := by
  refine IsScalarTower.of_algebraMap_eq' ?_
  rw [h_step_hyp_11550, h_step_hyp_46676, hU, schemes_curves_eq_of_scheme_lem_112]

theorem schemes_curves_eq_of_ideal_scheme_lem_70 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) :
    IsIdealPrimeAbsExistsPred4 (idealIdealSchemeDef_22 k p I) x =
      @idealIdealDef_28 k _ _ _ (schemesCurvesDef_2 k p x) (IsIdealPrimeAbsExistsPred4 I x) := by
  rcases isEmpty_or_nonempty {U : X.affineOpens // x ∈ U.1.1} with hE | ⟨⟨U, hx⟩⟩
  · have h1 : ∀ J : X.IdealSheafData, IsIdealPrimeAbsExistsPred4 J x = ⊥ := fun J =>
      iSup_of_empty (fun U : {U : X.affineOpens // x ∈ U.1.1} =>
        Ideal.map (X.presheaf.germ U.1.1 x U.2).hom (J.ideal U.1))
    rw [h1 (idealIdealSchemeDef_22 k p I), h1 I]
    exact (@ideal_eq_lem_460 k _ _ _ (schemesCurvesDef_2 k p x)).symm
  · have hU : IsAffineOpen U.1 := U.2
    let mvpoly_poly_ne_zero_lem_258 : Algebra k Γ(X, U.1) := schemesCurvesDef_540 k p U.1
    let h_step_hyp_18222 : Algebra k (X.presheaf.stalk x) := schemesCurvesDef_2 k p x
    let artinGaloisDef_708 : Algebra Γ(X, U.1) (X.presheaf.stalk x) :=
      (X.presheaf.germ U.1 x hx).hom.toAlgebra
    have : IsScalarTower k Γ(X, U.1) (X.presheaf.stalk x) :=
      schemes_curves_prop_of_scheme_lem_828 k p U.1 x hx rfl rfl rfl
    have : Module.FinitePresentation Γ(X, U.1) (KaehlerDifferential k Γ(X, U.1)) :=
      schemes_curves_finite_of_scheme_lem_8 k p U rfl
    have h_step_hyp_522 : IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
    rw [ideal_eq_lem_140 (idealIdealSchemeDef_22 k p I) x U hx,
      ideal_eq_lem_140 I x U hx, schemes_curves_eq_of_ideal_scheme_lem_344]
    exact schemes_curves_prop_of_mvpoly_poly_lem_40 (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (I.ideal U)

theorem schemes_curves_eq_of_ideal_scheme_lem_1064 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (r : ℕ)
    (I : X.IdealSheafData) (x : X) :
    IsIdealPrimeAbsExistsPred4 (idealAbsDef_28 k p r I) x =
      @idealAbsDef_12 k _ _ _ (schemesCurvesDef_2 k p x) r (IsIdealPrimeAbsExistsPred4 I x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have h := schemes_curves_eq_of_ideal_scheme_lem_70 k p (idealAbsDef_28 k p r I) x
      rw [schemes_curves_eq_of_ideal_scheme_lem_434, h, ih, schemes_curves_eq_of_ideal_lem_148]

theorem schemes_curves_le_of_ideal_scheme_lem_100 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n : ℕ) (h : ((n + 1 : ℕ) : ℕ∞) ≤ idealIdealDef_62 I x) :
    (n : ℕ∞) ≤ idealIdealDef_62 (idealIdealSchemeDef_22 k p I) x := by
  rw [ideal_iff_lem_20] at h ⊢
  rw [schemes_curves_eq_of_ideal_scheme_lem_70 k p I x]
  have key := @schemes_curves_le_of_ideal_lem_116 k _ _ _ (schemesCurvesDef_2 k p x)
    (IsIdealPrimeAbsExistsPred4 I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + 1) h
  rwa [Nat.add_sub_cancel] at key

theorem schemes_curves_le_of_ideal_scheme_lem_174 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (x : X) (n r : ℕ) (h : ((n + r : ℕ) : ℕ∞) ≤ idealIdealDef_62 I x) :
    (n : ℕ∞) ≤ idealIdealDef_62 (idealAbsDef_28 k p r I) x := by
  rw [ideal_iff_lem_20] at h ⊢
  rw [schemes_curves_eq_of_ideal_scheme_lem_1064 k p r I x]
  have key := @schemes_curves_le_of_ideal_lem_34 k _ _ _ (schemesCurvesDef_2 k p x)
    (IsIdealPrimeAbsExistsPred4 I x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (n + r) r h
  rwa [Nat.add_sub_cancel] at key

theorem schemes_curves_subset_of_ideal_scheme_lem_4 (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (r m : ℕ) :
    IsIdealAbsIdealIffPred2 I m ⊆ IsIdealAbsIdealIffPred2 (idealAbsDef_28 k p r I) (m - r) := by
  rcases Nat.lt_or_ge m r with h | h
  · rw [show m - r = 0 from Nat.sub_eq_zero_of_le (le_of_lt h), ideal_supp_iff_lem_2]
    exact Set.subset_univ _
  · intro x hx
    rw [schemes_curves_iff_of_ideal_lem_38] at hx ⊢
    refine schemes_curves_le_of_ideal_scheme_lem_174 k p I x (m - r) r ?_
    rw [Nat.sub_add_cancel h]
    exact hx

private theorem schemes_curves_prop_lem_1364 (k : Type u) [CommRing k] (R : Type u)
    [CommRing R] [Algebra k R] (e : k ≃+* R) (he : ∀ x : k, e x = algebraMap k R x) :
    Algebra.FormallySmooth k R := by
  have : Algebra.FormallySmooth k k := inferInstance
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := e) (fun x => he x))

theorem schemes_curves_prop_of_scheme_lem_160 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) [Algebra k Γ(X, U)]
    (h : algebraMap k Γ(X, U) = schemeDef_282 k p U) :
    Algebra.FormallySmooth k Γ(X, U) := by
  have hQ : RingHom.Smooth (p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (schemes_curves_le_of_scheme_lem_28 k p U)
  let h_step_hyp_10632 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have : Algebra.FormallySmooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hS.formallySmooth
  let h_step_hyp_34 : Algebra k Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom.toAlgebra
  have : Algebra.FormallySmooth k Γ(Spec (CommRingCat.of k), ⊤) :=
    schemes_curves_prop_lem_1364 k Γ(Spec (CommRingCat.of k), ⊤)
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv (fun _ => rfl)
  have : IsScalarTower k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    IsScalarTower.of_algebraMap_eq' (h.trans rfl)
  exact Algebra.FormallySmooth.comp k Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U)

private theorem schemes_curves_prop_of_scheme_lem_388 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (U : X.Opens)
    (hU : IsAffineOpen U) : IsNoetherianRing Γ(X, U) := by
  have : IsNoetherianRing k := inferInstance
  have hQ : RingHom.Smooth (p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U)).hom :=
    (AlgebraicGeometry.smooth_iff p).mp ‹AlgebraicGeometry.Smooth p›
      (isAffineOpen_top (Spec (CommRingCat.of k))) hU (schemes_curves_le_of_scheme_lem_28 k p U)
  let h_step_hyp_10632 : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) :=
    (p.appLE ⊤ U (schemes_curves_le_of_scheme_lem_28 k p U)).hom.toAlgebra
  have hS : Algebra.Smooth Γ(Spec (CommRingCat.of k), ⊤) Γ(X, U) := hQ
  have e : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  have : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) :=
    isNoetherianRing_of_surjective k (↥Γ(Spec (CommRingCat.of k), ⊤)) e.toRingHom e.surjective
  obtain ⟨n, f, hf, -⟩ := hS.finitePresentation
  exact isNoetherianRing_of_surjective
    (MvPolynomial (Fin n) (↥Γ(Spec (CommRingCat.of k), ⊤))) (↥Γ(X, U)) f.toRingHom hf

theorem schemes_curves_prop_of_scheme_lem_224 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    IsNoetherianRing (X.presheaf.stalk x) := by
  have : IsLocallyNoetherian X := ⟨fun U => schemes_curves_prop_of_scheme_lem_388 k p U.1 U.2⟩
  infer_instance

private theorem schemes_curves_mem_of_scheme_lem_38 (X : Scheme.{u}) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U :=
  ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange, X.affineCover.covers x,
    isAffineOpen_opensRange _⟩

theorem schemes_curves_prop_of_scheme_lem_794 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    @Algebra.FormallySmooth k _ _ _ (schemesCurvesDef_2 k p x) := by
  obtain ⟨U, hxU, hU⟩ := schemes_curves_mem_of_scheme_lem_38 X x
  let polynomial_rings_prop_of_matrix_det_lem_4 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  let h_step_hyp_48166 : Algebra k (X.presheaf.stalk x) := schemesCurvesDef_2 k p x
  let h_step_hyp_31198 : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have h_step_hyp_48290 : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    schemes_curves_prop_of_scheme_lem_828 k p U x hxU rfl rfl rfl
  have h_step_hyp_13534 : Algebra.FormallySmooth k Γ(X, U) := schemes_curves_prop_of_scheme_lem_160 k p U hU rfl
  have h_step_hyp_51290 : IsLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  have h_step_hyp_24510 : Algebra.FormallySmooth Γ(X, U) (X.presheaf.stalk x) :=
    Algebra.FormallySmooth.of_isLocalization (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
  exact Algebra.FormallySmooth.comp k Γ(X, U) (X.presheaf.stalk x)

private theorem schemes_curves_finite_lem_50 (k A B : Type u) [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Submonoid A) [IsLocalization M B]
    (hfin : Module.Finite A (KaehlerDifferential k A)) :
    Module.Finite B (KaehlerDifferential k B) := by
  have := hfin
  have : IsLocalizedModule M (KaehlerDifferential.map k k A B) := inferInstance
  have hbc : IsBaseChange B (KaehlerDifferential.map k k A B) :=
    IsLocalizedModule.isBaseChange M B (KaehlerDifferential.map k k A B)
  have : Module.Finite B (TensorProduct A B (KaehlerDifferential k A)) := inferInstance
  exact Module.Finite.equiv hbc.equiv

theorem schemes_curves_prop_of_scheme_lem_394 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := schemesCurvesDef_2 k p x
    Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let h_step_hyp_48166 : Algebra k (X.presheaf.stalk x) := schemesCurvesDef_2 k p x
  show Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x))
  obtain ⟨U, hxU, h_step_hyp_37136⟩ := schemes_curves_mem_of_scheme_lem_38 X x
  let h_step_hyp_10632 : Algebra k Γ(X, U) := schemesCurvesDef_540 k p U
  let h_step_hyp_31198 : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) (X.presheaf.stalk x) :=
    schemes_curves_prop_of_scheme_lem_828 k p U x hxU rfl rfl rfl
  have : IsLocalization (h_step_hyp_37136.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := h_step_hyp_37136.isLocalization_stalk ⟨x, hxU⟩
  have : Module.FinitePresentation Γ(X, U) (KaehlerDifferential k Γ(X, U)) :=
    schemes_curves_finite_of_scheme_lem_8 k p ⟨U, h_step_hyp_37136⟩ rfl
  exact schemes_curves_finite_lem_50 k Γ(X, U) (X.presheaf.stalk x)
    (h_step_hyp_37136.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl inferInstance

private theorem schemes_curves_prop_lem_1378 (k : Type u) [Field k] (A : Type u)
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A] [Algebra.FormallySmooth k A]
    [Module.Finite A (KaehlerDifferential k A)] :
    Module.Free A (KaehlerDifferential k A) := by
  have _h1 : Module.FinitePresentation A (KaehlerDifferential k A) :=
    Module.finitePresentation_of_finite ..
  have _h2 : Module.Projective A (KaehlerDifferential k A) := inferInstance
  have h_step_hyp_16030 : Module.Flat A (KaehlerDifferential k A) := inferInstance
  exact Module.free_of_flat_of_isLocalRing

theorem schemes_curves_prop_of_scheme_lem_300 (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X) :
    letI := schemesCurvesDef_2 k p x
    Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) := by
  let h_step_hyp_18222 : Algebra k (X.presheaf.stalk x) := schemesCurvesDef_2 k p x
  have h_le_hyp_13532 : IsNoetherianRing (X.presheaf.stalk x) := schemes_curves_prop_of_scheme_lem_224 k p x
  have h_step_hyp_4774 : Algebra.FormallySmooth k (X.presheaf.stalk x) := schemes_curves_prop_of_scheme_lem_794 k p x
  have h_finite_hyp_132 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    schemes_curves_prop_of_scheme_lem_394 k p x
  exact schemes_curves_prop_lem_1378 k (X.presheaf.stalk x)

theorem schemes_curves_prop_of_scheme_lem_448 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (x : X) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit ((n : ℕ) : X.presheaf.stalk x) := by
  have coeff_ne_zero_of_val_lem : ((n : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk : IsUnit ((n : ℕ) : k) := IsUnit.mk0 _ coeff_ne_zero_of_val_lem
  have h := hk.map (schemeDef_52 k p x)
  rwa [map_natCast] at h

private theorem schemes_curves_prop_of_inj_lem_8 (k : Type u) [Field k] [CharZero k] (L : Type u)
    [Field L] [Algebra k L] (A₀ : Type u) [CommRing A₀] [IsDomain A₀] [Algebra k A₀] [Algebra A₀ L]
    [IsScalarTower k A₀ L] [Algebra.FormallySmooth k A₀] [Algebra.IsAlgebraic A₀ L]
    (hinj : Function.Injective (algebraMap A₀ L)) :
    Algebra.FormallySmooth k L := by
  have hunit : ∀ y : nonZeroDivisors A₀, IsUnit (algebraMap A₀ L y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr (fun hy => ?_)
    have h0 : (y : A₀) = 0 := hinj (by rw [hy, map_zero])
    exact nonZeroDivisors.coe_ne_zero y h0
  let h_step_hyp_8552 : Algebra (FractionRing A₀) L := (IsLocalization.lift hunit).toAlgebra
  have h_step_hyp_25124 : IsScalarTower k A₀ (FractionRing A₀) := inferInstance
  have h_step_hyp_54858 : IsScalarTower A₀ (FractionRing A₀) L :=
    IsScalarTower.of_algebraMap_eq (fun a => (IsLocalization.lift_eq hunit a).symm)
  have h_step_hyp_29634 : IsScalarTower k (FractionRing A₀) L := by
    refine IsScalarTower.of_algebraMap_eq (fun c => ?_)
    rw [IsScalarTower.algebraMap_apply k A₀ (FractionRing A₀) c,
      ← IsScalarTower.algebraMap_apply A₀ (FractionRing A₀) L,
      ← IsScalarTower.algebraMap_apply k A₀ L]
  have h_step_hyp_11160 : Algebra.FormallySmooth A₀ (FractionRing A₀) :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors A₀)
  have h_step_hyp_34438 : Algebra.FormallySmooth k (FractionRing A₀) :=
    Algebra.FormallySmooth.comp k A₀ (FractionRing A₀)
  have h_step_hyp_16212 : CharZero (FractionRing A₀) :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap k (FractionRing A₀)))
  have h_step_hyp_57432 : Algebra.IsAlgebraic (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    obtain ⟨q, polynomial_rings_eq_lem_1442, hqa⟩ := (Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic A₀ a)
    refine ⟨q.map (algebraMap A₀ (FractionRing A₀)), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff
        (IsFractionRing.injective A₀ (FractionRing A₀))).mpr polynomial_rings_eq_lem_1442
    · rw [Polynomial.aeval_map_algebraMap]
      exact hqa
  have h_separable_hyp_16 : Algebra.IsSeparable (FractionRing A₀) L := by
    refine ⟨fun a => ?_⟩
    exact (minpoly.irreducible
      ((Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic (FractionRing A₀) a).isIntegral)).separable
  have h_step_hyp_34194 : Algebra.FormallyEtale (FractionRing A₀) L :=
    Algebra.FormallyEtale.of_isSeparable ..
  have h_step_hyp_14146 : Algebra.FormallySmooth (FractionRing A₀) L := inferInstance
  exact Algebra.FormallySmooth.comp k (FractionRing A₀) L

private theorem schemes_curves_prop_lem_1366 (k : Type u) [Field k] [CharZero k]
    (L : Type u) [Field L] [Algebra k L] {ι : Type u} {x : ι → L}
    (hx : IsTranscendenceBasis k x) : Algebra.FormallySmooth k L := by
  have hai : AlgebraicIndependent k x := hx.1
  have h_step_hyp_26112 : Algebra.FormallySmooth k ↥(Algebra.adjoin k (Set.range x)) :=
    Algebra.FormallySmooth.of_equiv hai.aevalEquiv
  have h_step_hyp_41218 : Algebra.IsAlgebraic ↥(Algebra.adjoin k (Set.range x)) L := hx.isAlgebraic
  have h_step_hyp_23320 : IsDomain ↥(Algebra.adjoin k (Set.range x)) := inferInstance
  exact schemes_curves_prop_of_inj_lem_8 k L ↥(Algebra.adjoin k (Set.range x))
    (fun a b h => Subtype.ext h)

private theorem schemes_curves_prop_lem_440 (k : Type u) [Field k] [CharZero k] (L : Type u) [Field L]
    [Algebra k L] : Algebra.FormallySmooth k L := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k L
  exact schemes_curves_prop_lem_1366 k L hB

theorem schemes_curves_prop_of_scheme_lem_882 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (x : X)
    [Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x))]
    (_h : algebraMap k (IsLocalRing.ResidueField (X.presheaf.stalk x)) =
      (IsLocalRing.residue (X.presheaf.stalk x)).comp (schemeDef_52 k p x)) :
    Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
  schemes_curves_prop_lem_440 k (IsLocalRing.ResidueField (X.presheaf.stalk x))

theorem schemes_curves_eq_of_ideal_scheme_lem_842 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (x : X) {r : ℕ} (hr : idealIdealDef_62 I x = (r : ℕ∞)) {j : ℕ} (hj : j ≤ r) :
    idealIdealDef_62 (idealAbsDef_28 k p j I) x = ((r - j : ℕ) : ℕ∞) := by
  let h_step_hyp_18222 : Algebra k (X.presheaf.stalk x) := schemesCurvesDef_2 k p x
  have h_le_hyp_13532 : IsNoetherianRing (X.presheaf.stalk x) := schemes_curves_prop_of_scheme_lem_224 k p x
  have h_step_hyp_4774 : Algebra.FormallySmooth k (X.presheaf.stalk x) := schemes_curves_prop_of_scheme_lem_794 k p x
  have h_finite_hyp_132 : Module.Finite (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    schemes_curves_prop_of_scheme_lem_394 k p x
  have h_step_hyp_28688 : Module.Free (X.presheaf.stalk x) (KaehlerDifferential k (X.presheaf.stalk x)) :=
    schemes_curves_prop_of_scheme_lem_300 k p x
  let h_step_hyp_58110 : Algebra k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    ((IsLocalRing.residue (X.presheaf.stalk x)).comp (schemeDef_52 k p x)).toAlgebra
  have h_step_hyp_48290 : IsScalarTower k (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have h_step_hyp_19158 : Algebra.FormallySmooth k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    schemes_curves_prop_of_scheme_lem_882 k p x rfl
  obtain ⟨h, y, δ, h_mem_hyp_2074, hδ⟩ := matrix_linear_eq_of_ideal_lem_56 k (X.presheaf.stalk x)
  have hI' : IsIdealAbsIdealIffPred4 (IsIdealPrimeAbsExistsPred4 I x) = (r : ℕ∞) := by
    rw [← schemes_curves_eq_of_ideal_lem_52]; exact hr
  rw [schemes_curves_eq_of_ideal_lem_52, schemes_curves_eq_of_ideal_scheme_lem_1064 k p j I x]
  exact matrix_linear_eq_of_ideal_lem_68 k y δ hδ h_mem_hyp_2074
    (fun n hn => schemes_curves_prop_of_scheme_lem_448 k p x hn) hI' hj

private theorem ideal_abs_scheme_lt_lem (a : ℕ∞) : a = ⊤ ∨ ∃ n : ℕ, a = (n : ℕ∞) := by
  rcases eq_or_ne a ⊤ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨a.toNat, (ENat.natCast_toNat h).symm⟩

theorem schemes_curves_eq_of_ideal_scheme_lem_612 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    {r m : ℕ} (h : r < m) :
    IsIdealAbsIdealIffPred2 (idealAbsDef_28 k p r I) (m - r) = IsIdealAbsIdealIffPred2 I m := by
  refine Set.Subset.antisymm ?_ (schemes_curves_subset_of_ideal_scheme_lem_4 k p I r m)
  intro x hx
  rw [schemes_curves_iff_of_ideal_lem_38] at hx ⊢
  rcases ideal_abs_scheme_lt_lem (idealIdealDef_62 I x) with htop | ⟨n, hn⟩
  · rw [htop]
    exact le_top
  · rcases Nat.lt_or_ge n r with hnr | hrn
    · exfalso
      have witt_subspace_eq_zero_lem_174 : idealIdealDef_62 (idealAbsDef_28 k p n I) x = ((n - n : ℕ) : ℕ∞) :=
        schemes_curves_eq_of_ideal_scheme_lem_842 k p I x hn le_rfl
      simp only [Nat.sub_self, Nat.cast_zero] at witt_subspace_eq_zero_lem_174
      have hsplit : r - n + n = r := by omega
      have matrix_linear_le_lem_250 : idealAbsDef_28 k p (r - n + n) I =
          idealAbsDef_28 k p (r - n) (idealAbsDef_28 k p n I) :=
        schemes_curves_eq_of_ideal_scheme_lem_680 k p (r - n) n I
      rw [hsplit] at matrix_linear_le_lem_250
      have hle : idealAbsDef_28 k p n I ≤ idealAbsDef_28 k p r I := by
        rw [matrix_linear_le_lem_250]
        exact schemes_curves_le_of_ideal_scheme_lem_76 k p (r - n) (idealAbsDef_28 k p n I)
      have h1 : idealIdealDef_62 (idealAbsDef_28 k p r I) x ≤ 0 := by
        have h2 := schemes_curves_le_of_ideal_lem_88 hle x
        rwa [witt_subspace_eq_zero_lem_174] at h2
      have h3 : ((m - r : ℕ) : ℕ∞) ≤ 0 := le_trans hx h1
      have h4 : m - r ≤ 0 := by exact_mod_cast h3
      omega
    · have key : idealIdealDef_62 (idealAbsDef_28 k p r I) x = ((n - r : ℕ) : ℕ∞) :=
        schemes_curves_eq_of_ideal_scheme_lem_842 k p I x hn hrn
      rw [key] at hx
      have hmn : m - r ≤ n - r := by exact_mod_cast hx
      have hmn' : m ≤ n := by omega
      rw [hn]
      exact_mod_cast hmn'

theorem supp_eq_of_ideal_scheme_lem_4 (k : Type u) [Field k] [CharZero k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (I : X.IdealSheafData) {m : ℕ} (hm : 1 ≤ m) :
    ((idealAbsDef_28 k p (m - 1) I).support : Set X) = IsIdealAbsIdealIffPred2 I m := by
  have h1 : m - 1 < m := by omega
  have h2 : m - (m - 1) = 1 := by omega
  have h3 := schemes_curves_eq_of_ideal_scheme_lem_612 k p I (r := m - 1) (m := m) h1
  rw [h2] at h3
  rw [← h3]
  ext x
  exact (supp_iff_of_ideal_lem_2 (idealAbsDef_28 k p (m - 1) I) x).symm

theorem closed_prop_of_ideal_scheme_lem (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) : IsClosed (IsIdealAbsIdealIffPred2 I m) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [ideal_supp_iff_lem_2]
    exact isClosed_univ
  · have hm1 : 1 ≤ m := by omega
    rw [← supp_eq_of_ideal_scheme_lem_4           k p I hm1]
    exact (idealAbsDef_28          k p (m - 1) I).support.2

private theorem schemes_curves_eq_of_ideal_supp_lem_32 {X : Scheme.{u}} (J : X.IdealSheafData)
    (matrix_eq_zero_lem_168 : (J.support : Set X) = (∅ : Set X)) (U : X.affineOpens) :
    J.ideal U = ⊤ := by
  have hcover : (⨆ f : (J.ideal U : Set Γ(X, U.1)), X.basicOpen (f : Γ(X, U.1))) = U.1 := by
    refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, U.1))) ?_
    rw [SetLike.le_def]
    intro x hxU
    have hxs : x ∉ J.support := by
      intro hc
      have hmem : x ∈ (J.support : Set X) := hc
      rw [matrix_eq_zero_lem_168] at hmem
      simp at hmem
    have hnle : ¬ IsIdealPrimeAbsExistsPred4 J x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := fun hc =>
      hxs ((ideal_supp_iff_lem J x).mpr hc)
    rw [ideal_eq_lem_140 J x U hxU, Ideal.map_le_iff_le_comap,
      SetLike.not_le_iff_exists] at hnle
    obtain ⟨a, ha, matrix_linear_eq_lem_2406⟩ := hnle
    have hbo : x ∈ X.basicOpen a := by
      refine (X.mem_basicOpen a x hxU).mpr ?_
      by_contra hc
      exact matrix_linear_eq_lem_2406 (Ideal.mem_comap.mpr ((IsLocalRing.mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr hc)))
    exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hbo⟩
  have h_mem_hyp_2074 := (IsAffineOpen.iSup_basicOpen_eq_self_iff U.2).mp hcover
  rwa [Ideal.span_eq] at h_mem_hyp_2074

theorem schemes_curves_eq_of_ideal_scheme_lem_500 (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (I : X.IdealSheafData)
    (m : ℕ) (h : IsIdealAbsIdealIffPred2 I (m + 1) = (∅ : Set X)) :
    idealAbsDef_28 k p m I = ⊤ := by
  have hsupp : ((idealAbsDef_28 k p m I).support : Set X) = (∅ : Set X) := by
    have h2 := supp_eq_of_ideal_scheme_lem_4 k p I (m := m + 1) (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at h2
    exact h2.trans h
  refine le_antisymm le_top ?_
  intro U
  rw [schemes_curves_eq_of_ideal_supp_lem_32 (idealAbsDef_28 k p m I) hsupp U]
  exact le_top

end SchemesCurvesNs936
