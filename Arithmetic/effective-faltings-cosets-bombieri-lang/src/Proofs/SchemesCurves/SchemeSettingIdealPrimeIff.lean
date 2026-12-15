module
public import Proofs.SchemesCurves.SchemeSettingIdealLe70

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma ideal_prime_iff_lem_22 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma schemes_curves_prop_of_mvpoly_poly_lem_38 {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0) :
    Nontrivial (Away mvpolyPolySubmoduleDef_20 f) := by
  have := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hf)
  refine ⟨⟨0, 1, fun h ↦ ?_⟩⟩
  have h' := congrArg HomogeneousLocalization.val h
  rw [val_zero, val_one] at h'
  exact zero_ne_one h'

private lemma schemes_curves_nonempty_of_mvpoly_poly_lem_2 {f : MvPolynomial (Fin 2) ℚ} {m : ℕ} (hf : f ∈ mvpolyPolySubmoduleDef_20 m)
    (hm : 0 < m) (core_arithmetic_eq_zero_lem_46 : f ≠ 0) : Nonempty (Proj.basicOpen mvpolyPolySubmoduleDef_20 f) := by
  have := schemes_curves_prop_of_mvpoly_poly_lem_38 core_arithmetic_eq_zero_lem_46
  have hU := Proj.isAffineOpen_basicOpen mvpolyPolySubmoduleDef_20 f hf hm
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away mvpolyPolySubmoduleDef_20 f)) := inferInstance
  exact ⟨⟨_, ideal_prime_iff_lem_22 hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway mvpolyPolySubmoduleDef_20 f hf hm).inv.hom q)⟩⟩

private lemma schemes_curves_eq_lem_1614 (i : Fin 2) : Nonempty (coreArithmeticDef_2152 i) :=
  schemes_curves_nonempty_of_mvpoly_poly_lem_2 (mvpoly_poly_mem_lem_104 i) one_pos (X_ne_zero i)

private noncomputable def matrixLinearDef_1256 [IsIntegral mvpolyPolySchemeDef_2] (i : Fin 2) :
    Away mvpolyPolySubmoduleDef_20 (X i) →+* mvpolyPolySchemeDef_2.functionField :=
  haveI := schemes_curves_eq_lem_1614 i
  (mvpolyPolySchemeDef_2.germToFunctionField (coreArithmeticDef_2152 i)).hom.comp
    (Proj.awayToSection mvpolyPolySubmoduleDef_20 (X i)).hom

private noncomputable def mvpolyPolyDef_1100 (i j : Fin 2) : Away mvpolyPolySubmoduleDef_20 (X i) :=
  Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) 1 (X j) (by simpa using mvpoly_poly_mem_lem_104 j)

private lemma schemes_curves_eq_lem_3134 [IsIntegral mvpolyPolySchemeDef_2] [Nonempty (coreArithmeticDef_2152 0)] :
    schemesCurvesDef_108 = matrixLinearDef_1256 0 (mvpolyPolyDef_1100 0 1) := rfl

private lemma mvpoly_poly_mem_lem_124 : Nonempty (Proj.basicOpen mvpolyPolySubmoduleDef_20 (X 0 * X 1)) :=
  schemes_curves_nonempty_of_mvpoly_poly_lem_2 (SetLike.mul_mem_graded (mvpoly_poly_mem_lem_104 0) (mvpoly_poly_mem_lem_104 1))
    (by norm_num) (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1))

private lemma schemes_curves_prop_of_mvpoly_poly_lem_84 [IsIntegral mvpolyPolySchemeDef_2] (i : Fin 2)
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ mvpolyPolySubmoduleDef_20 1) (hx : X 0 * X 1 = X i * g)
    (a : Away mvpolyPolySubmoduleDef_20 (X i)) :
    haveI := mvpoly_poly_mem_lem_124
    matrixLinearDef_1256 i a = mvpolyPolySchemeDef_2.germToFunctionField (Proj.basicOpen mvpolyPolySubmoduleDef_20 (X 0 * X 1))
      (Proj.awayToSection mvpolyPolySubmoduleDef_20 (X 0 * X 1) (awayMap mvpolyPolySubmoduleDef_20 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection mvpolyPolySubmoduleDef_20 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [matrixLinearDef_1256, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma schemes_curves_prop_lem_108 :
    awayMap mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 1) (x := X 0 * X 1) rfl (mvpolyPolyDef_1100 0 1) *
      awayMap mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 0) (x := X 0 * X 1) (mul_comm _ _)
        (mvpolyPolyDef_1100 1 0) = 1 := by
  apply val_injective
  rw [val_mul, mvpolyPolyDef_1100, mvpolyPolyDef_1100, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private instance h_step_hyp_35602 (x : mvpolyPolySchemeDef_2) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma ideal_mem_lem_168 (i j : Fin 2) (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 i) :
    Proj.stalkIso' mvpolyPolySubmoduleDef_20 x (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 i) x hx
      (Proj.awayToSection mvpolyPolySubmoduleDef_20 (X i) (mvpolyPolyDef_1100 i j))) =
      mapId mvpolyPolySubmoduleDef_20 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (mvpolyPolyDef_1100 i j) :=
  Proj.stalkIso'_germ mvpolyPolySubmoduleDef_20 _ x hx _

private lemma ideal_prop_lem_72 (i j : Fin 2) (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 i)
    (h : IsUnit (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 i) x hx
      (Proj.awayToSection mvpolyPolySubmoduleDef_20 (X i) (mvpolyPolyDef_1100 i j)))) :
    X j ∉ x.asHomogeneousIdeal := by
  have h1 : IsUnit (mapId mvpolyPolySubmoduleDef_20 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (mvpolyPolyDef_1100 i j)) := by
    convert h.map (Proj.stalkIso' mvpolyPolySubmoduleDef_20 x) using 1
    exact (ideal_mem_lem_168 i j x hx).symm
  replace h1 :=
    (isUnit_iff_isUnit_val (𝒜 := mvpolyPolySubmoduleDef_20) (𝔭 := x.asHomogeneousIdeal.toIdeal) _).2 h1
  have h2 : (mapId mvpolyPolySubmoduleDef_20 (Submonoid.powers_le.mpr
        (show X i ∈ x.asHomogeneousIdeal.toIdeal.primeCompl from hx)) (mvpolyPolyDef_1100 i j)).val =
      IsLocalization.mk' (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) (X j)
        (⟨X i ^ 1, by simpa using hx⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  rw [h2, IsLocalization.AtPrime.isUnit_mk'_iff] at h1
  exact h1

private lemma schemes_curves_eq_lem_2888 [IsIntegral mvpolyPolySchemeDef_2] :
    matrixLinearDef_1256 0 (mvpolyPolyDef_1100 0 1) * matrixLinearDef_1256 1 (mvpolyPolyDef_1100 1 0) = 1 := by
  have := mvpoly_poly_mem_lem_124
  rw [schemes_curves_prop_of_mvpoly_poly_lem_84 0 (mvpoly_poly_mem_lem_104 1) rfl,
    schemes_curves_prop_of_mvpoly_poly_lem_84 1 (mvpoly_poly_mem_lem_104 0) (mul_comm _ _), ← map_mul, ← map_mul,
    schemes_curves_prop_lem_108, map_one, map_one]

private lemma schemes_curves_eq_lem_3220 [IsIntegral mvpolyPolySchemeDef_2] [Nonempty (coreArithmeticDef_2152 0)] :
    schemesCurvesDef_108⁻¹ = matrixLinearDef_1256 1 (mvpolyPolyDef_1100 1 0) := by
  rw [schemes_curves_eq_lem_3134]
  exact (eq_inv_of_mul_eq_one_right schemes_curves_eq_lem_2888).symm

theorem schemes_curves_mem_lem_234 : IsSchemesCurvesIffPred12 := by
  intro _ _ x
  have hreg : ∀ (i j : Fin 2) (hx : x ∈ coreArithmeticDef_2152 i),
      algebraMap (mvpolyPolySchemeDef_2.presheaf.stalk x) mvpolyPolySchemeDef_2.functionField
        (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 i) x hx
          (Proj.awayToSection mvpolyPolySubmoduleDef_20 (X i) (mvpolyPolyDef_1100 i j))) =
        matrixLinearDef_1256 i (mvpolyPolyDef_1100 i j) := by
    intro i j hx
    have := schemes_curves_eq_lem_1614 i
    exact Scheme.algebraMap_germ_eq_germToFunctionField (X := mvpolyPolySchemeDef_2) hx _
  have key : ∀ (i j : Fin 2) (hx : x ∈ coreArithmeticDef_2152 i) (a : mvpolyPolySchemeDef_2.presheaf.stalk x),
      algebraMap (mvpolyPolySchemeDef_2.presheaf.stalk x) mvpolyPolySchemeDef_2.functionField a *
        matrixLinearDef_1256 i (mvpolyPolyDef_1100 i j) = 1 → X j ∉ x.asHomogeneousIdeal := by
    intro i j hx a ha
    apply ideal_prop_lem_72 i j x hx
    refine isUnit_iff_exists_inv.2 ⟨a, ?_⟩
    apply IsFractionRing.injective (mvpolyPolySchemeDef_2.presheaf.stalk x) mvpolyPolySchemeDef_2.functionField
    rw [map_mul, hreg, map_one, mul_comm, ha]
  rw [schemes_curves_eq_lem_3220, schemes_curves_eq_lem_3134]
  refine ⟨⟨fun hx => ⟨_, hreg 0 1 hx⟩, ?_⟩, ⟨fun hx => ⟨_, hreg 1 0 hx⟩, ?_⟩⟩
  · rintro ⟨a, ha⟩
    by_contra hx0
    have hx1 := (ideal_le_lem_70 x).resolve_left hx0
    exact hx0 (key 1 0 hx1 a (by rw [ha]; exact schemes_curves_eq_lem_2888))
  · rintro ⟨a, ha⟩
    by_contra hx1
    have hx0 := (ideal_le_lem_70 x).resolve_right hx1
    exact hx1 (key 0 1 hx0 a (by rw [ha, mul_comm]; exact schemes_curves_eq_lem_2888))

end Arithmetic2.V.SchemeSetting
