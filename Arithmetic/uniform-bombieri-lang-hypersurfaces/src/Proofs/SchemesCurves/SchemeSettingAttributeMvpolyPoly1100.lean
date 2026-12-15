module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

section

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

private noncomputable def mvpolyPolyDef_1100 (i j : Fin 2) : Away mvpolyPolySubmoduleDef_20 (X i) :=
  Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) 1 (X j) (by simpa using mvpoly_poly_mem_lem_104 j)

private noncomputable def schemesCurvesDef_694 (i : Fin 2) : ℚ →+* Away mvpolyPolySubmoduleDef_20 (X i) :=
  (algebraMap (mvpolyPolySubmoduleDef_20 0) (Away mvpolyPolySubmoduleDef_20 (X i))).comp (algebraMap ℚ (mvpolyPolySubmoduleDef_20 0))

private noncomputable def mvpolyPolyDef_758 (i : Fin 2) : Polynomial ℚ →+* Away mvpolyPolySubmoduleDef_20 (X i) :=
  Polynomial.eval₂RingHom (schemesCurvesDef_694 i) (mvpolyPolyDef_1100 i (i + 1))

private noncomputable def mvpolyPolyDef_462 (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* Polynomial ℚ :=
  eval₂Hom Polynomial.C fun k ↦ if k = i then 1 else Polynomial.X

private noncomputable def mvpolyPolyDef_1054 (i : Fin 2) :
    Localization.Away (X i : MvPolynomial (Fin 2) ℚ) →+* Polynomial ℚ :=
  IsLocalization.Away.lift (X i) (g := mvpolyPolyDef_462 i) (by simp [mvpolyPolyDef_462])

private lemma schemes_curves_eq_of_poly_lem (i : Fin 2) (p : Polynomial ℚ) :
    mvpolyPolyDef_1054 i (algebraMap _ _ (mvpolyPolyDef_758 i p)) = p := by
  have key : (mvpolyPolyDef_1054 i).comp ((algebraMap (Away mvpolyPolySubmoduleDef_20 (X i))
      (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))).comp (mvpolyPolyDef_758 i)) =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext' (RingHom.ext_rat _ _) ?_
    have h := IsLocalization.mk'_spec (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
      (X (i + 1)) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) ℚ))
    have h2 := congrArg (mvpolyPolyDef_1054 i) h
    simp only [map_mul, mvpolyPolyDef_1054, IsLocalization.Away.lift_eq] at h2
    simp only [RingHom.coe_comp, Function.comp_apply, mvpolyPolyDef_758, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, HomogeneousLocalization.algebraMap_apply, mvpolyPolyDef_1100, Away.val_mk,
      Localization.mk_eq_mk', RingHom.id_apply, mvpolyPolyDef_1054]
    fin_cases i <;> simpa [mvpolyPolyDef_462] using h2
  exact RingHom.congr_fun key p

private lemma inj_eq_lem_136 (i : Fin 2) : Function.Injective (mvpolyPolyDef_758 i) :=
  Function.LeftInverse.injective (g := fun y ↦ mvpolyPolyDef_1054 i (algebraMap _ _ y))
    (schemes_curves_eq_of_poly_lem i)

private lemma mvpoly_poly_coeff_eq_lem_98 (r : mvpolyPolySubmoduleDef_20 0) :
    r = algebraMap ℚ (mvpolyPolySubmoduleDef_20 0) ((r : MvPolynomial (Fin 2) ℚ).coeff 0) := by
  apply Subtype.ext
  have h : (r : MvPolynomial (Fin 2) ℚ).totalDegree = 0 :=
    (totalDegree_zero_iff_isHomogeneous _).2 r.2
  rw [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
  exact totalDegree_eq_zero_iff_eq_C.1 h

private lemma mvpoly_poly_eq_lem_2436 :
    Algebra.adjoin (mvpolyPolySubmoduleDef_20 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p ↦ ?_
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : MvPolynomial (Fin 2) ℚ) ∈ mvpolyPolySubmoduleDef_20 0 := isHomogeneous_C _ c
    exact Subalgebra.algebraMap_mem _ (⟨C c, hc⟩ : mvpolyPolySubmoduleDef_20 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p n hp => exact mul_mem hp (Algebra.subset_adjoin ⟨n, rfl⟩)

private lemma prod_eq_of_mvpoly_poly_lem_38 (i j : Fin 2) (hij : i ≠ j) (a : ℕ) (polynomial_rings_eq_lem_3548 : Fin 2 → ℕ)
    (hai : ∑ k, polynomial_rings_eq_lem_3548 k • 1 = a • 1) (hmem : (∏ k, X k ^ polynomial_rings_eq_lem_3548 k : MvPolynomial (Fin 2) ℚ) ∈
      mvpolyPolySubmoduleDef_20 (a • 1)) :
    Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) a (∏ k, X k ^ polynomial_rings_eq_lem_3548 k) hmem =
      mvpolyPolyDef_1100 i j ^ polynomial_rings_eq_lem_3548 j := by
  apply val_injective
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
  rw [val_pow, mvpolyPolyDef_1100, Away.val_mk, Away.val_mk, Localization.mk_pow,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Fin.prod_univ_two, OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, pow_one]
  subst hai
  fin_cases i <;> fin_cases j <;> simp_all <;> ring

private lemma surj_ne_lem_2 (i : Fin 2) : Function.Surjective (mvpolyPolyDef_758 i) := by
  intro x
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have htop := Away.adjoin_mk_prod_pow_eq_top (mvpoly_poly_mem_lem_104 i) (Fin 2) X
    mvpoly_poly_eq_lem_2436 (fun _ ↦ 1) mvpoly_poly_mem_lem_104
  have hx : x ∈ Algebra.adjoin (mvpolyPolySubmoduleDef_20 0) _ := htop ▸ Algebra.mem_top
  change x ∈ (mvpolyPolyDef_758 i).range
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, polynomial_rings_eq_lem_3548, hai, _, rfl⟩ := hy
    rw [prod_eq_of_mvpoly_poly_lem_38 i (i + 1) hij a polynomial_rings_eq_lem_3548 hai]
    exact ⟨Polynomial.X ^ polynomial_rings_eq_lem_3548 (i + 1), by simp [mvpolyPolyDef_758]⟩
  | algebraMap r =>
    rw [mvpoly_poly_coeff_eq_lem_98 r]
    exact ⟨Polynomial.C ((r : MvPolynomial (Fin 2) ℚ).coeff 0), by simp [mvpolyPolyDef_758, schemesCurvesDef_694]⟩
  | add y z _ _ hy hz => exact add_mem hy hz
  | mul y z _ _ hy hz => exact mul_mem hy hz

private noncomputable def polyBijDef (i : Fin 2) : Polynomial ℚ ≃+* Away mvpolyPolySubmoduleDef_20 (X i) :=
  RingEquiv.ofBijective (mvpolyPolyDef_758 i) ⟨inj_eq_lem_136 i, surj_ne_lem_2 i⟩

private noncomputable def matrixLinearDef_1256 (i : Fin 2) :
    Away mvpolyPolySubmoduleDef_20 (X i) →+* mvpolyPolySchemeDef_2.functionField :=
  haveI := schemes_curves_eq_lem_3334 i
  (mvpolyPolySchemeDef_2.germToFunctionField (coreArithmeticDef_2152 i)).hom.comp
    (Proj.awayToSection mvpolyPolySubmoduleDef_20 (X i)).hom

private lemma schemes_curves_eq_lem_3134 : schemesCurvesDef_108 = matrixLinearDef_1256 0 (mvpolyPolyDef_1100 0 1) := rfl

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

private lemma mvpoly_poly_mem_lem_124 : Nonempty (Proj.basicOpen mvpolyPolySubmoduleDef_20 (X 0 * X 1)) := by
  have hf := SetLike.mul_mem_graded (mvpoly_poly_mem_lem_104 0) (mvpoly_poly_mem_lem_104 1)
  have := schemes_curves_prop_of_mvpoly_poly_lem_38 (mul_ne_zero (X_ne_zero (R := ℚ) (0 : Fin 2)) (X_ne_zero 1))
  have hU := Proj.isAffineOpen_basicOpen mvpolyPolySubmoduleDef_20 _ hf (by norm_num)
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (Away mvpolyPolySubmoduleDef_20 (X 0 * X 1))) := inferInstance
  exact ⟨⟨_, ideal_prime_iff_lem_22 hU
    (PrimeSpectrum.comap (Proj.basicOpenIsoAway mvpolyPolySubmoduleDef_20 _ hf (by norm_num)).inv.hom q)⟩⟩

private lemma schemes_curves_prop_of_mvpoly_poly_lem_84 (i : Fin 2)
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

private lemma schemes_curves_eq_lem_3220 : schemesCurvesDef_108⁻¹ = matrixLinearDef_1256 1 (mvpolyPolyDef_1100 1 0) := by
  have := mvpoly_poly_mem_lem_124
  rw [schemes_curves_eq_lem_3134]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [schemes_curves_prop_of_mvpoly_poly_lem_84 0 (mvpoly_poly_mem_lem_104 1) rfl,
    schemes_curves_prop_of_mvpoly_poly_lem_84 1 (mvpoly_poly_mem_lem_104 0) (mul_comm _ _), ← map_mul, ← map_mul,
    schemes_curves_prop_lem_108, map_one, map_one]

private lemma schemes_curves_eq_lem_3358 (b : Fin 2) :
    matrixLinearDef_1256 b (mvpolyPolyDef_1100 b (b + 1)) = schemesCurvesDef_714 (b + 1) / schemesCurvesDef_714 b := by
  fin_cases b
  · change matrixLinearDef_1256 0 (mvpolyPolyDef_1100 0 1) = schemesCurvesDef_714 1 / schemesCurvesDef_714 0
    simp [schemesCurvesDef_714, schemes_curves_eq_lem_3134]
  · change matrixLinearDef_1256 1 (mvpolyPolyDef_1100 1 0) = schemesCurvesDef_714 0 / schemesCurvesDef_714 1
    simp [schemesCurvesDef_714, ← schemes_curves_eq_lem_3220]

theorem schemes_curves_eq_lem_1216 : IsPolyExistsPred20 := by
  intro b
  have := schemes_curves_eq_lem_3334 b
  let iso := Proj.basicOpenIsoAway mvpolyPolySubmoduleDef_20 (X b) (mvpoly_poly_mem_lem_104 b) one_pos
  refine ⟨iso.commRingCatIsoToRingEquiv.symm.trans (polyBijDef b).symm, fun x hx ↦ ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := mvpolyPolySchemeDef_2) hx, ← schemes_curves_eq_lem_3358]
  simp only [RingEquiv.symm_trans_apply, RingEquiv.symm_symm, polyBijDef,
    RingEquiv.ofBijective_apply, mvpolyPolyDef_758, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  rfl

end

end Arithmetic2.V.SchemeSetting
