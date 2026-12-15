module
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolySubmodule

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma ideal_prime_iff_lem_22 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  rw [← SetLike.mem_coe, ← hU.range_fromSpec]
  exact ⟨p, rfl⟩

private lemma ideal_iff_of_prime_lem_6 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (p : PrimeSpectrum Γ(X, U)) (y : X.functionField) :
    PolynomialRingsNs314 (hU.fromSpec p) y ↔
      ∃ s ∉ p.asIdeal, X.germToFunctionField U s * y ∈ Set.range (X.germToFunctionField U) := by
  have hx : hU.fromSpec p ∈ U := ideal_prime_iff_lem_22 hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  have hcomp : ∀ f : Γ(X, U), algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField
      (algebraMap Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) f) = X.germToFunctionField U f :=
    fun f ↦ Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
    refine ⟨s, s.2, a, ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s)
    rw [map_mul, hcomp, hcomp] at h
    rw [mul_comm, h]
  · rintro ⟨s, hs, a, ha⟩
    let s' : p.asIdeal.primeCompl := ⟨s, hs⟩
    refine ⟨IsLocalization.mk' (X.presheaf.stalk (hU.fromSpec p)) a s', ?_⟩
    have h := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec p)) X.functionField)
      (IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec p)) a s')
    rw [map_mul, hcomp, hcomp] at h
    have hs0 : X.germToFunctionField U s ≠ 0 := by
      intro h0
      apply hs
      rw [(Scheme.germToFunctionField_injective X U).eq_iff' (map_zero _)] at h0
      rw [h0]
      exact p.asIdeal.zero_mem
    apply mul_right_cancel₀ hs0
    rw [h, ha, mul_comm]

private lemma schemes_curves_iff_lem_226 {X : Scheme.{0}} [IsIntegral X] {U : X.Opens}
    (hU : IsAffineOpen U) [Nonempty U] (y : X.functionField) :
    y ∈ Set.range (X.germToFunctionField U) ↔ ∀ x ∈ U, PolynomialRingsNs314 x y := by
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact ⟨X.presheaf.germ U x hx f, Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx f⟩
  · intro hy
    let I : Ideal Γ(X, U) :=
      { carrier := {a | X.germToFunctionField U a * y ∈ Set.range (X.germToFunctionField U)}
        add_mem' := by
          rintro a c ⟨a', ha⟩ ⟨c', hc⟩
          exact ⟨a' + c', by simp only [map_add, ha, hc, add_mul]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro c a ⟨a', ha⟩
          exact ⟨c * a', by simp only [smul_eq_mul, map_mul, ha, mul_assoc]⟩ }
    have hI : I = ⊤ := by
      by_contra coeff_ne_zero_of_val_lem
      obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I coeff_ne_zero_of_val_lem
      obtain ⟨s, hs, hsy⟩ := (ideal_iff_of_prime_lem_6 hU ⟨m, hm.isPrime⟩ y).1
        (hy _ (ideal_prime_iff_lem_22 hU _))
      exact hs (hIm hsy)
    obtain ⟨c, hc⟩ : (1 : Γ(X, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨c, by simpa using hc⟩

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

private lemma schemes_curves_prop_lem_1176 [IsIntegral mvpolyPolySchemeDef_2] (i : Fin 2) :
    haveI := schemes_curves_eq_lem_1614 i
    Set.range (mvpolyPolySchemeDef_2.germToFunctionField (coreArithmeticDef_2152 i)) = Set.range (matrixLinearDef_1256 i) := by
  have := schemes_curves_eq_lem_1614 i
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨(Proj.basicOpenIsoAway mvpolyPolySubmoduleDef_20 (X i) (mvpoly_poly_mem_lem_104 i) one_pos).inv s, ?_⟩
    simp only [matrixLinearDef_1256, RingHom.coe_comp, Function.comp_apply]
    congr 1
    exact (Proj.basicOpenIsoAway mvpolyPolySubmoduleDef_20 (X i) (mvpoly_poly_mem_lem_104 i) one_pos).inv_hom_id_apply s
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩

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

private lemma schemes_curves_mem_lem_24 [IsIntegral mvpolyPolySchemeDef_2] (i j : Fin 2) (hij : i ≠ j)
    (x : Away mvpolyPolySubmoduleDef_20 (X i)) :
    matrixLinearDef_1256 i x ∈ @Algebra.adjoin ℚ _ _ _ schemesCurvesDef_262 {matrixLinearDef_1256 i (mvpolyPolyDef_1100 i j)} := by
  let := schemesCurvesDef_262
  have htop := Away.adjoin_mk_prod_pow_eq_top (mvpoly_poly_mem_lem_104 i) (Fin 2) X
    mvpoly_poly_eq_lem_2436 (fun _ ↦ 1) mvpoly_poly_mem_lem_104
  have hx : x ∈ Algebra.adjoin (mvpolyPolySubmoduleDef_20 0) _ := htop ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, polynomial_rings_eq_lem_3548, hai, _, rfl⟩ := hy
    rw [prod_eq_of_mvpoly_poly_lem_38 i j hij a polynomial_rings_eq_lem_3548 hai, map_pow]
    exact pow_mem (Algebra.self_mem_adjoin_singleton ℚ _) _
  | algebraMap r =>
    rw [mvpoly_poly_coeff_eq_lem_98 r]
    have h := eq_ratCast ((matrixLinearDef_1256 i).comp ((algebraMap (mvpolyPolySubmoduleDef_20 0)
      (Away mvpolyPolySubmoduleDef_20 (X i))).comp (algebraMap ℚ (mvpolyPolySubmoduleDef_20 0))))
      ((r : MvPolynomial (Fin 2) ℚ).coeff 0)
    simp only [RingHom.coe_comp, Function.comp_apply] at h
    rw [h, ← eq_ratCast (algebraMap ℚ mvpolyPolySchemeDef_2.functionField)]
    exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz

private lemma schemes_curves_iff_lem_240 [IsIntegral mvpolyPolySchemeDef_2] (i j : Fin 2) (hij : i ≠ j)
    (y : mvpolyPolySchemeDef_2.functionField) :
    (∀ x ∈ coreArithmeticDef_2152 i, PolynomialRingsNs314 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ schemesCurvesDef_262 {matrixLinearDef_1256 i (mvpolyPolyDef_1100 i j)} := by
  let := schemesCurvesDef_262
  have := schemes_curves_eq_lem_1614 i
  rw [← schemes_curves_iff_lem_226
    (Proj.isAffineOpen_basicOpen mvpolyPolySubmoduleDef_20 (X i) (mvpoly_poly_mem_lem_104 i) one_pos),
    schemes_curves_prop_lem_1176]
  constructor
  · rintro ⟨x, rfl⟩
    exact schemes_curves_mem_lem_24 i j hij x
  · intro hy
    let T : Subalgebra ℚ mvpolyPolySchemeDef_2.functionField :=
      { (matrixLinearDef_1256 i).range with
        algebraMap_mem' := fun q ↦ by
          refine ⟨algebraMap (mvpolyPolySubmoduleDef_20 0) (Away mvpolyPolySubmoduleDef_20 (X i))
            (algebraMap ℚ (mvpolyPolySubmoduleDef_20 0) q), ?_⟩
          have h := eq_ratCast ((matrixLinearDef_1256 i).comp ((algebraMap (mvpolyPolySubmoduleDef_20 0)
            (Away mvpolyPolySubmoduleDef_20 (X i))).comp (algebraMap ℚ (mvpolyPolySubmoduleDef_20 0)))) q
          simp only [RingHom.coe_comp, Function.comp_apply] at h
          rw [h, eq_ratCast] }
    have hle : Algebra.adjoin ℚ {matrixLinearDef_1256 i (mvpolyPolyDef_1100 i j)} ≤ T :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 ⟨mvpolyPolyDef_1100 i j, rfl⟩)
    exact hle hy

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

private lemma schemes_curves_eq_lem_3220 [IsIntegral mvpolyPolySchemeDef_2] [Nonempty (coreArithmeticDef_2152 0)] :
    schemesCurvesDef_108⁻¹ = matrixLinearDef_1256 1 (mvpolyPolyDef_1100 1 0) := by
  have := mvpoly_poly_mem_lem_124
  rw [schemes_curves_eq_lem_3134]
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [schemes_curves_prop_of_mvpoly_poly_lem_84 0 (mvpoly_poly_mem_lem_104 1) rfl,
    schemes_curves_prop_of_mvpoly_poly_lem_84 1 (mvpoly_poly_mem_lem_104 0) (mul_comm _ _), ← map_mul, ← map_mul,
    schemes_curves_prop_lem_108, map_one, map_one]

theorem schemes_curves_eq_lem_454 : IsSchemesCurvesIffPred32 := by
  intro _ _ y
  rw [schemes_curves_eq_lem_3220, schemes_curves_eq_lem_3134]
  exact ⟨schemes_curves_iff_lem_240 0 1 (by decide) y, schemes_curves_iff_lem_240 1 0 (by decide) y⟩

end Arithmetic2.V.SchemeSetting
