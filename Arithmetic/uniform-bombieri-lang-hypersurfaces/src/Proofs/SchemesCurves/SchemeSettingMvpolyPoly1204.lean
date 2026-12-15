module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2
attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable abbrev mvpolyPolyDef_1204 : MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 1 - MvPolynomial.X 0)

private lemma schemes_curves_mem_lem_396 : mvpolyPolyDef_1204 ∈ mvpolyPolySubmoduleDef_20 (3 • 1) := by
  have h0 := mvpoly_poly_mem_lem_104 0
  have h1 := mvpoly_poly_mem_lem_104 1
  have := SetLike.mul_mem_graded (SetLike.mul_mem_graded h0 h1) (Submodule.sub_mem _ h1 h0)
  simpa using this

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

private noncomputable def matrixLinearDef_1256 (i : Fin 2) :
    Away mvpolyPolySubmoduleDef_20 (MvPolynomial.X i) →+* mvpolyPolySchemeDef_2.functionField :=
  haveI : Nonempty (coreArithmeticDef_2152 i) := schemes_curves_eq_lem_3334 i
  (mvpolyPolySchemeDef_2.germToFunctionField (coreArithmeticDef_2152 i)).hom.comp
    (Proj.awayToSection mvpolyPolySubmoduleDef_20 (MvPolynomial.X i)).hom

private noncomputable def mvpolyPolyDef_1100 (i j : Fin 2) : Away mvpolyPolySubmoduleDef_20 (MvPolynomial.X i) :=
  Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) 1 (MvPolynomial.X j)
    (by simpa using mvpoly_poly_mem_lem_104 j)

private noncomputable def mvpolyPolyDef_356 (i : Fin 2) : Away mvpolyPolySubmoduleDef_20 (MvPolynomial.X i) :=
  Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) 3 mvpolyPolyDef_1204 schemes_curves_mem_lem_396

private lemma schemes_curves_eq_lem_3134 : schemesCurvesDef_108 = matrixLinearDef_1256 0 (mvpolyPolyDef_1100 0 1) := rfl

private lemma schemes_curves_eq_lem_1500 (i : Fin 2) : mvpolyPolyDef_1100 i i = 1 := by
  apply val_injective
  rw [mvpolyPolyDef_1100, Away.val_mk, val_one, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp⟩

private lemma schemes_curves_eq_lem_2108 (i : Fin 2) :
    mvpolyPolyDef_356 i + mvpolyPolyDef_1100 i 0 * mvpolyPolyDef_1100 i 1 * mvpolyPolyDef_1100 i 0 =
      mvpolyPolyDef_1100 i 0 * mvpolyPolyDef_1100 i 1 * mvpolyPolyDef_1100 i 1 := by
  apply val_injective
  simp only [val_add, val_mul, mvpolyPolyDef_356, mvpolyPolyDef_1100, Away.val_mk, Localization.mk_mul,
    Localization.add_mk]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma mvpoly_poly_mem_lem_124 :
    Nonempty (Proj.basicOpen mvpolyPolySubmoduleDef_20 (MvPolynomial.X 0 * MvPolynomial.X 1)) :=
  schemes_curves_nonempty_of_mvpoly_poly_lem_2 (SetLike.mul_mem_graded (mvpoly_poly_mem_lem_104 0) (mvpoly_poly_mem_lem_104 1))
    (by norm_num) (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))

private lemma schemes_curves_prop_of_mvpoly_poly_lem_84 (i : Fin 2) {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ mvpolyPolySubmoduleDef_20 1)
    (hx : MvPolynomial.X 0 * MvPolynomial.X 1 = MvPolynomial.X i * g)
    (a : Away mvpolyPolySubmoduleDef_20 (MvPolynomial.X i)) :
    haveI := mvpoly_poly_mem_lem_124
    matrixLinearDef_1256 i a = mvpolyPolySchemeDef_2.germToFunctionField
      (Proj.basicOpen mvpolyPolySubmoduleDef_20 (MvPolynomial.X 0 * MvPolynomial.X 1))
      (Proj.awayToSection mvpolyPolySubmoduleDef_20 (MvPolynomial.X 0 * MvPolynomial.X 1)
        (awayMap mvpolyPolySubmoduleDef_20 hg hx a)) := by
  have h := congrArg (fun φ ↦ φ.hom a) (Proj.awayMap_awayToSection mvpolyPolySubmoduleDef_20 hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at h
  simp only [matrixLinearDef_1256, RingHom.coe_comp, Function.comp_apply]
  rw [h]
  exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm

private lemma schemes_curves_prop_lem_108 :
    awayMap mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 1) (x := MvPolynomial.X 0 * MvPolynomial.X 1) rfl
        (mvpolyPolyDef_1100 0 1) *
      awayMap mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 0) (x := MvPolynomial.X 0 * MvPolynomial.X 1)
        (mul_comm _ _) (mvpolyPolyDef_1100 1 0) = 1 := by
  apply val_injective
  rw [val_mul, mvpolyPolyDef_1100, mvpolyPolyDef_1100, awayMap_mk, awayMap_mk, Away.val_mk, Away.val_mk, val_one,
    Localization.mk_mul, ← Localization.mk_one, Localization.mk_eq_mk_iff,
    Localization.r_iff_exists]
  exact ⟨1, by simp; ring⟩

private lemma schemes_curves_eq_lem_2888 :
    matrixLinearDef_1256 0 (mvpolyPolyDef_1100 0 1) * matrixLinearDef_1256 1 (mvpolyPolyDef_1100 1 0) = 1 := by
  have := mvpoly_poly_mem_lem_124
  rw [schemes_curves_prop_of_mvpoly_poly_lem_84 0 (mvpoly_poly_mem_lem_104 1) rfl,
    schemes_curves_prop_of_mvpoly_poly_lem_84 1 (mvpoly_poly_mem_lem_104 0) (mul_comm _ _), ← map_mul, ← map_mul,
    schemes_curves_prop_lem_108, map_one, map_one]

private lemma schemes_curves_eq_lem_3220 : schemesCurvesDef_108⁻¹ = matrixLinearDef_1256 1 (mvpolyPolyDef_1100 1 0) := by
  rw [schemes_curves_eq_lem_3134]
  exact (eq_inv_of_mul_eq_one_right schemes_curves_eq_lem_2888).symm

private lemma mvpoly_poly_eq_lem_1636 (f : Fin 2 → mvpolyPolySchemeDef_2.functionField) :
    @MvPolynomial.aeval ℚ mvpolyPolySchemeDef_2.functionField (Fin 2) _ _ schemesCurvesDef_262 f
        (mvpolyPolyDef_560.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  let _ : Algebra ℚ mvpolyPolySchemeDef_2.functionField := schemesCurvesDef_262
  simp [mvpolyPolyDef_560]

private lemma schemes_curves_eq_lem_638 :
    @Eq mvpolyPolySchemeDef_2.functionField (schemesCurvesDef_608 0) (schemesCurvesDef_108 * (schemesCurvesDef_108 - 1)) := by
  refine (mvpoly_poly_eq_lem_1636
    (fun i ↦ schemesCurvesDef_714 i / schemesCurvesDef_714 0)).trans ?_
  simp [schemesCurvesDef_714]

private lemma schemes_curves_prop_lem_406 :
    @Eq mvpolyPolySchemeDef_2.functionField (schemesCurvesDef_608 1) (schemesCurvesDef_108⁻¹ * (1 - schemesCurvesDef_108⁻¹)) := by
  have ht : (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField) ≠ 0 := schemes_curves_eq_lem_1572
  refine (mvpoly_poly_eq_lem_1636
    (fun i ↦ schemesCurvesDef_714 i / schemesCurvesDef_714 1)).trans ?_
  simp [schemesCurvesDef_714, div_self ht]

private lemma schemes_curves_eq_lem_2606 :
    matrixLinearDef_1256 0 (mvpolyPolyDef_356 0) = schemesCurvesDef_608 0 := by
  refine Eq.trans ?_ schemes_curves_eq_lem_638.symm
  have h := congrArg (matrixLinearDef_1256 0) (schemes_curves_eq_lem_2108 0)
  simp only [map_add, map_mul, schemes_curves_eq_lem_1500, map_one, ← schemes_curves_eq_lem_3134] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma schemes_curves_eq_lem_912 :
    matrixLinearDef_1256 1 (mvpolyPolyDef_356 1) = schemesCurvesDef_608 1 := by
  refine Eq.trans ?_ schemes_curves_prop_lem_406.symm
  have h := congrArg (matrixLinearDef_1256 1) (schemes_curves_eq_lem_2108 1)
  simp only [map_add, map_mul, schemes_curves_eq_lem_1500, map_one, ← schemes_curves_eq_lem_3220] at h
  rw [eq_sub_of_add_eq h]
  ring

private lemma schemes_curves_eq_lem_854 (b : Fin 2) :
    matrixLinearDef_1256 b (mvpolyPolyDef_356 b) = schemesCurvesDef_608 b := by
  fin_cases b
  exacts [schemes_curves_eq_lem_2606, schemes_curves_eq_lem_912]

private lemma mvpoly_poly_eq_lem_1830 (i : Fin 2) (x : mvpolyPolySchemeDef_2)
    (hx : x ∈ coreArithmeticDef_2152 i) (a : Away mvpolyPolySubmoduleDef_20 (MvPolynomial.X i)) :
    algebraMap (mvpolyPolySchemeDef_2.presheaf.stalk x) mvpolyPolySchemeDef_2.functionField
      (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 i) x hx
        (Proj.awayToSection mvpolyPolySubmoduleDef_20 (MvPolynomial.X i) a)) = matrixLinearDef_1256 i a := by
  have : Nonempty (coreArithmeticDef_2152 i) := schemes_curves_eq_lem_3334 i
  exact Scheme.algebraMap_germ_eq_germToFunctionField (X := mvpolyPolySchemeDef_2) hx _

private def idealPrimeDef_6 (x : mvpolyPolySchemeDef_2) : ProjectiveSpectrum mvpolyPolySubmoduleDef_20 := x

private instance h_step_hyp_35602 (x : ProjectiveSpectrum mvpolyPolySubmoduleDef_20) :
    x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

private lemma mvpoly_poly_ideal_iff_lem_20 (i : Fin 2) (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 i) {n : ℕ}
    {g : MvPolynomial (Fin 2) ℚ} (hg : g ∈ mvpolyPolySubmoduleDef_20 (n • 1)) :
    IsUnit (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 i) x hx
      (Proj.awayToSection mvpolyPolySubmoduleDef_20 (MvPolynomial.X i)
        (Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) n g hg))) ↔
      g ∉ (idealPrimeDef_6 x).asHomogeneousIdeal := by
  have hxi : MvPolynomial.X i ∈ (idealPrimeDef_6 x).asHomogeneousIdeal.toIdeal.primeCompl := hx
  have hs : Proj.stalkIso' mvpolyPolySubmoduleDef_20 (idealPrimeDef_6 x)
      (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 i) x hx
        (Proj.awayToSection mvpolyPolySubmoduleDef_20 (MvPolynomial.X i)
          (Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) n g hg))) =
      mapId mvpolyPolySubmoduleDef_20 (Submonoid.powers_le.mpr hxi)
        (Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) n g hg) :=
    Proj.stalkIso'_germ mvpolyPolySubmoduleDef_20 _ (idealPrimeDef_6 x) hx _
  have h2 : (mapId mvpolyPolySubmoduleDef_20 (Submonoid.powers_le.mpr hxi)
        (Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) n g hg)).val =
      IsLocalization.mk' (Localization.AtPrime (idealPrimeDef_6 x).asHomogeneousIdeal.toIdeal) g
        (⟨MvPolynomial.X i ^ n, Submonoid.pow_mem _ hxi n⟩ :
          (idealPrimeDef_6 x).asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [← Localization.mk_eq_mk']
    rfl
  have core_arithmetic_eq_lem_15176 : IsUnit (mapId mvpolyPolySubmoduleDef_20 (Submonoid.powers_le.mpr hxi)
        (Away.mk mvpolyPolySubmoduleDef_20 (mvpoly_poly_mem_lem_104 i) n g hg)) ↔
      g ∉ (idealPrimeDef_6 x).asHomogeneousIdeal := by
    rw [← isUnit_iff_isUnit_val, h2, IsLocalization.AtPrime.isUnit_mk'_iff]
    exact Iff.rfl
  refine (MulEquiv.isUnit_map (Proj.stalkIso' mvpolyPolySubmoduleDef_20 (idealPrimeDef_6 x))).symm.trans ?_
  convert core_arithmetic_eq_lem_15176 using 2

private lemma ideal_iff_lem_116 (x : mvpolyPolySchemeDef_2) :
    x ∈ (idealDef_306 : Set mvpolyPolySchemeDef_2) ↔ mvpolyPolyDef_1204 ∈ (idealPrimeDef_6 x).asHomogeneousIdeal :=
  (ProjectiveSpectrum.mem_zeroLocus mvpolyPolySubmoduleDef_20 (idealPrimeDef_6 x) {mvpolyPolyDef_1204}).trans
    Set.singleton_subset_iff

private lemma ideal_prime_mem_lem_16 (b : Fin 2) (h : Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 b))
    (h_integral_hyp_2 : (Ideal.span {h}).IsRadical)
    (zmodDef_48 : ∀ (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 b),
      algebraMap _ mvpolyPolySchemeDef_2.functionField
          (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 b) x hx h) =
        schemesCurvesDef_608 b) :
    (schemesCurvesDef_322 b).2.fromSpec ⁻¹' (idealDef_306 : Set mvpolyPolySchemeDef_2) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : mvpolyPolySchemeDef_2) (hx : x ∈ coreArithmeticDef_2152 b),
        algebraMap _ mvpolyPolySchemeDef_2.functionField
            (mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 b) x hx h) =
          schemesCurvesDef_608 b := by
  refine ⟨?_, h_integral_hyp_2, zmodDef_48⟩
  ext q
  have hU : IsAffineOpen (coreArithmeticDef_2152 b) := (schemesCurvesDef_322 b).2
  have hx : hU.fromSpec q ∈ coreArithmeticDef_2152 b := ideal_prime_iff_lem_22 hU q
  have h_step_hyp_46676 : mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 b) _ hx h =
      mvpolyPolySchemeDef_2.presheaf.germ (coreArithmeticDef_2152 b) _ hx
        (Proj.awayToSection mvpolyPolySubmoduleDef_20 (MvPolynomial.X b) (mvpolyPolyDef_356 b)) := by
    apply IsFractionRing.injective (mvpolyPolySchemeDef_2.presheaf.stalk _) mvpolyPolySchemeDef_2.functionField
    rw [zmodDef_48, mvpoly_poly_eq_lem_1830]
    exact (schemes_curves_eq_lem_854 b).symm
  have hb : hU.fromSpec q ∈ mvpolyPolySchemeDef_2.basicOpen h ↔ h ∉ q.asIdeal := by
    have e := congrArg (fun V : (Spec Γ(mvpolyPolySchemeDef_2, coreArithmeticDef_2152 b)).Opens ↦ q ∈ V)
      (hU.fromSpec_preimage_basicOpen h)
    exact (iff_of_eq e).trans (PrimeSpectrum.mem_basicOpen _ _)
  have hA := (mvpoly_poly_ideal_iff_lem_20 b _ hx schemes_curves_mem_lem_396).not_left.symm
  have hG := (iff_of_eq (congrArg (fun z ↦ ¬ IsUnit z) h_step_hyp_46676)).symm
  have hT : hU.fromSpec q ∈ (idealDef_306 : Set mvpolyPolySchemeDef_2) ↔ h ∈ q.asIdeal :=
    (ideal_iff_lem_116 _).trans (hA.trans (hG.trans
      ((Scheme.mem_basicOpen _ _ _ hx).not.symm.trans (hb.not.trans not_not))))
  exact hT.trans ((PrimeSpectrum.mem_zeroLocus _ _).trans Set.singleton_subset_iff).symm

private lemma poly_ideal_prop_lem_2 :
    (Ideal.span {(Polynomial.X * (Polynomial.X - 1) : Polynomial ℚ)}).IsRadical := by
  refine isRadical_iff_span_singleton.mp (Polynomial.Separable.squarefree ?_).isRadical
  refine Polynomial.separable_X.mul (by simpa using Polynomial.separable_X_sub_C (x := (1 : ℚ)))
    ?_
  simpa using Polynomial.isCoprime_X_sub_C_of_isUnit_sub (R := ℚ) (a := 0) (b := 1)
    (isUnit_iff_ne_zero.mpr (by norm_num))

private lemma ideal_prop_lem_86 {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {p : S}
    (hp : (Ideal.span {p}).IsRadical) : (Ideal.span {e.symm p}).IsRadical := by
  have h1 := Ideal.IsRadical.comap (f := e) hp
  rwa [← Ideal.map_symm, Ideal.map_span, Set.image_singleton] at h1

theorem schemes_curves_eq_lem_2084 : IsArtinGaloisEqPred2072 := by
  intro matrix_linear_eq_of_mvpoly_poly_lem_444
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 0
    refine ⟨e.symm (Polynomial.X * (Polynomial.X - 1)), ideal_prime_mem_lem_16 0 _
      (ideal_prop_lem_86 e poly_ideal_prop_lem_2) fun x hx ↦ ?_⟩
    refine Eq.trans ?_ schemes_curves_eq_lem_638.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [schemesCurvesDef_714]
  · obtain ⟨e, he⟩ := matrix_linear_eq_of_mvpoly_poly_lem_444 1
    refine ⟨e.symm (Polynomial.X * (1 - Polynomial.X)), ideal_prime_mem_lem_16 1 _
      (ideal_prop_lem_86 e ?_) fun x hx ↦ ?_⟩
    · rw [show (Polynomial.X * (1 - Polynomial.X) : Polynomial ℚ) =
          -(Polynomial.X * (Polynomial.X - 1)) by ring, Ideal.span_singleton_neg]
      exact poly_ideal_prop_lem_2
    refine Eq.trans ?_ schemes_curves_prop_lem_406.symm
    have hX := he x hx
    simp only [map_mul, map_sub, map_one, hX]
    simp [schemesCurvesDef_714]

end Arithmetic2.V.SchemeSetting
