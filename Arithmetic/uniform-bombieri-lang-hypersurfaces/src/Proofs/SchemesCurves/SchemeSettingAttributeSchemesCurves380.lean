module
public import Proofs.SchemesCurves.SchemeSettingMvpolyPolySubmodule

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial SchemesCurvesNs610

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def schemesCurvesDef_380 [IsIntegral mvpolyPolySchemeDef_2] [Nonempty (coreArithmeticDef_2152 0)] :
    Fin 2 → mvpolyPolySchemeDef_2.functionField :=
  ![1, schemesCurvesDef_108]

private lemma schemes_curves_eq_lem_182 [IsIntegral mvpolyPolySchemeDef_2] (x : mvpolyPolySchemeDef_2) :
    PolynomialRingsNs314 x 1 :=
  ⟨1, map_one _⟩

private lemma schemes_curves_eq_lem_3028 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

private noncomputable def schemesCurvesDef_220 [IsIntegral mvpolyPolySchemeDef_2] [IsProper schemesCurvesDef_668]
    [SmoothOfRelativeDimension 1 schemesCurvesDef_668] [Nonempty (coreArithmeticDef_2152 0)]
    (coeff_ne_zero_of_val_lem : IsSchemesCurvesNeZeroPred2) (hcov : IsSchemesCurvesMemPred8) (hmem : IsSchemesCurvesIffPred12)
    (hreg : IsSchemesCurvesIffPred32) : SchemesCurvesNs610 ℚ where
  X := mvpolyPolySchemeDef_2
  toBase := schemesCurvesDef_668
  dim := 1
  algebra := schemesCurvesDef_262
  algebraMap_eq := rfl
  M := 1
  coord := schemesCurvesDef_380
  core_arithmetic_ne_zero_lem_780 i := by
    fin_cases i
    · simp [schemesCurvesDef_380]
    · simpa [schemesCurvesDef_380] using coeff_ne_zero_of_val_lem
  artin_galois_eq_lem_7100 i := ⟨coreArithmeticDef_2152 i, Proj.isAffineOpen_basicOpen _ _ (mvpoly_poly_mem_lem_104 i) one_pos⟩
  mvpoly_poly_eq_lem_1330 b x := by
    fin_cases b
    · refine (hmem x).1.trans ?_
      simp [Fin.forall_fin_two, schemesCurvesDef_380, schemes_curves_eq_lem_182]
    · have ht : (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField) ≠ 0 := coeff_ne_zero_of_val_lem
      refine (hmem x).2.trans ?_
      simp [Fin.forall_fin_two, schemesCurvesDef_380, schemes_curves_eq_lem_182, div_self ht]
  prop_fld_1276 x := (hcov x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  prop_fld_1564 b y := by
    let _ := schemesCurvesDef_262
    have ht : (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField) ≠ 0 := coeff_ne_zero_of_val_lem
    fin_cases b
    · refine (hreg y).1.trans ?_
      have : (Set.range fun i => schemesCurvesDef_380 i / schemesCurvesDef_380 0) = insert 1 {schemesCurvesDef_108} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, schemesCurvesDef_380, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, schemes_curves_eq_lem_3028]
    · refine (hreg y).2.trans ?_
      have : (Set.range fun i => schemesCurvesDef_380 i / schemesCurvesDef_380 1) = insert 1 {schemesCurvesDef_108⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, schemesCurvesDef_380, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, schemes_curves_eq_lem_3028]

private lemma schemes_curves_eq_lem_3308 {k K : Type} [Field k] [Field K] [Algebra k K] (t : K) :
    (1 / t) ^ 2 • exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t) =
      -exteriorPower.ιMulti K 1 (fun _ : Fin 1 => KaehlerDifferential.D k K t⁻¹) := by
  apply (exteriorPower.oneEquiv K Ω[K⁄k]).injective
  rw [map_smul, map_neg, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti,
    Derivation.leibniz_inv]
  simp [one_div]

section

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

variable [IsIntegral mvpolyPolySchemeDef_2] [IsProper schemesCurvesDef_668] [SmoothOfRelativeDimension 1 schemesCurvesDef_668]
  [Nonempty (coreArithmeticDef_2152 0)] (coeff_ne_zero_of_val_lem : IsSchemesCurvesNeZeroPred2) (hcov : IsSchemesCurvesMemPred8)
  (hmem : IsSchemesCurvesIffPred12) (hreg : IsSchemesCurvesIffPred32)

private lemma schemes_curves_eq_lem_3784 : (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).coord 0 = 1 := rfl

private lemma schemes_curves_eq_lem_2696 :
    (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).coord 1 = schemesCurvesDef_108 := rfl

private noncomputable def zmodZmodDef_22 :
    ⋀[(schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).K]^(schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).dim
      Ω[(schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).K⁄ℚ] :=
  exteriorPower.ιMulti (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).K 1
    fun _ => KaehlerDifferential.D ℚ (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).K schemesCurvesDef_108

private lemma schemes_curves_ne_zero_lem_182 (hdiff : IsSchemesCurvesNeZeroPred4) :
    zmodZmodDef_22 coeff_ne_zero_of_val_lem hcov hmem hreg ≠ 0 := by
  intro h
  apply hdiff
  have := congrArg (exteriorPower.oneEquiv (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).K
    Ω[(schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).K⁄ℚ]) h
  dsimp only [zmodZmodDef_22] at this
  rw [exteriorPower.oneEquiv_ιMulti] at this
  exact this.trans (LinearEquiv.map_zero _)

private lemma schemes_curves_prop_lem_488 :
    (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).IsMvpolyPolyIdealExistsPred140 ⊤ 2 (zmodZmodDef_22 coeff_ne_zero_of_val_lem hcov hmem hreg) := by
  intro x
  rcases hcov x with hx | hx
  · obtain ⟨s, hs⟩ : PolynomialRingsNs314 (X := (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).X) x schemesCurvesDef_108 :=
      (hmem x).1.1 hx
    refine ⟨0, hx, (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).artin_galois_eq_lem_7100 0, hx, 1, by simp, 1, fun _ => 1,
      fun _ _ => s, ?_⟩
    simp only [schemes_curves_eq_lem_3784, hs, Finset.univ_unique, Finset.sum_singleton, map_one,
      one_mul, div_one, one_pow]
    rfl
  · obtain ⟨s, hs⟩ : PolynomialRingsNs314 (X := (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).X) x schemesCurvesDef_108⁻¹ :=
      (hmem x).2.1 hx
    refine ⟨1, hx, (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).artin_galois_eq_lem_7100 1, hx, 1, by simp, 1, fun _ => -1,
      fun _ _ => s, ?_⟩
    simp only [schemes_curves_eq_lem_3784, schemes_curves_eq_lem_2696, hs, Finset.univ_unique,
      Finset.sum_singleton, map_one, one_mul, map_neg, neg_smul, one_smul]
    exact schemes_curves_eq_lem_3308 (k := ℚ) (K := (schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg).K) schemesCurvesDef_108

end

theorem schemes_curves_eq_lem_3412 : IsSchemesCurvesEqPred56 := by
  intro h_step_hyp_58832 h_step_hyp_2004 hsmooth hnon hcov coeff_ne_zero_of_val_lem hmem hreg hdiff matrix_linear_exists_lem_288
  have : IsIntegral mvpolyPolySchemeDef_2 := h_step_hyp_58832
  have : IsProper schemesCurvesDef_668 := h_step_hyp_2004
  have : SmoothOfRelativeDimension 1 schemesCurvesDef_668 := hsmooth
  have : Nonempty (coreArithmeticDef_2152 0) := hnon 0
  obtain ⟨pt, iso, hiso⟩ := matrix_linear_exists_lem_288
  exact ⟨schemesCurvesDef_220 coeff_ne_zero_of_val_lem hcov hmem hreg, rfl, ⟨⟨pt, iso, hiso⟩⟩, zmodZmodDef_22 coeff_ne_zero_of_val_lem hcov hmem hreg,
    schemes_curves_ne_zero_lem_182 coeff_ne_zero_of_val_lem hcov hmem hreg hdiff, schemes_curves_prop_lem_488 coeff_ne_zero_of_val_lem hcov hmem hreg⟩

end Arithmetic2.V.SchemeSetting
