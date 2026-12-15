module
public import Proofs.CoreArithmetic.SchemeSettingCoreArithmeticEqPart5

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry CategoryTheory MvPolynomial NumberField

attribute [local instance] MvPolynomial.gradedAlgebra

instance h_step_hyp_47674 : IsIntegral mvpolyPolySchemeDef_2 := polynomial_rings_eq_lem_1298

instance h_step_hyp_4340 : IsProper schemesCurvesDef_668 := mvpoly_poly_eq_lem_2378

instance h_step_hyp_55692 : SmoothOfRelativeDimension 1 schemesCurvesDef_668 := schemes_curves_eq_lem_3842

instance h_nonempty_hyp_10 : Nonempty (coreArithmeticDef_2152 0) := schemes_curves_eq_lem_3334 0

noncomputable def schemesCurvesDef_714 : Fin 2 → mvpolyPolySchemeDef_2.functionField :=
  ![1, schemesCurvesDef_108]

noncomputable def schemesCurvesDef_322 (b : Fin 2) : mvpolyPolySchemeDef_2.affineOpens :=
  ⟨coreArithmeticDef_2152 b, Proj.isAffineOpen_basicOpen _ _ (mvpoly_poly_mem_lem_104 b) one_pos⟩

private lemma schemes_curves_eq_lem_182 (x : mvpolyPolySchemeDef_2) : PolynomialRingsNs314 x 1 :=
  ⟨1, map_one _⟩

private lemma schemes_curves_eq_lem_3028 {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (s : Set A) : Algebra.adjoin R (insert 1 s) = Algebra.adjoin R s :=
  le_antisymm (Algebra.adjoin_le (Set.insert_subset (one_mem _) Algebra.subset_adjoin))
    (Algebra.adjoin_mono (Set.subset_insert _ _))

noncomputable def schemesCurvesDef_468 : SchemesCurvesNs610 ℚ where
  X := mvpolyPolySchemeDef_2
  toBase := schemesCurvesDef_668
  dim := 1
  algebra := schemesCurvesDef_262
  algebraMap_eq := rfl
  M := 1
  coord := schemesCurvesDef_714
  core_arithmetic_ne_zero_lem_780 i := by
    have ht : (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField) ≠ 0 := schemes_curves_eq_lem_1572
    fin_cases i
    · simp [schemesCurvesDef_714]
    · simpa [schemesCurvesDef_714] using ht
  artin_galois_eq_lem_7100 := schemesCurvesDef_322
  mvpoly_poly_eq_lem_1330 b x := by
    fin_cases b
    · refine (schemes_curves_mem_lem_234 x).1.trans ?_
      simp [Fin.forall_fin_two, schemesCurvesDef_714, schemes_curves_eq_lem_182]
    · have ht : (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField) ≠ 0 := schemes_curves_eq_lem_1572
      refine (schemes_curves_mem_lem_234 x).2.trans ?_
      simp [Fin.forall_fin_two, schemesCurvesDef_714, schemes_curves_eq_lem_182, div_self ht]
  prop_fld_1276 x := (ideal_le_lem_70 x).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  prop_fld_1564 b y := by
    let _ := schemesCurvesDef_262
    have ht : (schemesCurvesDef_108 : mvpolyPolySchemeDef_2.functionField) ≠ 0 := schemes_curves_eq_lem_1572
    fin_cases b
    · refine (schemes_curves_eq_lem_454 y).1.trans ?_
      have : (Set.range fun i => schemesCurvesDef_714 i / schemesCurvesDef_714 0) =
          insert 1 {schemesCurvesDef_108} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, schemesCurvesDef_714, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_one, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, schemes_curves_eq_lem_3028]
    · refine (schemes_curves_eq_lem_454 y).2.trans ?_
      have : (Set.range fun i => schemesCurvesDef_714 i / schemesCurvesDef_714 1) =
          insert 1 {schemesCurvesDef_108⁻¹} := by
        ext z
        simp only [Set.mem_range, Fin.exists_fin_two, schemesCurvesDef_714, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_div, div_self ht, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, schemes_curves_eq_lem_3028]

section

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

noncomputable abbrev mvpolyPolyDef_254 : schemesCurvesDef_468.K :=
  schemesCurvesDef_468.coord 1

noncomputable def mvpolyPolyDef_560 : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  X 0 * X 1 * (X 1 - X 0)

noncomputable def idealDef_306 : TopologicalSpace.Closeds mvpolyPolySchemeDef_2 :=
  ⟨ProjectiveSpectrum.zeroLocus mvpolyPolySubmoduleDef_20 {X 0 * X 1 * (X 1 - X 0)},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

noncomputable def idealSchemeDef_44 : mvpolyPolySchemeDef_2.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal idealDef_306

noncomputable def schemesCurvesDef_608 (b : Fin 2) : schemesCurvesDef_468.K :=
  aeval (fun i => schemesCurvesDef_468.coord i / schemesCurvesDef_468.coord b)
    (mvpolyPolyDef_560.map (algebraMap (𝓞 ℚ) ℚ))

noncomputable def schemesCurvesDef_450 :
    Fin 2 → ⋀[schemesCurvesDef_468.K]^schemesCurvesDef_468.dim
      Ω[schemesCurvesDef_468.K⁄ℚ] :=
  ![exteriorPower.ιMulti _ _ fun _ => (mvpolyPolyDef_254 * (mvpolyPolyDef_254 - 1))⁻¹ •
      KaehlerDifferential.D ℚ schemesCurvesDef_468.K mvpolyPolyDef_254,
    exteriorPower.ιMulti _ _ fun _ => (mvpolyPolyDef_254 - 1)⁻¹ •
      KaehlerDifferential.D ℚ schemesCurvesDef_468.K mvpolyPolyDef_254]

end

end Arithmetic2.V.SchemeSetting
