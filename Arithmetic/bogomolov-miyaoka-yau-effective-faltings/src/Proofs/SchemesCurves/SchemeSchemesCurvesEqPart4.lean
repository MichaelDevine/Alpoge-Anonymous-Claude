import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem schemes_curves_eq_lem_2314 {R : Type} [CommRing R] [IsDomain R] {c artinGaloisDef_260 artinGaloisDef_1592 x0 sumDef_200 contDef_48 log_eventually_fld IsSchemesCurvesNeZeroPred6 core_arithmetic_prop_lem_288 : R}
    (hc : c ≠ 0) (h1 : c * IsSchemesCurvesNeZeroPred6 = artinGaloisDef_1592 * x0) (h2 : c * core_arithmetic_prop_lem_288 = artinGaloisDef_1592 * sumDef_200) (h3 : c * contDef_48 = artinGaloisDef_260 * x0)
    (h4 : c * log_eventually_fld = artinGaloisDef_260 * sumDef_200) : contDef_48 * core_arithmetic_prop_lem_288 = IsSchemesCurvesNeZeroPred6 * log_eventually_fld := by
  have h : c * c * (contDef_48 * core_arithmetic_prop_lem_288 - IsSchemesCurvesNeZeroPred6 * log_eventually_fld) = 0 := by
    linear_combination (c * core_arithmetic_prop_lem_288) * h3 + (artinGaloisDef_260 * x0) * h2 - (c * log_eventually_fld) * h1 - (artinGaloisDef_1592 * x0) * h4
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (mul_self_eq_zero.mp h) hc
  · exact sub_eq_zero.mp h

theorem schemes_curves_eq_lem_2636 : IsSchemesCurvesEqPred314 := by
  intro matrix_linear_eq_lem_7804 A B _ _ _ _ δ hδ coeff_ne_zero_of_val_lem p _ polynomial_rings_eq_of_mvpoly_poly_lem_560
  by_contra core_arithmetic_eq_lem_7230
  push Not at core_arithmetic_eq_lem_7230
  let IsAbsLtPred38 := Localization.AtPrime p
  let k := p.ResidueField
  have hres : ∀ b, algebraMap B k (δ b) = 0 := fun b => by
    rw [IsScalarTower.algebraMap_apply B IsAbsLtPred38 k]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff IsAbsLtPred38 p _).mpr (core_arithmetic_eq_lem_7230 b))
  obtain ⟨d, d', u, f, diff_det_eq_of_matrix_lem_6⟩ := matrix_linear_eq_lem_7804.rank A B δ hδ k hres
  have : Algebra.FormallyEtale B IsAbsLtPred38 :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := IsAbsLtPred38) p.primeCompl
  have hbc : IsBaseChange IsAbsLtPred38 (KaehlerDifferential.map A A B IsAbsLtPred38) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale A B IsAbsLtPred38
  have hsurj : Function.Surjective (Algebra.linearMap IsAbsLtPred38 k) := IsLocalRing.residue_surjective
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Algebra.linearMap IsAbsLtPred38 k)
    (hbc.lift d.liftKaehlerDifferential) hsurj
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Algebra.linearMap IsAbsLtPred38 k)
    (hbc.lift d'.liftKaehlerDifferential) hsurj
  let X : Derivation A B IsAbsLtPred38 := (φ.compDer (KaehlerDifferential.D A IsAbsLtPred38)).compAlgebraMap B
  let Y : Derivation A B IsAbsLtPred38 := (ψ.compDer (KaehlerDifferential.D A IsAbsLtPred38)).compAlgebraMap B
  have hX : ∀ b, algebraMap IsAbsLtPred38 k (X b) = d b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A IsAbsLtPred38 (algebraMap B IsAbsLtPred38 b))) hφ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B IsAbsLtPred38, hbc.lift_eq] at this
    simpa [X] using this
  have hY : ∀ b, algebraMap IsAbsLtPred38 k (Y b) = d' b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A IsAbsLtPred38 (algebraMap B IsAbsLtPred38 b))) hψ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B IsAbsLtPred38, hbc.lift_eq] at this
    simpa [Y] using this
  obtain ⟨u0, hu0⟩ : ∃ u0, δ u0 ≠ 0 := by
    by_contra h
    push Not at h
    exact coeff_ne_zero_of_val_lem (Derivation.ext h)
  have hinj : Function.Injective (algebraMap B IsAbsLtPred38) :=
    IsLocalization.injective IsAbsLtPred38 p.primeCompl_le_nonZeroDivisors
  have hc : algebraMap B IsAbsLtPred38 (δ u0) ≠ 0 := fun h => hu0 (hinj (by rw [h, map_zero]))
  have mvpoly_poly_coeff_le_lem_128 := fun g => matrix_linear_eq_lem_7804.cramer A B δ hδ IsAbsLtPred38 X u0 g
  have abelianHeightsDef_244 := fun g => matrix_linear_eq_lem_7804.cramer A B δ hδ IsAbsLtPred38 Y u0 g
  simp only [Algebra.smul_def] at mvpoly_poly_coeff_le_lem_128 abelianHeightsDef_244
  have key := schemes_curves_eq_lem_2314 hc (mvpoly_poly_coeff_le_lem_128 f) (abelianHeightsDef_244 f) (mvpoly_poly_coeff_le_lem_128 u) (abelianHeightsDef_244 u)
  apply diff_det_eq_of_matrix_lem_6
  have := congrArg (algebraMap IsAbsLtPred38 k) key
  simpa only [map_mul, hX, hY] using this

end Arithmetic2.Parshin.Scheme
