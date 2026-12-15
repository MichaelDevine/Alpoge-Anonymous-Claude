import Proofs.SchemesCurves.SchemesCurvesNs376CoreArithmeticEq

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual

open CoreArithmeticNs1168.K ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T PolynomialRingsNs410 CoreArithmeticNs3620 CoreArithmeticNs1650 Matrix CoreArithmeticNs2522 SchemesCurvesNs376

theorem core_arithmetic_exists_lem_924 : IsMatrixEqPred28 := by
  intro _ g Ω c ε θ finrankDef_12
  refine ⟨finrankDef_12.sg, fun M q hM => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : PolynomialRingsStruct384 (Fin g), Sum.elim a.1 a.2 = q :=
    ⟨(q ∘ Sum.inl, q ∘ Sum.inr), Sum.elim_comp_inl_inr q⟩
  obtain ⟨κ, -, hκ⟩ := convex_measure_eq_lem_4886 (M := M) finrankDef_12.sg (linear_recurrence_eq_of_computable_lem a)
  have val (b) : suppCoeffDef M Ω (linear_recurrence_eq_of_computable_lem ((M : ℚ)⁻¹ • a)) b = c * algebraMap ArtinGaloisStruct462 ℂ (polynomialRingsDef_1212 M ε θ ((M : ℚ)⁻¹ • a) b) := by
    rw [← SchemesCurvesNs448.witt_subspace_eq_lem_2528, PolynomialRingsNs410.polynomialRingsDef_1212, PolynomialRingsNs410.polynomialRingsDef_1212, map_mul, finrankDef_12.ex, finrankDef_12.mvpolyPolyDef_720, mul_left_comm]
  have sc : (M : ℝ) • linear_recurrence_eq_of_computable_lem ((M : ℚ)⁻¹ • a) = linear_recurrence_eq_of_computable_lem a := by
    have : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [linear_recurrence_eq_of_computable_lem] <;> field_simp
  choose r hr using fun b : MatrixLinearNs1568 (Fin g) M => sum_eq_lem_632 b
  refine ⟨fun b => ε (r b) * polynomialRingsDef_1212 M ε θ ((M : ℚ)⁻¹ • a) b, κ * c, funext fun b => ?_⟩
  have coreArithmeticDef_584 : core_arithmetic_nonempty_lem M Ω (linear_recurrence_eq_of_computable_lem a) b = suppCoeffDef M Ω (linear_recurrence_eq_of_computable_lem ((M : ℚ)⁻¹ • a)) b := by
    rw [witt_subspace_ne_zero_lem_248 finrankDef_12.sg, ← sc]
    rfl
  rw [← core_arithmetic_eq_of_matrix_lem_632, hκ, coreArithmeticDef_584, val, hr, ← finrankDef_12.ex]
  simp only [Function.comp, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

end Arithmetic2.AbelianHeights.Dual
