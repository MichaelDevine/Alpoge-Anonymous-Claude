import Proofs.AbelianHeights.CanonicalHeightsAbelianHeightsEq
import Proofs.CoreArithmetic.CoreArithmeticNs2802Lift
import Proofs.CoreArithmetic.CoreArithmeticNs2522AbsEq1052
import Proofs.ComplexAnalytic.KAbsNeZero
set_option autoImplicit false

theorem CanonicalHeights.P.core_arithmetic_eq_lem_18356 (he : CanonicalHeights.wittDef) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) : CanonicalHeights.IsAbelianHeightsLtPred12 := by
  intro g e W c ε θ finrankDef_12 R H hR ev idealSubmoduleDef L _ _ i y hy
  obtain ⟨κ, hy⟩ := hy
  obtain ⟨j, hj⟩ := CoreArithmeticNs2802.artinGaloisDef_1196 e i
  choose ζ hζ h_step_hyp_7094 using fun b : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) R => CoreArithmeticNs2802.matrix_linear_exists_of_poly_lem e (by positivity : 0 < 2 * R ^ 2) (CoreArithmeticNs2522.abs_ne_zero_lem_282 b)
  have witt_eq_of_prime_lem_20 : ∀ b : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) R, CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2 b = PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem (PolynomialRingsNs410.polynomialRingsDef_1072 b) := fun b =>
    Prod.ext (funext fun i => by simp [CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, PolynomialRingsNs410.polynomialRingsDef_1072]) (funext fun i => by simp [CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2, PolynomialRingsNs410.linear_recurrence_eq_of_computable_lem, PolynomialRingsNs410.polynomialRingsDef_1072])
  have eq : ∀ b, κ * i (y b) = CoreArithmeticNs2522.coreArithmeticDef_2526 b * CoreArithmeticNs1168.K.CoreArithmeticNs1748 W (CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2 b) := fun b =>
    (congrFun hy b).symm.trans (CoreArithmeticNs2522.core_arithmetic_eq_lem_9660 finrankDef_12.sg.1 b)
  have h_ne_zero_hyp_520 : κ ≠ 0 := fun q => CoreArithmeticNs1168.K.MatrixLinearNs1282.abelian_heights_ne_zero_lem_360 finrankDef_12.sg ev hR.ne' 0 (funext fun b => by
    have := eq b
    rw [q, zero_mul] at this
    have h0 : CoreArithmeticNs1168.K.CoreArithmeticNs1748 W (CoreArithmeticNs1168.K.IsConvexMeasureExistsPred2 b) = 0 := (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
    simp only [CoreArithmeticNs1168.K.suppCoeffDef, CoreArithmeticNs1168.K.mvpoly_poly_eq_lem_4, smul_zero, zero_add, h0, mul_zero, Pi.zero_apply])
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) R)
  have val : ∀ b, PolynomialRingsNs410.polynomialRingsDef_1212 4 ε θ ((1 / 4 : ℚ) • PolynomialRingsNs410.polynomialRingsDef_1072 (σ.symm (σ b))) 0 = θ (PolynomialRingsNs410.polynomialRingsDef_1072 b) := fun b => by
    have p0 : PolynomialRingsNs410.polynomialRingsDef_1072 (0 : CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [PolynomialRingsNs410.polynomialRingsDef_1072]) (funext fun i => by simp [PolynomialRingsNs410.polynomialRingsDef_1072])
    have e0 : ε 0 = 1 := e.injective (by rw [finrankDef_12.ex]; simp [CoreArithmeticNs1168.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • PolynomialRingsNs410.polynomialRingsDef_1072 b = PolynomialRingsNs410.polynomialRingsDef_1072 b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : PolynomialRingsNs410.IsMatrixSumEqPred2 0 (PolynomialRingsNs410.polynomialRingsDef_1072 b) = 0 := by simp [PolynomialRingsNs410.IsMatrixSumEqPred2]
    rw [σ.symm_apply_apply, PolynomialRingsNs410.polynomialRingsDef_1212, p0, e1, add_zero, e2, e0, one_mul]
  have hz : CanonicalHeights.ht (fun b => ζ b * θ (PolynomialRingsNs410.polynomialRingsDef_1072 b)) ≤ H :=
    ((hk (Fin n × CoreArithmeticNs1168.K.MatrixLinearNs1568 (Fin g) 4) _ (fun p => PolynomialRingsNs410.polynomialRingsDef_1212 4 ε θ ((1 / 4 : ℚ) • PolynomialRingsNs410.polynomialRingsDef_1072 (σ.symm p.1)) p.2) fun b => ζ b * θ (PolynomialRingsNs410.polynomialRingsDef_1072 b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), ζ b, hζ b, congrArg (ζ b * ·) (val b).symm⟩).trans (idealSubmoduleDef n fun k => (1 / 4 : ℚ) • PolynomialRingsNs410.polynomialRingsDef_1072 (σ.symm k))
  have hy' : CanonicalHeights.ht (j ∘ y) ≤ H := by
    rcases CoreArithmeticNs2802.matrix_linear_eq_of_matrix_lem_4 e (y := j ∘ y) (z := fun b => ζ b * θ (PolynomialRingsNs410.polynomialRingsDef_1072 b)) (c := c) h_ne_zero_hyp_520
      (fun b => by rw [Function.comp_apply, hj, eq, map_mul, h_step_hyp_7094, witt_eq_of_prime_lem_20, finrankDef_12.mvpolyPolyDef_720]; ring) with q | q
    · exact ((hk _ _ (fun b => ζ b * θ (PolynomialRingsNs410.polynomialRingsDef_1072 b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  rw [mul_div_assoc]
  linarith
