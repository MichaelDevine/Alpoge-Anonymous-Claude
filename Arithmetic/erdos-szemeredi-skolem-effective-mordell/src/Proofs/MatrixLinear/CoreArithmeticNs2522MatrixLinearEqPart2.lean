import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticUnitPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Arithmetic2.AbelianHeights MvPolynomial

variable {g N k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (MatrixLinearNs1568 (Fin g) N) ℂ}

private theorem matrix_linear_eq_lem_58 (hG : G.IsHomogeneous k) (c : ℂ) (x : MatrixLinearNs1568 (Fin g) N → ℂ) :
    eval (fun b => c * x b) G = c ^ k * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ b, d b = k := by
    rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

private theorem matrix_linear_eq_lem_550 (h : MatrixLinearNs1282 Ω) (a : V (Fin g)) (b : MatrixLinearNs1568 (Fin g) N) :
    coreArithmeticDef_2526 b * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) a = ex (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a) * matrixDef_362 N Ω (convex_measure_exists_lem_240 Ω a) b := by
  have e := congrFun (matrix_linear_eq_lem_2634 (P := (Ω, convex_measure_exists_lem_240 Ω a)) h b) (.inl (.inl true))
  simp only [derivAbsDef_20, derivAbsDef_14, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixDef_430,
    matrixAbsDef_4, one_mul] at e
  rw [e, sum_eq_lem_754 h.1, ← mul_assoc, ← mul_assoc, mul_comm (ex _) (coreArithmeticDef_2526 b)]

private noncomputable def matrixDef_354 (N k : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ)
    (a : V (Fin g)) : ℂ :=
  ex (((k * N ^ 2 : ℕ) : ℝ) * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * f ((N : ℂ) • convex_measure_exists_lem_240 Ω a)

private theorem matrix_linear_eq_lem_6436 (h : MatrixLinearNs1282 Ω) (hG : G.IsHomogeneous k) (a : V (Fin g)) :
    matrixDef_354 N k Ω (fun z => eval (matrixMatrixDef_128 N Ω z) G) a =
      eval (fun b => coreArithmeticDef_2526 b * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) ((N : ℝ) • a)) G := by
  simp only [matrix_linear_eq_lem_550 h]
  rw [matrix_linear_eq_lem_58 hG, matrixDef_354, ex, ex, ← Complex.exp_nat_mul]
  simp only [matrix_linear_eq_lem_5394, Prod.smul_fst, matrix_linear_eq_lem_558, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  congr 2
  ring

private theorem matrix_linear_eq_of_mvpoly_poly_lem_176 (h : MatrixLinearNs1282 Ω) (G : MvPolynomial (MatrixLinearNs1568 (Fin g) N) ℂ) :
    ComplexAnalyticNs154 Ω (k * N ^ 2 : ℕ) (matrixDef_354 N k Ω fun z => eval (matrixMatrixDef_128 N Ω z) G) := by
  refine ⟨fun z => eval (matrixMatrixDef_128 N Ω ((N : ℂ) • z)) G, ?_, fun a => rfl⟩
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p b hp =>
    simp only [map_mul, eval_X]
    exact hp.fun_mul ((diff_eq_lem_16 h b).comp (differentiable_id.const_smul (N : ℂ)))

private theorem matrix_linear_eq_lem_1344 (h : MatrixLinearNs1282 Ω) (hG : G.IsHomogeneous k) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    mvpoly_poly_eq_lem_4 (k * N ^ 2 : ℕ) (polynomial_rings_ne_zero_of_matrix_abs_lem l) (matrixDef_354 N k Ω fun z => eval (matrixMatrixDef_128 N Ω z) G) =
      (-1 : ℂ) ^ ((k * N ^ 2 : ℕ) * (l.1 ⬝ᵥ l.2)) •
        matrixDef_354 N k Ω fun z => eval (matrixMatrixDef_128 N Ω z) G := by
  funext a
  have shift (b : MatrixLinearNs1568 (Fin g) N) : coreArithmeticDef_2526 b * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) ((N : ℝ) • (a + polynomial_rings_ne_zero_of_matrix_abs_lem l)) =
      ex ((N ^ 2 * (l.1 ⬝ᵥ l.2) : ℤ) - N ^ 2 * (sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) a : ℝ)) *
        (coreArithmeticDef_2526 b * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) ((N : ℝ) • a)) := by
    obtain ⟨u, hu⟩ := PolynomialRingsNs1402.matrix_linear_exists_lem_1284 b
    have e := complex_analytic_eq_lem_326 h (IsConvexMeasureExistsPred2 b) ((N : ℝ) • a) ((N : ℤ) • l)
    rw [PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, Int.cast_natCast, PolynomialRingsNs1402.matrix_linear_eq_lem_7888 (IsConvexMeasureExistsPred2 b), ← PolynomialRingsNs1402.matrix_linear_eq_lem_5380 (IsConvexMeasureExistsPred2 b), hu, PolynomialRingsNs1402.matrix_linear_eq_lem_4696,
      ← PolynomialRingsNs1402.artin_galois_ne_zero_lem_124] at e
    rw [smul_add, e, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, mul_left_comm]
    congr 1
    refine PolynomialRingsNs1402.complex_analytic_exists_lem_2 (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1) ?_
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, PolynomialRingsNs1402.matrix_linear_eq_lem_5380,
      PolynomialRingsNs1402.matrix_linear_eq_lem_7888]
    push_cast
    ring
  rw [mvpoly_poly_eq_lem_4, Pi.smul_apply, matrix_linear_eq_lem_6436 h hG, matrix_linear_eq_lem_6436 h hG, funext shift, matrix_linear_eq_lem_58 hG, ← mul_assoc,
    ← PolynomialRingsNs1402.artin_galois_ne_zero_lem_124, smul_eq_mul, ex, ex, ex, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem mvpoly_poly_finrank_exists_lem_6 : IsMvpolyPolyFinrankExistsPred114 := by
  intro g N k τ hN hk h
  refine Module.finrank_le_of_rank_le (rank_le fun s hs => ?_)
  have form (f : s) : ∃ G : MvPolynomial (MatrixLinearNs1568 (Fin g) N) ℂ, G.IsHomogeneous k ∧
      f.1.1 = fun z => eval (matrixMatrixDef_128 N τ z) G := by
    refine Submodule.span_induction (fun _ hf => hf) ⟨0, isHomogeneous_zero _ _ _, by ext; simp⟩ ?_ ?_ f.1.2
    · rintro _ _ - - ⟨G, hG, rfl⟩ ⟨G', hG', rfl⟩
      exact ⟨G + G', hG.add hG', by ext; simp⟩
    · rintro c _ - ⟨G, hG, rfl⟩
      exact ⟨C c * G, by simpa using (isHomogeneous_C _ c).mul hG, by ext; simp⟩
  choose G hG e using form
  have bound := MatrixLinearNs1282.abs_le_lem_20 h (k := k * N ^ 2) (by positivity) (F := fun f : s => matrixDef_354 N k τ f.1.1)
    (fun f => by rw [e]; exact matrix_linear_eq_of_mvpoly_poly_lem_176 h _) (fun f l => by rw [e]; exact matrix_linear_eq_lem_1344 h (hG f) l) ?_
  · simpa using bound
  rw [Fintype.linearIndependent_iff] at hs ⊢
  refine fun c hc => hs c (Subtype.ext (funext fun z => ?_))
  obtain ⟨P, hP⟩ := MatrixLinearNs1282.polynomial_rings_prop_lem_1754 h
  obtain ⟨a, ha⟩ := P.surjective ((N : ℂ)⁻¹ • z)
  have e₁ := congrFun hc a
  rw [hP] at ha
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixDef_354, ha, Pi.zero_apply,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 hN.ne' : (N : ℂ) ≠ 0), mul_left_comm (c _), ← Finset.mul_sum] at e₁
  simpa using (mul_eq_zero.1 e₁).resolve_left (matrix_linear_ne_zero_lem_362 _)

end CoreArithmeticNs2522
