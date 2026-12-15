import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticNs3030
import Proofs.CoreArithmetic.CoreArithmeticNs2522CombinatoricsGraph1286

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def matrixMatrixDef_100 (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) : V (Fin g) →ₗ[ℝ] V (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

theorem core_arithmetic_eq_lem_13472 (a : V (Fin g)) :
    Sum.elim (matrixMatrixDef_100 Φ a).1 (matrixMatrixDef_100 Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

theorem matrix_exists_lem_148 (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ l', matrixMatrixDef_100 Φ (polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)), ?_⟩
  ext i
  · exact (congrFun (core_arithmetic_eq_lem_13472 Φ _) (.inl i)).trans (by simp [polynomial_rings_ne_zero_of_matrix_abs_lem, mulVec, dotProduct])
  · exact (congrFun (core_arithmetic_eq_lem_13472 Φ _) (.inr i)).trans (by simp [polynomial_rings_ne_zero_of_matrix_abs_lem, mulVec, dotProduct])

theorem core_arithmetic_eq_of_matrix_lem_326 {A : Matrix (Fin h) (Fin g) ℂ} (e : A * matrixMatrixDef_136 Ω = matrixMatrixDef_136 W * Φ.map ((↑) : ℤ → ℂ))
    (a : V (Fin g)) : convex_measure_exists_lem_240 W (matrixMatrixDef_100 Φ a) = A *ᵥ convex_measure_exists_lem_240 Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
      convex_measure_exists_lem_240 X a = matrixMatrixDef_136 X *ᵥ artinGaloisDef_132 (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, core_arithmetic_eq_lem_13472, ← mulVec_mulVec]
  congr 1
  ext i
  simp [artinGaloisDef_132, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem core_arithmetic_eq_lem_23198 (a b : V (Fin g)) :
    sym a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [sym, neg_mulVec, sub_eq_neg_add]

theorem sum_eq_of_matrix_lem_278 {r : ℕ} {Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : V (Fin g)) :
    ∑ i, sym (matrixMatrixDef_100 (Φ i) a) (matrixMatrixDef_100 (Φ i) b) = k ^ 2 * sym a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) := e'
  rw [core_arithmetic_eq_lem_23198, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [core_arithmetic_eq_lem_23198, core_arithmetic_eq_lem_13472, core_arithmetic_eq_lem_13472, m, m, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem CoreArithmeticNs3030.sum_prod_exists_lem_2 (s : CoreArithmeticNs3030 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (hW : MatrixLinearNs1282 W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : MatrixLinearNs1568 (Fin g) (2 * k) → ℂ) (s : _ → Fin r → MatrixLinearNs1568 (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * matrixMatrixDef_44 M Ω b = ∑ d, u d * ∏ i, matrixMatrixDef_44 (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 hW even_two two_ne_zero 0)
  rw [witt_subspace_ne_zero_lem_248 hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • matrixMatrixDef_100 (Φ i)
  have form (a b) : ∑ i, 1 * sym (T i a) (T i b) = 1 * sym a b := by
    simp only [T, LinearMap.smul_apply, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888, ← Finset.mul_sum, sum_eq_of_matrix_lem_278 hΦ]
    field_simp
  have artin_galois_prop_lem_1672 := ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem h_step_hyp_61992 (fun _ => hW) (fun _ => hW.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 hW (IsConvexMeasureExistsPred2 β)) T (fun i => ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by rw [LinearMap.smul_apply, matrix_linear_eq_lem_5394, core_arithmetic_eq_of_matrix_lem_326 _ (hA i), smul_mulVec]; rfl) form
  choose c hc using matrix_linear_eq_lem_6592 (m := 2 * k) h_step_hyp_61992 (even_two_mul k) artin_galois_prop_lem_1672 fun l => funext fun x => by
    obtain ⟨w, hw⟩ := matrix_linear_exists_lem_1284 β
    have shift (i) : mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 W) (T i (x + ((2 * k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l)) =
        ex (-(1 * sym (T i (((2 * k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l)) (T i x) : ℝ)) * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 W) (T i x) := by
      obtain ⟨l', e⟩ := matrix_exists_lem_148 (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, matrix_linear_eq_zero_lem_1018]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, complex_analytic_eq_lem_326 hW, ← artin_galois_ne_zero_lem_124, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, ← matrix_linear_eq_lem_5380,
        show (2 : ℝ) • IsConvexMeasureExistsPred2 β = polynomial_rings_ne_zero_of_matrix_abs_lem w from hw, matrix_linear_eq_lem_4696, one_mul]
      congr 1
      refine complex_analytic_exists_lem_2 (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [mvpoly_poly_eq_lem_4, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib, ← sum_prod_mem_lem_24, ← mul_assoc, ← artin_galois_eq_lem_10166,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel, torus_fourier_ne_zero_lem, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (card_eq_zero_of_sum_lem (m := 2 * k) (F := fun a => ∏ i, mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero, smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : MatrixLinearNs1568 (Fin g) (2 * k)) (i) : ∃ (u : ℂ) (s : MatrixLinearNs1568 (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 β) (CoreArithmeticNs1748 W) (T i (IsConvexMeasureExistsPred2 b - IsConvexMeasureExistsPred2 e + polynomial_rings_ne_zero_of_matrix_abs_lem (up d))) = u * matrixMatrixDef_44 (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ := matrix_exists_lem_148 (Φ i) ((2 * k : ℤ) • up b + (-M : ℤ) • up e + (2 * M * k : ℤ) • up d)
    convert core_arithmetic_exists_lem_702 hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by ring⟩ l β
    rw [core_arithmetic_eq_lem_118, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, matrix_linear_lt_lem_124, matrix_linear_lt_lem_124, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_zero_lem_1018, matrix_linear_eq_zero_lem_1018,
      witt_eq_of_prime_lem_20, witt_eq_of_prime_lem_20]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : IsRat (IsConvexMeasureExistsPred2 b - IsConvexMeasureExistsPred2 e) := by simpa [sub_eq_add_neg] using matrix_linear_eq_lem_1376 (matrix_linear_exists_lem_354 b) (convex_measure_prop_of_zmod_lem_308 (matrix_linear_exists_lem_354 e) (-1))
  refine ⟨_, s, fun d => (core_arithmetic_prop_lem_2496 (matrix_linear_exists_lem_354 e) rat (-1)).mul
    ((core_arithmetic_prop_lem_2496 (matrix_linear_exists_lem_354 e) (matrix_linear_eq_lem_1662 (up d)) (-2)).mul ((combinatorics_graph_prop_lem_1286 ((up d).1 ⬝ᵥ (up d).2 : ℤ)).mul
      ((core_arithmetic_prop_lem_2496 (matrix_linear_eq_lem_1662 (up d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ => hu d i)))), ?_⟩
  have q := congrFun (hc e) (IsConvexMeasureExistsPred2 b - IsConvexMeasureExistsPred2 e)
  simp only [P, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mvpoly_poly_eq_lem_4.eq_1 1 (polynomial_rings_ne_zero_of_matrix_abs_lem _), mvpoly_poly_eq_lem_4.eq_1 1 (IsConvexMeasureExistsPred2 e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (ex _), ← artin_galois_eq_lem_10166, neg_mul, neg_add_cancel, torus_fourier_ne_zero_lem, one_mul, matrixMatrixDef_44]

end CoreArithmeticNs2522
