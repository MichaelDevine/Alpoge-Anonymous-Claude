import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixLinearEqPart4

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K ArtinGaloisNs790 CoreArithmeticNs1650.CoreArithmeticNs2796

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open PolynomialRingsNs1402 in
theorem core_arithmetic_eq_lem_2158 (h : MatrixLinearNs1282 Ω) {b b' : MatrixLinearNs1568 (Fin g) M} {l} (e : IsConvexMeasureExistsPred2 b' = -IsConvexMeasureExistsPred2 b + polynomial_rings_ne_zero_of_matrix_abs_lem l) :
    Arithmetic2.AbelianHeights.matrixDef_668 M Ω b' = ex (-2 * ((IsConvexMeasureExistsPred2 b).1 ⬝ᵥ (polynomial_rings_ne_zero_of_matrix_abs_lem l).2) : ℝ) * Arithmetic2.AbelianHeights.matrixDef_668 M Ω b := by
  have c : ((l.1 ⬝ᵥ l.2 : ℤ) : ℝ) = (polynomial_rings_ne_zero_of_matrix_abs_lem l).1 ⬝ᵥ (polynomial_rings_ne_zero_of_matrix_abs_lem l).2 := by simp [polynomial_rings_ne_zero_of_matrix_abs_lem, dotProduct]
  rw [core_arithmetic_eq_lem_9660 h.1, core_arithmetic_eq_lem_9660 h.1, coreArithmeticDef_2526, coreArithmeticDef_2526, e, complex_analytic_eq_lem_492 h,
    complex_analytic_eq_lem_968, ← artin_galois_ne_zero_lem_124, matrix_linear_eq_lem_3812, matrix_linear_eq_lem_3812, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166,
    complex_analytic_exists_lem_2 (l.1 ⬝ᵥ l.2)]
  rw [← Complex.ofReal_intCast, c]
  simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
    neg_dotProduct, dotProduct_neg, dotProduct_comm (polynomial_rings_ne_zero_of_matrix_abs_lem l).2 (IsConvexMeasureExistsPred2 b).1]
  push_cast
  ring

theorem core_arithmetic_eq_lem_398 {m : ℕ} (m₀ : m ≠ 0) (o : Fin g) (t : MatrixLinearNs1568 (Fin g) 2) :
    ∃ b : MatrixLinearNs1568 (Fin g) (4 * m), IsConvexMeasureExistsPred2 b = (Pi.single o (1 / 4), fun _ => 1 / 4) + IsConvexMeasureExistsPred2 t := by
  have lt (x : Fin 2) {k : ℕ} (hk : k ≤ m) : k + 2 * m * x < 4 * m := by
    have : 2 * m * x ≤ 2 * m * 1 := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ x.2)
    omega
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  refine ⟨(fun j => ⟨(if j = o then m else 0) + 2 * m * t.1 j, lt _ (by split_ifs <;> omega)⟩,
    fun j => ⟨m + 2 * m * t.2 j, lt _ le_rfl⟩), Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · by_cases hj : j = o <;> simp [IsConvexMeasureExistsPred2, hj] <;> field_simp <;> ring
  · simp [IsConvexMeasureExistsPred2]; field_simp; ring

open PolynomialRingsNs1402 in
theorem core_arithmetic_exists_lem_230 (g₀ : g ≠ 0) (h : MatrixLinearNs1282 Ω) (M₀ : M ≠ 0) (h4 : 4 ∣ M) {L : Type} [Field L] {i : L →+* ℂ} {y}
    (hy : Arithmetic2.AbelianHeights.IsAbelianHeightsExistsPred10 i (Arithmetic2.AbelianHeights.matrixDef_668 M Ω) y) : ∃ x, i x = Complex.I := by
  obtain ⟨m, rfl⟩ := h4
  have m₀ : m ≠ 0 := right_ne_zero_of_mul M₀
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 h even_two two_ne_zero (Pi.single o (1 / 4), fun _ => 1 / 4))
  obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_398 m₀ o t
  obtain ⟨b', hb'⟩ := core_arithmetic_eq_lem_398 m₀ o (fun j => if j = o then (t.1 j).rev else t.1 j, fun j => (t.2 j).rev)
  have rev (x : Fin 2) : ((x.rev : ℕ) : ℝ) = 1 - x := by fin_cases x <;> simp
  have e := core_arithmetic_eq_lem_2158 h (b := b) (b' := b')
    (l := (fun j => if j = o then 1 else (t.1 j : ℕ), fun _ => 1)) (by
      rw [hb, hb']
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : j = o <;> simp [IsConvexMeasureExistsPred2, polynomial_rings_ne_zero_of_matrix_abs_lem, hj, rev, -Fin.val_rev] <;> ring
      · simp [IsConvexMeasureExistsPred2, polynomial_rings_ne_zero_of_matrix_abs_lem, rev, -Fin.val_rev]; ring)
  have n : Arithmetic2.AbelianHeights.matrixDef_668 (4 * m) Ω b ≠ 0 := by
    rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, ← hb] at ht
    rw [core_arithmetic_eq_lem_9660 h.1]
    exact mul_ne_zero (torus_fourier_ne_zero_lem_4 _) (right_ne_zero_of_mul ht)
  obtain ⟨κ, hκ⟩ := hy
  rw [← div_eq_iff n, hκ] at e
  rw [hκ] at n
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e n
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul n), ← map_div₀] at e
  have sq : i (y b' / y b) ^ 2 = Complex.I ^ 2 := by
    rw [e, Complex.I_sq, pow_two, ← artin_galois_eq_lem_10166, ← zpow_one (-1 : ℂ), ← artin_galois_ne_zero_lem_124, complex_analytic_exists_lem_2 (-1 - ∑ j, (t.1 j : ℕ))]
    have u : (IsConvexMeasureExistsPred2 b).1 ⬝ᵥ (fun _ => 1) = 1 / 4 + (∑ j, ((t.1 j : ℕ) : ℝ)) / 2 := by
      rw [hb, Prod.fst_add, add_dotProduct, single_dotProduct]
      simp [IsConvexMeasureExistsPred2, dotProduct, Finset.sum_div]
    simp only [polynomial_rings_ne_zero_of_matrix_abs_lem, Int.cast_one, u]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with k | k
  · exact ⟨_, k⟩
  · exact ⟨-_, by rw [map_neg, k, neg_neg]⟩

theorem core_arithmetic_eq_lem_9290 (g₀ : g ≠ 0) {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {j : V (Fin g) →+ CoreArithmeticNs2664 A e}
    (t : SchemesCurvesNs116 A Ω j) (principal : ∀ l, j (polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    (hI : σ Complex.I = Complex.I) (fixed : ∀ P, 256 • P = 0 → val_lt_lem_128 A hσ P = P) : σ (ex (1 / 8)) = ex (1 / 8) := by
  obtain ⟨φ, ga, mor, -⟩ := matrix_linear_eq_lem_12966 t
  have fx (a) (ha : j (256 • a) = 0) : φ ⟨σ, CoreArithmeticNs3620.J.MatrixLinearNs1932.abs_exists_lem hσ⟩ (j a) = j a :=
    (SchemesCurvesNs36.ArtinGaloisNs1088.ext (mor _ _)).trans (fixed _ (by rw [← map_nsmul, ha]))
  have pr := matrix_linear_prop_of_matrix_lem_258 ga ⟨σ, CoreArithmeticNs3620.J.MatrixLinearNs1932.abs_exists_lem hσ⟩ (fun a ha => fx a (by
    rw [show 256 • a = 32 • 8 • a from mul_nsmul' a 32 8, map_nsmul, ha, nsmul_zero])) hI
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  have tor (l) : j (256 • (256 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem l) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num), principal]
  have k := pr 256 _ _ _ _ (by norm_num) (tor (Pi.single o 1, 0)) (tor (0, Pi.single o 1)) ⟨_, fx _ (tor _)⟩
    ⟨_, fx _ (tor _)⟩
  have s : sym ((256 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem (Pi.single o 1, 0)) ((256 : ℝ)⁻¹ • polynomial_rings_ne_zero_of_matrix_abs_lem (0, Pi.single o 1)) = 1 / 65536 := by
    rw [PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, PolynomialRingsNs1402.matrix_linear_eq_lem_4696]
    simp
    norm_num
  rw [SchemesCurvesNs286.T.SchemesCurvesNs546.artin_galois_le_lem_2234, LinearMap.mk₂_apply, s, ← polynomial_rings_eq_lem_2928, ← polynomial_rings_eq_lem_2928] at k
  convert k using 2 <;> push_cast <;> norm_num

end CoreArithmeticNs2522
