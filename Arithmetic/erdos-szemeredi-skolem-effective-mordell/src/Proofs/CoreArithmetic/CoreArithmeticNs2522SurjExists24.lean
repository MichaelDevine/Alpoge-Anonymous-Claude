import Proofs.CoreArithmetic.CoreArithmeticNs2522MvpolyPolyEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraphEqPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixStruct36 g}

private theorem surj_exists_lem_24 (hM : M ≠ 0) (f : V (Fin g) → V (Fin g))
    (h₁ : ∀ b : MatrixLinearNs1568 (Fin g) M, CoreArithmeticNs22 M (f (IsConvexMeasureExistsPred2 b)) 0)
    (h₂ : ∀ b : MatrixLinearNs1568 (Fin g) M, ∃ b' : MatrixLinearNs1568 (Fin g) M, CoreArithmeticNs22 1 (f (IsConvexMeasureExistsPred2 b')) (IsConvexMeasureExistsPred2 b)) :
    ∃ (σ : MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M) (η : MatrixLinearNs1568 (Fin g) M → ℂ), Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧ (∀ b, CoreArithmeticNs22 1 (f (IsConvexMeasureExistsPred2 b)) (IsConvexMeasureExistsPred2 (σ b))) ∧ ∀ e Ω z b,
        coreArithmeticDef_2526 b • matrixDef_430 e Ω z (f (IsConvexMeasureExistsPred2 b)) = η b • coreArithmeticDef_2526 (σ b) • matrixDef_430 e Ω z (IsConvexMeasureExistsPred2 (σ b)) := by
  have h₃ (b : MatrixLinearNs1568 (Fin g) M) : ∃ (b' : MatrixLinearNs1568 (Fin g) M) (l : _), f (IsConvexMeasureExistsPred2 b) = IsConvexMeasureExistsPred2 b' + polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    obtain ⟨b', l, e⟩ := (h₁ b).convex_measure_eq_zero_lem_962 hM
    exact ⟨b', l, by simpa [core_arithmetic_eq_lem_118, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : CoreArithmeticNs22 1 (f (IsConvexMeasureExistsPred2 b)) (IsConvexMeasureExistsPred2 (σ b)) := ⟨l b, by simp [hσ, core_arithmetic_eq_lem_118]⟩
  refine ⟨σ, fun b => coreArithmeticDef_2526 b * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (IsConvexMeasureExistsPred2 (σ b)) (polynomial_rings_ne_zero_of_matrix_abs_lem (l b))) / coreArithmeticDef_2526 (σ b),
    fun b => (h₂ b).imp fun b' e => combinatorics_graph_eq_lem_5174 ((h₄ b').symm.trans e), fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : MatrixLinearNs1568 (Fin g) M) : coreArithmeticDef_2526 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, abs_ne_zero_lem_282, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, combinatorics_graph_eq_lem_5814 hM]
    simp
  · rw [hσ, matrix_linear_eq_lem_6692, smul_smul, smul_smul, div_mul_cancel₀ _ (show coreArithmeticDef_2526 (σ b) ≠ 0 from PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _)]

theorem CoreArithmeticNs194.core_arithmetic_exists_of_matrix_lem_24 (T : CoreArithmeticNs194 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : CoreArithmeticNs1942 g M, ∀ Ω W κ a, MatrixLinearNs1282 Ω → MatrixLinearNs1282 W → T.MatrixLinearNs1850 Ω W κ →
      s.CoreArithmeticNs3616 (Ω, convex_measure_exists_lem_240 Ω a) (W, convex_measure_exists_lem_240 W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.combinatorics_graph_eq_lem_5444
  obtain ⟨σ, η, hσ, hη, hc, artin_galois_le_lem_3434⟩ := surj_exists_lem_24 hM γ.map (fun b => ((γ.prop_fld_1958 M _ _).2
    (matrix_linear_eq_lem_5776 hM dvd_rfl b)).trans (γ.map_zero.core_arithmetic_prop_lem_3772 h₂ hM))
    fun b => γ.core_arithmetic_prop_lem_3702 hM h₂ (matrix_linear_eq_lem_5776 hM dvd_rfl b)
  have k (b : MatrixLinearNs1568 (Fin g) M) : (γ.phase (IsConvexMeasureExistsPred2 b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, ← core_arithmetic_eq_lem_118, γ.combinatorics_graph_eq_lem_258 M _ h₂, one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (IsConvexMeasureExistsPred2 b) * η b) fun b => γ.phase (IsConvexMeasureExistsPred2 b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a h_step_hyp_61992 hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ := hχ q ((γ.prop_fld_1958 4 _ _).1 (hq.trans (γ.map_zero.core_arithmetic_prop_lem_3772 (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.polynomial_rings_eq_lem_88 two_ne_zero (one_dvd 2)).trans ((γ.prop_fld_1958 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := matrix_exists_lem_140 h_step_hyp_61992 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.core_arithmetic_exists_of_matrix_lem_10 h_step_hyp_61992 hW
  obtain ⟨d₃, B₃, h_step_hyp_42398, t₃, e₃⟩ := matrix_exists_lem_140 hW (convex_measure_exists_lem_240 W (T.map a)) (-T.map a)
  have z₃ : convex_measure_exists_lem_240 W (T.map a) + convex_measure_exists_lem_240 W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), matrix_linear_eq_lem_5394]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) h_step_hyp_42398, B₃ * B₂ * B₁, by simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (IsConvexMeasureExistsPred2 b) * η b) • derivAbsDef_20 M _ (.inl (σ b))) ᵥ* _
    rw [matrix_linear_eq_lem_1226 h_step_hyp_61992, matrix_linear_eq_lem_1226 hW, mul_smul, ← artin_galois_le_lem_3434, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (IsConvexMeasureExistsPred2 b) * η b) • derivAbsDef_20 M _ (.inr (σ b))) ᵥ* _
    rw [matrix_linear_eq_lem_2634 h_step_hyp_61992, matrix_linear_eq_lem_2634 hW, mul_smul (γ.phase _), ← artin_galois_le_lem_3434, (e₁ _).2, e₂, (e₃ _).2, hφ, hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : ex (sym (IsConvexMeasureExistsPred2 b) a) * ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map a + T.map (IsConvexMeasureExistsPred2 b))) *
        ex (sym (T.map a + (T.map (IsConvexMeasureExistsPred2 b) + core_arithmetic_eq_lem_118 2 T.det_eq_lem_278)) (-T.map a)) =
        ex (sym (core_arithmetic_eq_lem_118 2 T.det_eq_lem_278) (T.map (IsConvexMeasureExistsPred2 b))) := by
      rw [← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← ofReal_add, ← ofReal_add, ← T.sym_map (IsConvexMeasureExistsPred2 b)]
      congr 2
      simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination coreArithmeticDef_2526 b * d₁ * κ * d₃ * e

theorem core_arithmetic_prop_lem_1742 (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ s : CoreArithmeticNs1942 g M,
    ∀ Ω z, MatrixLinearNs1282 Ω → s.CoreArithmeticNs3616 (Ω, z + convex_measure_exists_lem_240 Ω (core_arithmetic_eq_lem_118 M l)) (Ω, z) := by
  have h₀ : CoreArithmeticNs22 M (core_arithmetic_eq_lem_118 M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, artin_galois_le_lem_3434⟩ := surj_exists_lem_24 hM (core_arithmetic_eq_lem_118 M l + ·) (fun b => (core_arithmetic_iff_lem_706 _ b).trans h₀)
    fun b => (((matrix_linear_eq_lem_5776 hM dvd_rfl b).trans h₀.symm).convex_measure_eq_zero_lem_962 hM).imp fun _ => CoreArithmeticNs22.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b => ex (sym (IsConvexMeasureExistsPred2 b) (core_arithmetic_eq_lem_118 M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z h_step_hyp_61992 => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, core_arithmetic_eq_lem_118, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_7888, PolynomialRingsNs1402.matrix_linear_eq_lem_4696]
    generalize (PolynomialRingsNs1402.up b).1 ⬝ᵥ l.2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ l.1 = k
    rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := matrix_exists_lem_140 h_step_hyp_61992 z (core_arithmetic_eq_lem_118 M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • derivAbsDef_20 M _ (.inl b)) ᵥ* _
    rw [matrix_linear_eq_lem_1226 h_step_hyp_61992, matrix_linear_eq_lem_1226 h_step_hyp_61992, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((ex (sym (IsConvexMeasureExistsPred2 b) (core_arithmetic_eq_lem_118 M l)) * η b) • derivAbsDef_20 M _ (.inr (σ b))) ᵥ* _
    rw [matrix_linear_eq_lem_2634 h_step_hyp_61992, matrix_linear_eq_lem_2634 h_step_hyp_61992, mul_smul, ← artin_galois_le_lem_3434, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end CoreArithmeticNs2522
