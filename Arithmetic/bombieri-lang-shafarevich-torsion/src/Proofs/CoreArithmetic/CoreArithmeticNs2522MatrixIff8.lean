import Proofs.CoreArithmetic.CoreArithmeticNs2522ComplexAnalyticNs156
import Proofs.PolynomialRings.CoreArithmeticNs2522MatrixIff8

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : V (Fin g) →ₗ[ℝ] V (Fin g)} {T : V (Fin c) →ₗ[ℝ] V (Fin g)} {Λ : AddSubgroup (V (Fin g))}

private theorem matrix_iff_lem_8 {z : Fin g → ℂ} : z ∈ matrixMatrixDef_12 Ω ↔ ∃ l, convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      convex_measure_exists_lem_240 Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [convex_measure_exists_lem_240, polynomial_rings_ne_zero_of_matrix_abs_lem, artinGaloisDef_132, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, core_arithmetic_eq_lem_15176⟩ => ⟨_, (e v).symm.trans core_arithmetic_eq_lem_15176⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem diff_eq_lem_98 (h : MatrixLinearNs1282 Ω) (N : ℕ) : Differentiable ℂ (abelianHeightsDef_556 N Ω) :=
  differentiableOn_univ.1 (analytic_eq_of_diff_on_diff_lem_10 (E := Fin g → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) N).differentiableOn

private theorem sum_exists_lem_154 (t x y : ℂ) (m : ℕ) : ex t * x * (ex t * y) ^ m = ex ((m + 1) * t) * (x * y ^ m) := by
  rw [mul_pow, add_mul, PolynomialRingsNs1402.artin_galois_eq_lem_10166, one_mul, ex, ex, ← Complex.exp_nat_mul, mul_left_comm (m : ℂ)]
  ring

private theorem sum_eq_lem_2182 (h : MatrixLinearNs1282 Ω) (hN : Even N) (N₀ : N ≠ 0) : ∃ m : ℕ, ∀ b b', ∃ u : MatrixLinearNs1568 (Fin g) N → ℂ,
    ∀ z, abelianHeightsDef_556 2 Ω z b * abelianHeightsDef_556 2 Ω z b' ^ m = ∑ i, u i * abelianHeightsDef_556 N Ω z i := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m : ℂ) + 1) * 2 ^ 2 = N ^ 2 := by
    obtain ⟨k, rfl⟩ := hN
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 (show k ≠ 0 by omega))
    refine ⟨m, ?_⟩
    rw [← Nat.cast_succ, ← hm]
    push_cast
    ring
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have N₂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have e (a b b') : suppCoeffDef 2 Ω a b * suppCoeffDef 2 Ω a b' ^ m =
      ex (N ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a)) * (abelianHeightsDef_556 2 Ω (convex_measure_exists_lem_240 Ω a) b * abelianHeightsDef_556 2 Ω (convex_measure_exists_lem_240 Ω a) b' ^ m) := by
    simp only [h.complex_analytic_eq_lem_190, Pi.smul_apply, smul_eq_mul, sum_exists_lem_154]
    rw [← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm]
  refine ⟨m, fun b b' => ?_⟩
  have d (b) : Differentiable ℂ fun z => abelianHeightsDef_556 2 Ω ((N : ℂ)⁻¹ • z) b :=
    differentiable_pi.1 ((diff_eq_lem_98 h 2).comp (by fun_prop)) b
  obtain ⟨u, hu⟩ := h.submodule_abs_le_of_matrix_lem (F := fun x => suppCoeffDef 2 Ω ((N : ℝ)⁻¹ • x) b * suppCoeffDef 2 Ω ((N : ℝ)⁻¹ • x) b' ^ m) hN N₀
    ⟨_, (d b).mul ((d b').pow m), fun a => by
      simp only [e, matrix_linear_eq_lem_5394, Prod.smul_fst, matrix_linear_eq_lem_558, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
      push_cast
      congr 2
      field_simp⟩ fun l => funext fun a => by
      simp only [mvpoly_poly_eq_lem_4, smul_add, inv_smul_smul₀ N₁, h.complex_analytic_eq_lem_546 even_two, Pi.smul_apply, smul_eq_mul, sum_exists_lem_154]
      rw [← mul_assoc, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← mul_assoc (_ + _ : ℂ), Nat.cast_ofNat, hm, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_lem_5380,
        PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214]
      convert one_mul _
      convert PolynomialRingsNs1402.torus_fourier_ne_zero_lem
      push_cast
      field_simp
      ring
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  refine ⟨u, fun z => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  have k := congrFun hu ((N : ℝ) • a)
  simp only [inv_smul_smul₀ N₁, e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at k
  refine mul_left_cancel₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _) (hP ▸ k.trans ?_)
  rw [Finset.mul_sum, hP]
  exact Finset.sum_congr rfl fun i _ => (congrArg _ (congrFun (h.complex_analytic_eq_lem_190 N a) i)).trans (mul_left_comm _ _ _)

theorem core_arithmetic_eq_lem_1250 (h : MatrixLinearNs1282 Ω) (hN : Even N) (N₀ : N ≠ 0) : ComplexAnalyticNs28 (abelianHeightsDef_556 N Ω) (matrixMatrixDef_12 Ω) := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have e : ∀ a, abelianHeightsDef_556 N Ω (P a) = ex (-((N : ℂ) ^ 2 * (artinGaloisDef_132 a.1 ⬝ᵥ convex_measure_exists_lem_240 Ω a))) • suppCoeffDef N Ω a := fun a => by
    rw [h.complex_analytic_eq_lem_190, smul_smul, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, neg_add_cancel, PolynomialRingsNs1402.torus_fourier_ne_zero_lem, one_smul, hP]
  have ne : ∀ z, abelianHeightsDef_556 N Ω z ≠ 0 := fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _) (h.abelian_heights_ne_zero_lem_360 hN N₀ a)
  obtain ⟨m, hm⟩ := sum_eq_lem_2182 h hN N₀
  refine ⟨diff_eq_lem_98 h N, ne, fun z t κ k => ?_, fun z w => ⟨fun ⟨κ, k⟩ => ?_, fun k => ?_⟩,
    (polynomial_rings_eq_lem_1352 h).compact⟩
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_1352 h).ne_zero z)
    have b₁ : abelianHeightsDef_556 2 Ω z b' ^ m ≠ 0 := pow_ne_zero _ b₀
    refine h.complex_analytic_eq_zero_of_deriv_lem (z := z) (c := κ - m * abelianHeightsDef_556 2 Ω z b' ^ (m - 1) * fderiv ℂ (abelianHeightsDef_556 2 Ω) z t b' / abelianHeightsDef_556 2 Ω z b' ^ m)
      (funext fun b => ?_)
    obtain ⟨u, hu⟩ := hm b b'
    have d₁ := hasDerivAt_pi.1 (has_deriv_deriv_eq_of_diff_lem_16 (diff_eq_lem_98 h 2) z 0 t)
    have d₂ := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_pi.1 (has_deriv_deriv_eq_of_diff_lem_16 (diff_eq_lem_98 h N) z 0 t) i).const_mul (u i)
    simp only [← hu] at d₂
    have d₃ := d₂.unique ((d₁ b).fun_mul ((d₁ b').fun_pow m))
    simp only [add_zero, zero_smul, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, ← Finset.mul_sum, ← hu] at d₃
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -d₃
  · obtain ⟨b', b₀⟩ := Function.ne_iff.1 ((polynomial_rings_eq_lem_1352 h).ne_zero w)
    have key (b) : abelianHeightsDef_556 2 Ω z b * abelianHeightsDef_556 2 Ω z b' ^ m = κ * (abelianHeightsDef_556 2 Ω w b * abelianHeightsDef_556 2 Ω w b' ^ m) := by
      obtain ⟨u, hu⟩ := hm b b'
      simp only [hu, k, Pi.smul_apply, smul_eq_mul, mul_left_comm _ κ, Finset.mul_sum]
    have b₁ : abelianHeightsDef_556 2 Ω z b' ^ m ≠ 0 := right_ne_zero_of_mul (key b' ▸ mul_ne_zero
      (fun o => ne z (by rw [k, o, zero_smul])) (mul_ne_zero b₀ (pow_ne_zero _ b₀)))
    refine ((polynomial_rings_eq_lem_1352 h).fibre z w).1 ⟨κ * abelianHeightsDef_556 2 Ω w b' ^ m / abelianHeightsDef_556 2 Ω z b' ^ m, funext fun b => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b₁, key]
    ring
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨l, hl⟩ := matrix_iff_lem_8.1 k
    rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
    rw [e, e, ← hl, h.complex_analytic_eq_lem_546 hN, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _)]⟩

theorem MatrixLinearNs2426.matrix_linear_ne_zero_lem_524 (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h : MatrixLinearNs2426 Ω Ω' T) (hN : Even N) (N₀ : N ≠ 0) (δ₀ : δ ≠ 0)
    (exponent : ∀ l, ∃ l', T (δ • polynomial_rings_ne_zero_of_matrix_abs_lem l) = polynomial_rings_ne_zero_of_matrix_abs_lem l') : ∃ f L, ComplexAnalyticNs28 f L ∧
      (∀ a, convex_measure_exists_lem_240 Ω' a ∈ L ↔ ∃ l, T a = (N : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ f (convex_measure_exists_lem_240 Ω' a) = κ • core_arithmetic_nonempty_lem N Ω (T a) := by
  obtain ⟨P, hP⟩ := h_step_hyp_61992.polynomial_rings_prop_lem_1754
  obtain ⟨Q, hQ⟩ := h.absDef_314.polynomial_rings_prop_lem_1754
  obtain ⟨A, hA⟩ := h.linear
  have E := core_arithmetic_eq_lem_1250 h_step_hyp_61992 hN N₀
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let B : (Fin c → ℂ) →L[ℂ] (Fin g → ℂ) := (N : ℂ)⁻¹ • A.mulVecLin.toContinuousLinearMap
  have hB (a) : B (convex_measure_exists_lem_240 Ω' a) = convex_measure_exists_lem_240 Ω ((N : ℝ)⁻¹ • T a) := by
    rw [matrix_linear_eq_lem_5394, hA]
    simp [B]
  have mem (a) : B (convex_measure_exists_lem_240 Ω' a) ∈ matrixMatrixDef_12 Ω ↔ ∃ l, T a = (N : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by
    rw [hB, matrix_iff_lem_8, ← hP]
    exact exists_congr fun l => by rw [P.injective.eq_iff, eq_inv_smul_iff₀ N₁, eq_comm]
  refine ⟨abelianHeightsDef_556 N Ω ∘ B, (matrixMatrixDef_12 Ω).comap B.toLinearMap.toAddMonoidHom,
    ⟨E.differentiable.comp B.differentiable, fun z => E.ne_zero _, fun z t κ k => ?_, fun z w => ?_,
      Q '' Metric.closedBall 0 (N * δ), (isCompact_closedBall _ _).image Q.continuous, fun z => ?_⟩, mem,
    fun a => ⟨(ex ((N : ℂ) ^ 2 * (artinGaloisDef_132 ((N : ℝ)⁻¹ • T a).1 ⬝ᵥ convex_measure_exists_lem_240 Ω ((N : ℝ)⁻¹ • T a))))⁻¹,
      inv_ne_zero (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), ?_⟩⟩
  · rw [fderiv_comp z (E.differentiable _) B.differentiableAt, B.fderiv] at k
    obtain ⟨a, rfl⟩ := Q.surjective t
    have e : B (Q a) = 0 := E.deriv_eq_zero_fld _ _ _ k
    rw [hQ, hB, ← hP, P.map_eq_zero_iff, smul_eq_zero_iff_right (inv_ne_zero N₁)] at e
    have e' := h.form a (-a.2, a.1)
    rw [e] at e'
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add, sub_zero] at e'
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Q.map_eq_zero_iff.2 (Prod.ext (dotProduct_self_eq_zero.1 (by linarith))
      (dotProduct_self_eq_zero.1 (by linarith)))
  · exact (E.fibre _ _).trans (by rw [← map_sub]; rfl)
  · obtain ⟨a, rfl⟩ := Q.surjective z
    have p : (0 : ℝ) < N * δ := by positivity
    obtain ⟨a, rfl⟩ : ∃ a', ((N : ℝ) * δ) • a' = a := ⟨_, smul_inv_smul₀ p.ne' a⟩
    refine ⟨Q (((N : ℝ) * δ) • (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i))), ⟨_, ?_, rfl⟩, ?_⟩
    · have hx : ∀ x : Fin c → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg p.le]
      exact mul_le_of_le_one_right p.le (max_le (hx _) (hx _))
    · obtain ⟨l, hl⟩ := exponent (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋)
      rw [← map_sub, hQ]
      refine (mem _).2 ⟨l, ?_⟩
      rw [← hl, ← map_smul, ← smul_sub, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ]
      refine congrArg (fun y => T ((N : ℝ) • δ • y)) ?_
      ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
  · rw [Function.comp_apply, hB, eq_inv_smul_iff₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _), ← h_step_hyp_61992.complex_analytic_eq_lem_190]
    funext b
    rw [witt_subspace_ne_zero_lem_248 h_step_hyp_61992, CoreArithmeticNs1168.K.suppCoeffDef, smul_inv_smul₀ N₁]

end CoreArithmeticNs2522
