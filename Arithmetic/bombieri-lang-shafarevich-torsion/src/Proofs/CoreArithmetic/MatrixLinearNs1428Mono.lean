import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

theorem MatrixLinearNs466.mono {v : complexAnalyticDef_90 g} (core_arithmetic_eq_lem_15176 : v ∈ ArtinGaloisNs2080 g) {X X' : ℝ} (h : MatrixLinearNs466 v X) (hX : X ≤ X') : MatrixLinearNs466 v X' :=
  ⟨fun p => (h.1 p).trans hX, fun m => (h.2 m).trans (mul_le_mul_of_nonneg_right hX
    (by simpa using core_arithmetic_eq_lem_15176.2.posSemidef.dotProduct_mulVec_nonneg m))⟩

def coreArithmeticDef_396 (g : ℕ) : Subalgebra ℂ (complexAnalyticDef_90 g → ℂ) where
  carrier := {F | ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ v ∈ ArtinGaloisNs2080 g, ∀ X : ℝ, 1 ≤ X → MatrixLinearNs466 v X → ‖F v‖ ≤ C * X ^ n}
  mul_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C * C', n + n', mul_nonneg hC hC', fun v core_arithmetic_eq_lem_15176 X hX hs => ?_⟩
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h v core_arithmetic_eq_lem_15176 X hX hs) (h' v core_arithmetic_eq_lem_15176 X hX hs) (norm_nonneg _) (by positivity)
  add_mem' := by
    rintro F F' ⟨C, n, hC, h⟩ ⟨C', n', hC', h'⟩
    refine ⟨C + C', n + n', add_nonneg hC hC', fun v core_arithmetic_eq_lem_15176 X hX hs => (norm_add_le _ _).trans ?_⟩
    rw [add_mul]
    exact add_le_add
      ((h v core_arithmetic_eq_lem_15176 X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC))
      ((h' v core_arithmetic_eq_lem_15176 X hX hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hC'))
  algebraMap_mem' := fun c => ⟨‖c‖, 0, norm_nonneg _, fun v _ X _ _ => by simp⟩

theorem CombinatoricsGraphNs754.coreArithmeticDef_396 {F : complexAnalyticDef_90 g → ℂ} (h : CombinatoricsGraphNs754 F) : F ∈ coreArithmeticDef_396 g := by
  obtain ⟨-, C, n, h⟩ := h
  exact ⟨|C|, n, abs_nonneg _, fun v core_arithmetic_eq_lem_15176 X hX hs =>
    (h v core_arithmetic_eq_lem_15176 X hX hs).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))⟩

theorem det_norm_mem_lem_4 (γ : IsMultiplicativeSpectrumPoint g) : (fun v : complexAnalyticDef_90 g => ((‖(den γ.1 (sym v)).det‖ : ℝ) : ℂ)) ∈ coreArithmeticDef_396 g := by
  have hs : MatrixLinearNs382 (coreArithmeticDef_396 g) (sym (g := g)) := fun i j =>
    ⟨1, 1, zero_le_one, fun v _ X _ hs => by simpa [matrix_linear_lt_lem_346] using hs.1 _⟩
  obtain ⟨C, n, hC, h⟩ := MatrixLinearNs382.det (𝓜 := coreArithmeticDef_396 g) (f := fun v => den γ.1 (sym v)) fun i j =>
    (coreArithmeticDef_396 g).add_mem (((MatrixLinearNs382.const _).mul hs) i j) (matrix_mem_lem_250 _)
  exact ⟨C, n, hC, fun v core_arithmetic_eq_lem_15176 X hX hs => by simpa using h v core_arithmetic_eq_lem_15176 X hX hs⟩

theorem exp_le_lem_118 (N : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
    (1 + t) ^ N * Real.exp (-(δ * t)) ≤ C := by
  refine ⟨N.factorial * Real.exp δ / δ ^ N, fun t ht => ?_⟩
  have h := Real.pow_div_factorial_le_exp (δ * (1 + t)) (by positivity) N
  rw [div_le_iff₀ (by positivity), mul_pow, mul_add, mul_one, Real.exp_add] at h
  rw [le_div_iff₀ (by positivity), Real.exp_neg]
  have h2 := Real.exp_pos (δ * t)
  calc (1 + t) ^ N * (Real.exp (δ * t))⁻¹ * δ ^ N = δ ^ N * (1 + t) ^ N * (Real.exp (δ * t))⁻¹ := by ring
    _ ≤ Real.exp δ * Real.exp (δ * t) * N.factorial * (Real.exp (δ * t))⁻¹ := by gcongr
    _ = _ := by field_simp

theorem core_arithmetic_eq_lem_6108 {c c' : ℝ} (h0 : 0 < c') (hc : c' ≤ c) {τ : ArtinGaloisNs1088 g} (h : CombinatoricsGraphNs10 c τ) : CombinatoricsGraphNs10 c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i),
    fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg ((h0.le.trans hc).trans (h.2.1 i)) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩

theorem norm_le_lem_392 (core_arithmetic_eq_lem_9840 : CoreArithmeticNs820) (complex_analytic_mem_lem_50 : IsComplexAnalyticEqPred162) (val_fld_878 : IsComplexAnalyticExistsPred24) {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hM : 0 < M)
    (hc : 0 < c) (hB : Base g M c 𝒯) {T : Finset (MatrixLinearNs1568 g M)} (hT : T ∈ 𝒯) (k : ℕ) {F : complexAnalyticDef_90 g → ℂ} (hF : CombinatoricsGraphNs754 F)
    (γ : IsMultiplicativeSpectrumPoint g) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ ArtinGaloisNs2080 g, CombinatoricsGraphNs10 c (sym (complexAnalyticDef_36 γ v)) →
      ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v) * F v‖ ≤ C * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖ ^ (k + 4 ^ g) := by
  obtain ⟨C1, h1⟩ := (val_fld_878 g).2 c hc
  obtain ⟨ArtinGaloisNs674, h2⟩ := (val_fld_878 g).1 γ⁻¹
  obtain ⟨MatrixLinearNs1582, n, val_fld_1626, h3⟩ := (coreArithmeticDef_396 g).mul_mem ((coreArithmeticDef_396 g).pow_mem ((coreArithmeticDef_396 g).add_mem (coreArithmeticDef_396 g).one_mem (det_norm_mem_lem_4 γ)) k)
    hF.coreArithmeticDef_396
  obtain ⟨PolynomialRingsNs1868, δ, hδ, h4⟩ := hB.decay
  obtain ⟨PolynomialRingsNs2338, h5⟩ := exp_le_lem_118 (6 * n) hδ
  obtain ⟨π, ζ, hζ, hπ, hs⟩ := hB.mono γ
  refine ⟨|PolynomialRingsNs1868| * (MatrixLinearNs1582 * ((|ArtinGaloisNs674| + 1) * (|C1| + 1) ^ 6) ^ n) * |PolynomialRingsNs2338| / δ ^ (k + 4 ^ g), by positivity, fun v core_arithmetic_eq_lem_15176 hr => ?_⟩
  obtain ⟨hd, hv', -, hact⟩ := (core_arithmetic_eq_lem_9840 g).2.2.2 γ v core_arithmetic_eq_lem_15176
  obtain ⟨s, hs1, det_eq_lem_132⟩ := hs _ core_arithmetic_eq_lem_15176
  rw [← ((complex_analytic_mem_lem_50 g v).2 γ hd).2.1] at det_eq_lem_132
  set t := sumDef_590 (sym (complexAnalyticDef_36 γ v)) with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := Finset.sum_nonneg fun i _ => hc.le.trans (hr.2.1 i)
  have hX : 1 ≤ (|C1| + 1) * (1 + t) := one_le_mul_of_one_le_of_one_le (by simp) (by linarith)
  have matrix_linear_mem_lem_1776 : MatrixLinearNs466 (complexAnalyticDef_36 γ v) ((|C1| + 1) * (1 + t)) := by
    have := h1 _ hr
    rw [core_arithmetic_eq_lem_766] at this
    exact this.mono hv' (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C1]) (by linarith))
  have matrix_linear_ne_zero_lem_38 := h2 _ hv' _ hX matrix_linear_mem_lem_1776
  rw [← hact, inv_mul_cancel, (core_arithmetic_eq_lem_9840 g).2.2.1 v core_arithmetic_eq_lem_15176] at matrix_linear_ne_zero_lem_38
  have matrix_linear_mem_lem_616 := h3 v core_arithmetic_eq_lem_15176 ((|ArtinGaloisNs674| + 1) * ((|C1| + 1) * (1 + t)) ^ 6)
    (one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ hX))
    (matrix_linear_ne_zero_lem_38.mono core_arithmetic_eq_lem_15176 (mul_le_mul_of_nonneg_right (by linarith [le_abs_self ArtinGaloisNs674]) (by positivity)))
  have hN : 8 * M ^ 2 ≠ 0 := by positivity
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i => by
    have := congrArg norm (hζ i)
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 this
  have h_le_hyp_13608 : ‖s‖ ^ 2 = ‖(den γ.1 (sym v)).det‖ := by
    have := congrArg norm hs1
    rw [norm_pow, norm_pow, show 16 * M ^ 2 = 2 * (8 * M ^ 2) by ring, pow_mul] at this
    exact (pow_left_inj₀ (by positivity) (norm_nonneg _) hN).1 this
  have polynomialRingsDef_754 : ‖s‖ ^ k * ‖F v‖ ≤ MatrixLinearNs1582 * ((|ArtinGaloisNs674| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n) := by
    refine le_trans ?_ (matrix_linear_mem_lem_616.trans_eq (by
      rw [pow_mul, mul_pow (|C1| + 1), ← mul_assoc (|ArtinGaloisNs674| + 1), mul_pow _ ((1 + t) ^ 6), ← mul_assoc]))
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.one_apply, norm_mul, norm_pow]
    gcongr
    rw [← h_le_hyp_13608, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [norm_nonneg s]
  obtain ⟨⟨i, hi⟩, -, hχ⟩ := h4 _ hr
  have h_step_hyp_15942 : δ ≤ ‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖ := by
    obtain ⟨j, rfl⟩ := π.surjective i
    rw [det_eq_lem_132, norm_mul, norm_mul, hζ1, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ j) (norm_nonneg _))
  have h_norm_hyp_106 : ‖s‖ ^ 4 ^ g * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)‖ ≤ |PolynomialRingsNs1868| * Real.exp (-(δ * t)) := by
    have := hχ _ (hπ T hT)
    rw [Finset.prod_map] at this
    simp only [Equiv.coe_toEmbedding, det_eq_lem_132, norm_prod, norm_mul, hζ1, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, hB.card T hT, norm_pow, one_pow] at this
    rw [polynomial_rings_prop_of_mvpoly_poly_lem_412, norm_prod]
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), norm_mul]
  calc ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)‖ * ‖F v‖ * δ ^ (k + 4 ^ g)
      ≤ ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)‖ * ‖F v‖ * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖) ^ (k + 4 ^ g) := by gcongr
    _ = (‖s‖ ^ 4 ^ g * ‖polynomial_rings_prop_of_mvpoly_poly_lem_412 M T (sym v)‖) * (‖s‖ ^ k * ‖F v‖) * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖ ^ (k + 4 ^ g) := by
        rw [mul_pow, pow_add ‖s‖]; ring
    _ ≤ (|PolynomialRingsNs1868| * Real.exp (-(δ * t))) * (MatrixLinearNs1582 * ((|ArtinGaloisNs674| + 1) * (|C1| + 1) ^ 6) ^ n * (1 + t) ^ (6 * n)) *
          ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖ ^ (k + 4 ^ g) := by gcongr
    _ = |PolynomialRingsNs1868| * (MatrixLinearNs1582 * ((|ArtinGaloisNs674| + 1) * (|C1| + 1) ^ 6) ^ n) * ((1 + t) ^ (6 * n) * Real.exp (-(δ * t))) *
          ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (sym v)‖ ^ (k + 4 ^ g) := by ring
    _ ≤ _ := by
        gcongr
        exact (h5 t matrix_linear_exists_lem_1318).trans (le_abs_self _)

theorem core_arithmetic_eq_lem_20016 : IsComplexAnalyticEqPred266 := by
  intro a2 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 val_fld_878 g M 𝒯 hL T hT k F hF h_step_hyp_28838
  obtain ⟨hstab, -, hfin, coeff_ne_zero_of_val_lem, -⟩ := a2 g M 𝒯 hL
  obtain ⟨hM, -, c, c', η, hc', hcc, -, h_step_hyp_26672, -, hB⟩ := hL
  have h_mem_hyp_3800 : ∀ τ ∈ absDef_314 g, mvpolyPolySuppDef_10 τ ∈ ArtinGaloisNs2080 g := fun τ h => by
    show sym _ ∈ absDef_314 g
    rwa [(core_arithmetic_eq_lem_9840 g).1 τ h]
  have hinv : ∀ τ ∈ absDef_314 g, ∀ τ' ∈ absDef_314 g, ∀ s : ℂ, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' = s • matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ →
      polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ' * F (mvpolyPolySuppDef_10 τ') = s ^ (k + 4 ^ g) * (polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ * F (mvpolyPolySuppDef_10 τ)) := fun τ hτ τ' hτ' s hs => by
    have h1 : polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ' = s ^ 4 ^ g * polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ := by
      simp only [polynomial_rings_prop_of_mvpoly_poly_lem_412, hs, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hB.card T hT]
    by_cases h0 : polynomial_rings_prop_of_mvpoly_poly_lem_412 M T τ = 0
    · simp [h1, h0]
    obtain ⟨γ, hγ, rfl⟩ := hB.sep τ hτ τ' hτ' ⟨s, fun h => coeff_ne_zero_of_val_lem τ' hτ' (by rw [hs, h, zero_smul]), hs⟩
    have h2 : complexAnalyticDef_36 γ (mvpolyPolySuppDef_10 τ) = mvpolyPolySuppDef_10 (arithmeticAction γ.1 τ) := by rw [complexAnalyticDef_36, (core_arithmetic_eq_lem_9840 g).1 τ hτ]
    have h3 := h_step_hyp_28838 γ hγ _ (h_mem_hyp_3800 τ hτ) s (by rwa [h2, (core_arithmetic_eq_lem_9840 g).1 _ hτ', (core_arithmetic_eq_lem_9840 g).1 τ hτ]) (by rwa [(core_arithmetic_eq_lem_9840 g).1 τ hτ])
    rw [h1, ← h2, h3]
    ring
  have h_norm_hyp_100 : ∀ T' : Finset (MatrixLinearNs1568 g M), DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => polynomial_rings_prop_of_mvpoly_poly_lem_412 M T' (of τ))
      {τ | of τ ∈ absDef_314 g} := fun T' => by
    classical
    unfold polynomial_rings_prop_of_mvpoly_poly_lem_412
    induction T' using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hB.artin_galois_prop_lem_1672 a).fun_mul ih
  refine ⟨DifferentiableOn.fun_mul (h_norm_hyp_100 T) fun τ hτ => ?_, hinv, ?_⟩
  · exact (DifferentiableAt.comp (f := fun τ : Fin g → Fin g → ℂ => mvpolyPolySuppDef_10 (of τ)) τ
      (hF.1 _ (h_mem_hyp_3800 _ hτ)).differentiableAt (differentiableAt_pi.2 fun p => by
        show DifferentiableAt ℂ (fun τ : Fin g → Fin g → ℂ => τ p.1.1 p.1.2) τ
        fun_prop)).differentiableWithinAt
  choose C val_fld_5594 hC using norm_le_lem_392 core_arithmetic_eq_lem_9840 complex_analytic_mem_lem_50 val_fld_878 hM hc' hB hT k hF
  have : Fintype (IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) := Fintype.ofFinite _
  refine ⟨∑ q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M, C q.out, fun τ hτ => ?_⟩
  obtain ⟨γ, hγ⟩ := h_step_hyp_26672 τ hτ
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (artin_galois_exists_of_submodule_lem g M) γ
  have core_arithmetic_eq_lem_15176 := h_mem_hyp_3800 τ hτ
  obtain ⟨hd, hv', -, hact⟩ := (core_arithmetic_eq_lem_9840 g).2.2.2 h.1⁻¹ _ core_arithmetic_eq_lem_15176
  have h1 := hC (γ * h.1) _ hv' (by
    rw [← hact, mul_inv_cancel_right, ((complex_analytic_mem_lem_50 g _).2 γ ((core_arithmetic_eq_lem_9840 g).2.2.2 γ _ core_arithmetic_eq_lem_15176).1).2.1, (core_arithmetic_eq_lem_9840 g).1 τ hτ]
    exact core_arithmetic_eq_lem_6108 hc' hcc hγ)
  obtain ⟨s, hs0, hs⟩ := (hstab _).1 ((artin_galois_exists_of_submodule_lem g M).inv_mem h.2) τ hτ
  have h2 : sym (complexAnalyticDef_36 h.1⁻¹ (mvpolyPolySuppDef_10 τ)) = arithmeticAction (h.1⁻¹).1 τ := by rw [((complex_analytic_mem_lem_50 g _).2 _ hd).2.1, (core_arithmetic_eq_lem_9840 g).1 τ hτ]
  have h3 := hinv τ hτ _ hv' s (h2 ▸ hs)
  rw [core_arithmetic_eq_lem_766] at h3
  rw [h3, h2, hs, norm_mul, norm_pow, norm_smul, mul_pow, mul_left_comm,
    mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.2 hs0) _), ← hh] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun q : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M => C q.out) (fun q _ => val_fld_5594 _) (Finset.mem_univ _))
    (by positivity))

end MatrixLinearNs2372.MatrixLinearNs1428
