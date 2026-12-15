import Proofs.MatrixLinear.MatrixLinearNs1854MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs790MatrixEq1104
import Proofs.MatrixLinear.MatrixLinearNs790LinearRecurrenceEq

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem matrix_linear_eq_zero_lem_812 (core_arithmetic_le_lem_6338 : MatrixLinearNs992) {𝔩 : Lie g} {τ : ArtinGaloisNs1088 g} (h : ArtinGaloisNs1668 𝔩 τ) : MatrixLinearNs790.IsMatrixMatrixEqZeroPred (matrix_linear_le_lem_32 𝔩) := fun x hx H =>
  MatrixLinearNs790.matrix_eq_lem_520 (((core_arithmetic_le_lem_6338 g 𝔩 τ h).2.1 _ (Submodule.subset_span ⟨x, hx, rfl⟩) fun Z IsConvexMeasureExistsPred82 =>
    (MatrixLinearNs790.submodule_matrix_mem_lem_46 𝔩.toSubmodule Z).1 IsConvexMeasureExistsPred82 x H).trans MatrixLinearNs790.matrixDef_730.map_zero.symm)

theorem artin_galois_eq_lem_4184 (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (inj_eq_lem_382 : IsAbsExistsPred70) (matrix_linear_mem_lem_1776 : MatrixLinearNs790.MatrixLinearSysNs) : MatrixLinearNs628 := by
  intro g c c0
  obtain ⟨C, inj_eq_lem_382⟩ := inj_eq_lem_382 g c c0
  obtain ⟨a, matrix_linear_mem_lem_1776⟩ := matrix_linear_mem_lem_1776 (artinGaloisDef_1040 g)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  refine ⟨A + 2 + a, fun 𝔩 τ h => ⟨fun N hr hd => ?_, fun X MatrixLinearNs766 hs => ?_⟩⟩
  · obtain ⟨v, core_arithmetic_eq_lem_15176, coreArithmeticDef_584⟩ := inj_eq_lem_382 𝔩 τ N hr h hd
    have MatrixLinearNs996 : (N : ℚ) ≠ 0 := by exact_mod_cast hd.1.ne'
    have e : ∀ i j a b, (N : ℚ) * ((N : ℚ)⁻¹ • MatrixLinearNs790.MatrixLinearNs98 (MatrixLinearNs790.matrixMatrixDef_106 v)) (single i j 1) a b = v (a, b) (i, j) := by
      intro i j a b
      simp [MatrixLinearNs790.MatrixLinearNs98, MatrixLinearNs790.polynomialRingsDef_562, MatrixLinearNs790.matrixMatrixDef_106, mulVec, dotProduct, Fintype.sum_prod_type, single, ite_and, MatrixLinearNs996,
        -Fintype.sum_sum_type]
    refine MatrixLinearNs790.artin_galois_prop_of_matrix_det_lem_2 (C := 𝔩.toSubmodule) hd.1 (fun x => Submodule.smul_mem _ _ ?_) (fun x hx => ?_)
      (fun i j a b => ?_) fun i j a b => ⟨_, e i j a b⟩
    · rw [MatrixLinearNs790.card_norm_abs_eq_zero_lem]
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      rw [← MatrixLinearNs790.submodule_matrix_lt_lem_2, ← MatrixLinearNs790.matrix_eq_lem_1994]
      exact (coreArithmeticDef_584 _).1
    · obtain ⟨e, z, e0, hz⟩ := MatrixLinearNs790.core_arithmetic_exists_lem_770 x
      have : (N : ℚ) • MatrixLinearNs790.matrixMatrixDef_106 z = MatrixLinearNs790.matrixMatrixDef_106 (MatrixLinearNs790.MatrixLinearNs98 v z) := sub_eq_zero.1 (matrix_linear_eq_zero_lem_812 core_arithmetic_le_lem_6338 h _
        (sub_mem (𝔩.smul_mem _ (hz ▸ 𝔩.smul_mem _ hx)) (coreArithmeticDef_584 z).1) (coreArithmeticDef_584 z).2)
      rw [MatrixLinearNs790.matrix_eq_lem_1994, ← hz, map_smul, smul_comm] at this
      rw [LinearMap.smul_apply, ← smul_right_injective _ (show (e : ℚ) ≠ 0 by positivity) this, inv_smul_smul₀ MatrixLinearNs996]
    · have p2 : (2 : ℝ) ≤ N + 2 := by simp
      rw [← Nat.abs_cast N, ← abs_mul, Nat.abs_cast, ← Rat.cast_natCast N, ← Rat.cast_mul, e, Rat.cast_intCast,
        Rat.cast_natCast]
      refine (core_arithmetic_eq_lem_15176 _ _).trans (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _)))
      rw [pow_add]
      exact mul_le_mul (hA.trans (MatrixLinearNs790.matrix_card_abs_le_lem_4 p2 A)) (by gcongr; linarith) (by positivity) (by positivity)
  · obtain ⟨N, h1, h2⟩ := (matrix_linear_mem_lem_1776 𝔩.toSubmodule X MatrixLinearNs766 hs).2 (matrix_linear_eq_zero_lem_812 core_arithmetic_le_lem_6338 h)
    exact ⟨N, h1, h2.trans (pow_le_pow_right₀ (by linarith) (by omega))⟩

theorem artin_galois_eq_lem_9808 {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  convert isPrimitiveRoot_exp n h.ne' using 1
  rw [ex, mul_one_div]

theorem artin_galois_eq_lem_1596 {M : ℕ} (h : 0 < M) : IsPrimitiveRoot (ex (1 / (8 * M ^ 2))) (8 * M ^ 2) := by
  exact_mod_cast artin_galois_eq_lem_9808 (n := 8 * M ^ 2) (by positivity)

theorem linear_recurrence_mem_of_coeff_val_lem {M : ℕ} (h : 0 < M) {k : AlgClosureLoc10} (hk : ex (1 / (8 * M ^ 2)) ∈ k) {z : ℂ} (hz : z ^ (8 * M ^ 2) = 1) :
    z ∈ k := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨i, -, rfl⟩ := (artin_galois_eq_lem_1596 h).eq_pow_of_pow_eq_one hz
  exact pow_mem hk i

theorem artin_galois_exists_lem_84 (γ : IsMultiplicativeSpectrumPoint g) (Y : AbelianHeightsNs14 g ℚ) : ∃ A, combinatoricsGraphDef_32 γ.1 * A * (combinatoricsGraphDef_32 γ.1)⁻¹ = Y := by
  have core_arithmetic_iff_lem_206 : combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = 1 := mul_eq_one_comm.1 (matrix_mem_lem_264 γ)
  exact ⟨combinatoricsGraphDef_32 γ⁻¹.1 * Y * combinatoricsGraphDef_32 γ.1, by
    rw [inv_eq_right_inv core_arithmetic_iff_lem_206, ← mul_assoc, ← mul_assoc, core_arithmetic_iff_lem_206, one_mul, mul_assoc, core_arithmetic_iff_lem_206, mul_one]⟩

theorem matrix_eq_lem_942 (γ : IsMultiplicativeSpectrumPoint g) (A B : AbelianHeightsNs14 g ℚ) : combinatoricsGraphDef_32 γ.1 * A * (combinatoricsGraphDef_32 γ.1)⁻¹ * (combinatoricsGraphDef_32 γ.1 * B * (combinatoricsGraphDef_32 γ.1)⁻¹) =
    combinatoricsGraphDef_32 γ.1 * (A * B) * (combinatoricsGraphDef_32 γ.1)⁻¹ := by
  rw [inv_eq_left_inv (matrix_mem_lem_264 γ)]
  simp only [mul_assoc]
  rw [← mul_assoc (combinatoricsGraphDef_32 γ⁻¹.1), matrix_mem_lem_264, one_mul]

theorem artin_galois_eq_lem_10278 (sqrtNormIntegralDef : ArtinGaloisNs94) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) : ArtinGaloisNs678 := by
  intro g γ τ
  have sp := ((sqrtNormIntegralDef g).2.1 γ).1
  refine ⟨fun N ⟨𝔥, ⟨a, matrix_linear_le_of_matrix_lem_2⟩, D⟩ => ?_, fun M c 𝒯 k B hM hk => ?_⟩
  · obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := complex_analytic_eq_lem_634 g _ sp
    obtain ⟨h_step_hyp_41076, val_lt_lem_128⟩ := e1 𝔥
    rw [(sqrtNormIntegralDef g).1]
    refine ⟨h_step_hyp_41076, ⟨((matrix_linear_eq_lem_9940 _ _ val_lt_lem_128).2.2 τ a.1).2.2.1 a, fun A hA B hB => ?_⟩, (matrix_linear_eq_lem_9940 _ _ val_lt_lem_128).2.1 γ rfl N D⟩
    obtain ⟨A, rfl⟩ := artin_galois_exists_lem_84 γ A
    obtain ⟨B, rfl⟩ := artin_galois_exists_lem_84 γ B
    rw [matrix_eq_lem_942, matrix_eq_lem_942, ← sub_mul, ← mul_sub]
    exact ((e2 τ a.1).1 _).1 (matrix_linear_le_of_matrix_lem_2 A ((val_lt_lem_128 A).2 hA) B ((val_lt_lem_128 B).2 hB))
  obtain ⟨π, ζ, matrix_linear_mem_lem_1776, -, h⟩ := B.mono γ
  obtain ⟨s, s1, h⟩ := h τ hk.1
  have s0 : s ≠ 0 := by
    rintro rfl
    exact pow_ne_zero _ (((sqrtNormIntegralDef g).2.1 γ).2 τ hk.1).1 (s1.symm.trans (zero_pow (by positivity)))
  have abs_mem_lem_412 := fun i => linear_recurrence_mem_of_coeff_val_lem hM hk.2.2.1 (matrix_linear_mem_lem_1776 i)
  refine ⟨⟨(sqrtNormIntegralDef g).1 _ _ ▸ (((sqrtNormIntegralDef g).2.2.2 _ sp).2 τ hk.1).1, hk.2.1, hk.2.2.1, π.surjective.forall₂.2 fun i j => ?_⟩,
    fun η ⟨val_fld_3528, t, t0, ht⟩ => ⟨val_fld_3528, t / s, div_ne_zero t0 s0, π.surjective.forall.2 fun i => ?_⟩⟩
  · rw [artin_galois_eq_lem_56, h, h, mul_div_mul_comm, mul_div_mul_left _ _ s0]
    exact mul_mem (div_mem (abs_mem_lem_412 j) (abs_mem_lem_412 i)) (hk.2.2.2 i j)
  · rw [h, show t / s * (s * ζ i * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) = ζ i * (t * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) by field_simp]
    refine ⟨mul_mem (abs_mem_lem_412 i) (ht i).1, (IsIntegral.of_pow (by positivity) (matrix_linear_mem_lem_1776 i ▸ isIntegral_one)).mul (ht i).2.1,
      fun σ => ?_⟩
    rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (n := 8 * M ^ 2) (by rw [← map_pow, matrix_linear_mem_lem_1776, map_one])
      (by positivity), one_mul]
    exact (ht i).2.2 σ

theorem artin_galois_eq_lem_1364 (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) (f2 : MatrixLinearNs790.MatrixLinearNs1124) : CoreArithmeticNs2394 := by
  intro g M c 𝒯 B c0
  obtain ⟨c', c1, witt_subspace_eq_lem_3180⟩ := witt_subspace_eq_lem_3180 g c c0
  obtain ⟨C, δ, δ0, de⟩ := B.decay
  refine ⟨1 / c' + (|Real.log C - (4 ^ g : ℕ) * Real.log δ| + (4 ^ g : ℕ)) / δ / c,
    fun τ k η hr hk ⟨val_fld_3528, s, s0, hs⟩ i j => ?_⟩
  obtain ⟨⟨l, hl⟩, -, de⟩ := de τ hr
  obtain ⟨T, hT, MatrixLinearNs2180⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hk.1
  have := hk.2.1
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  have h1 : ∀ i ∈ T, δ * Real.exp (-((Module.finrank ℚ k + 1) * η)) ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ := fun i hi => by
    have a := f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 MatrixLinearNs2180 i hi)) val_fld_3528 (hs i).2.1 (hs i).2.2
    have b : ‖s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ l‖ ≤ _ := (hs l).2.2 (RingEquiv.refl ℂ)
    rw [norm_mul] at a b
    rw [add_one_mul, neg_add', Real.exp_sub, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos η)]
    calc _ ≤ ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ l‖ * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖) := mul_le_mul hl a (Real.exp_pos _).le (norm_nonneg _)
      _ = ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i‖ * (‖s‖ * ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ l‖) := by ring
      _ ≤ _ := by gcongr
  generalize (Module.finrank ℚ k + 1) * η = x at x0 h1 ⊢
  have h2 := (Finset.prod_le_prod₀ (fun _ _ => by positivity) h1).trans ((norm_prod _ _).symm.trans_le (de T hT))
  rw [Finset.prod_const, B.card T hT] at h2
  have C0 : 0 < C := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 (lt_of_lt_of_le (by positivity) h2)
  replace h2 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul δ0.ne' (Real.exp_ne_zero _), Real.log_mul C0.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_exp] at h2
  have sumDef_200 := fun i (_ : i ∈ Finset.univ) => c0.le.trans (hr.2.1 i)
  have h3 : |witt_subspace_exists_lem_2 (τ.map im) i j| ≤ (∑ i, (τ i i).im) / c := by
    have := div_nonneg (Finset.sum_nonneg sumDef_200) c0.le
    obtain i | i := i <;> obtain j | j := j
    exacts [abs_zero.trans_le this, (le_div_iff₀' c0).2 ((hr.2.2.1 i j).trans
      (Finset.single_le_sum sumDef_200 (Finset.mem_univ i))), abs_zero.trans_le this, abs_zero.trans_le this]
  have h4 := (le_div_iff₀' c1).2 ((witt_subspace_eq_lem_3180 τ hr).2 i j)
  have h5 := abs_sub (artinGaloisDef_132 τ i j + witt_subspace_exists_lem_2 (τ.map im) i j) (witt_subspace_exists_lem_2 (τ.map im) i j)
  rw [add_sub_cancel_right] at h5
  rw [add_mul]
  refine h5.trans (add_le_add (h4.trans (le_mul_of_one_le_right (by positivity) (by linarith))) (h3.trans ?_))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  gcongr
  rw [le_div_iff₀' δ0]
  nlinarith [le_abs_self (Real.log C - (4 ^ g : ℕ) * Real.log δ), Nat.cast_nonneg (α := ℝ) (4 ^ g),
    mul_nonneg (abs_nonneg (Real.log C - (4 ^ g : ℕ) * Real.log δ)) x0]

open IntermediateField in
theorem finrank_eq_lem_10 : MatrixLinearNs756 := by
  refine ⟨fun g M d τ hM hτ ⟨L, fL, matrixLinearDef_724, hL⟩ => ⟨Module.finrank_pos.trans_le matrixLinearDef_724, ?_⟩, fun a =>
    ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, fun d N h => ?_⟩⟩
  · let k : AlgClosureLoc10 := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
    have e : Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
      (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
        obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
        exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
    have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
    have z := artin_galois_eq_lem_1596 hM
    have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
    have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
    refine ⟨ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k, ⟨hτ, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
      fun i j => le_sup_right (b := k) (hL i j)⟩, (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ (e ▸ matrixLinearDef_724))⟩
    rw [adjoin.finrank core_arithmetic_eq_of_matrix_lem_184, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain rfl | MatrixLinearNs996 := N.eq_zero_or_pos
  · exact Nat.zero_le _
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast MatrixLinearNs996
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨y, core_arithmetic_le_lem_1694, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ (2 * (a + 1)) = 3 * N :=
    ⟨_, Real.one_le_rpow (by linarith) (by positivity), Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
  have convexMeasureDef_642 := Real.log_nonneg core_arithmetic_le_lem_1694
  have l1 := Real.log_le_self (zero_le_one.trans core_arithmetic_le_lem_1694)
  have p2 : (2 : ℝ) ≤ d + 2 := by linarith
  have m1 := MatrixLinearNs790.matrix_card_abs_le_lem_4 p2 (2 * (a + 1))
  have log_sum_prod_exists_lem : (1 : ℝ) ≤ (2 * (a + 1) : ℕ) := by exact_mod_cast (by omega)
  rw [← hy, Real.log_pow] at h
  have h1 : d * ((2 * (a + 1) : ℕ) * Real.log y) + 2 ≤ (d + 2) ^ (2 * (a + 1) + 1) * y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 (by linarith)) (by linarith))
    generalize ((2 * (a + 1) : ℕ) : ℝ) = m at log_sum_prod_exists_lem
    nlinarith [mul_le_mul_of_nonneg_left l1 (mul_nonneg d0 (zero_le_one.trans log_sum_prod_exists_lem)), one_le_mul_of_one_le_of_one_le log_sum_prod_exists_lem core_arithmetic_le_lem_1694]
  replace h := h.trans ((pow_le_pow_right₀ (by nlinarith [mul_nonneg d0 (mul_nonneg (zero_le_one.trans log_sum_prod_exists_lem) convexMeasureDef_642)])
    a.le_succ).trans (pow_le_pow_left₀ (by positivity) h1 _))
  rw [mul_pow, ← pow_mul] at h
  rw [pow_mul'] at hy
  have h2 : y ^ (a + 1) ≤ (d + 2) ^ (2 + (2 * (a + 1) + 1) * (a + 1)) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < y ^ (a + 1) by positivity)
    rw [← sq, hy, pow_add, mul_assoc]
    exact mul_le_mul (by nlinarith) h (by linarith) (by positivity)
  exact_mod_cast (show (N : ℝ) ≤ _ by linarith).trans (hy.symm.trans_le (matrix_linear_le_lem_414 (by positivity) h2 2))

end MatrixLinearNs2372.MatrixLinearNs1854
