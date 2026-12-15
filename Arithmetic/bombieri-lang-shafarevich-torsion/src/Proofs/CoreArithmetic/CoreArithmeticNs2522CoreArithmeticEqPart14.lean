import Proofs.CoreArithmetic.CoreArithmeticNs2522MonoPart3

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 PolynomialRingsNs410 Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem core_arithmetic_eq_lem_18152 (n : ℕ) (s : ℂ) : ex (n * s) = ex s ^ n := by
  rw [ex, mul_left_comm, Complex.exp_nat_mul, ex]

private theorem core_arithmetic_lt_lem_866 (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) : polynomial_rings_ne_zero_of_matrix_abs_lem (k • m) = k • polynomial_rings_ne_zero_of_matrix_abs_lem m := by
  ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]

private theorem core_arithmetic_lt_lem_684 (c : ℚ) (a : PolynomialRingsStruct384 (Fin g)) : linear_recurrence_eq_of_computable_lem (c • a) = (c : ℝ) • linear_recurrence_eq_of_computable_lem a := by
  ext <;> simp [linear_recurrence_eq_of_computable_lem]

private theorem schemes_curves_prop_of_matrix_lem_10 {d d' : ℝ} (hF : ComplexAnalyticNs154 W d F) (hG : ComplexAnalyticNs154 W d' G) : ComplexAnalyticNs154 W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, artin_galois_eq_lem_10166]
  ring

private theorem core_arithmetic_eq_lem_24576 (hF : ComplexAnalyticNs154 W 1 F) (n : ℕ) : ComplexAnalyticNs154 W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, core_arithmetic_eq_lem_18152, Complex.ofReal_one, one_mul]

private theorem diff_matrix_exists_lem (hW : MatrixLinearNs1282 W) (κ : ℂ) (k : ℕ) (l) : ComplexAnalyticNs154 W 1 (coreArithmeticDef_1590 W κ k · l) :=
  (hW.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 hW _).smul κ

private theorem diff_exists_of_matrix_lem {Ω : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_61992 : MatrixLinearNs1282 Ω) {d : ℝ} {H : V (Fin g) → ℂ} (hH : ComplexAnalyticNs154 Ω d H)
    {T : V (Fin h) → V (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a, convex_measure_exists_lem_240 Ω (T a) = M *ᵥ convex_measure_exists_lem_240 W a)
    (hB : ∀ a b, B a b = d * sym (T a) (T b)) : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = ex (v a ⬝ᵥ convex_measure_exists_lem_240 W a) * f (convex_measure_exists_lem_240 W a)) ∧
        ∀ a b, v a ⬝ᵥ convex_measure_exists_lem_240 W b = v b ⬝ᵥ convex_measure_exists_lem_240 W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (artinGaloisDef_132 (T a).1 ᵥ* M), fun z => f (M *ᵥ z), hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [matrix_linear_eq_lem_1368 h_step_hyp_61992.1 (T a), Complex.ofReal_mul, mul_add]

private theorem core_arithmetic_eq_lem_3454 (hW : MatrixLinearNs1282 W) (k₀ : k ≠ 0) (z : V (Fin h)) (l m) :
    ex (sym (k • polynomial_rings_ne_zero_of_matrix_abs_lem m) z) * coreArithmeticDef_1590 W κ k (z + k • polynomial_rings_ne_zero_of_matrix_abs_lem m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * coreArithmeticDef_1590 W κ k z l := by
  have e₁ : ex ((2 * sym (core_arithmetic_eq_lem_118 k l) (polynomial_rings_ne_zero_of_matrix_abs_lem (k • m)) : ℝ) : ℂ) = 1 := by
    rw [core_arithmetic_eq_lem_118, core_arithmetic_lt_lem_866, ← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), matrix_linear_eq_lem_4696, ← sum_prod_mem_lem_78 (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, sq, mul_assoc]
  have e₃ : ex (sym (polynomial_rings_ne_zero_of_matrix_abs_lem (k • m)) z) * ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem (k • m)) z : ℝ)) = 1 := by rw [← artin_galois_eq_lem_10166, add_neg_cancel, torus_fourier_ne_zero_lem]
  rw [← core_arithmetic_lt_lem_866, coreArithmeticDef_1590, coreArithmeticDef_1590, complex_analytic_eq_lem_326 hW, e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * mvpoly_poly_eq_lem_4 1 (core_arithmetic_eq_lem_118 k l) (CoreArithmeticNs1748 W) z) * e₃

private theorem CoreArithmeticNs1914.core_arithmetic_eq_lem_80 (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (k₀ : k ≠ 0) (l) : IsRat (v (core_arithmetic_eq_lem_118 k l)) := by
  obtain ⟨m, hm⟩ := core_arithmetic_eq_lem_15176.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, core_arithmetic_eq_lem_118, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem CoreArithmeticNs596.mul (hF : CoreArithmeticNs596 W R r t B F) (hG : CoreArithmeticNs596 W R r t' B' G) :
    CoreArithmeticNs596 W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.artin_galois_prop_lem_1672
  obtain ⟨v', f', hf', e', s'⟩ := hG.artin_galois_prop_lem_1672
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, artin_galois_eq_lem_10166, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, artin_galois_eq_lem_10166, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem CoreArithmeticNs596.pow (hF : CoreArithmeticNs596 W R r t B F) (n : ℕ) : CoreArithmeticNs596 W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero => exact ⟨⟨0, 1, differentiable_const _, by simp [torus_fourier_ne_zero_lem], by simp⟩, by simp [torus_fourier_ne_zero_lem], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem CoreArithmeticNs596.core_arithmetic_eq_lem_12678 (hF : CoreArithmeticNs596 W R r t B F) (hW : MatrixLinearNs1282 W) (hB : ∀ a b, B a b = n * sym a b) : ComplexAnalyticNs154 W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.artin_galois_prop_lem_1672
  obtain ⟨P, hP⟩ := hW.polynomial_rings_prop_lem_1754
  let u : V (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • artinGaloisDef_132 a.1
  have symm (a b) : u a ⬝ᵥ convex_measure_exists_lem_240 W b = u b ⬝ᵥ convex_measure_exists_lem_240 W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, matrix_linear_eq_lem_1368 hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (convex_measure_exists_lem_240 W a) = u a ⬝ᵥ convex_measure_exists_lem_240 W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (c z) * f z, (diff_eq_lem_84.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← artin_galois_eq_lem_10166, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul, Complex.ofReal_natCast,
      add_sub_cancel]

theorem CoreArithmeticNs1914.core_arithmetic_eq_lem_19454 (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (hW : MatrixLinearNs1282 W) (b : CoreArithmeticNs76 r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : CoreArithmeticNs596 W R r (r * n) (fun a c => sym (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => coreArithmeticDef_1590 W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := core_arithmetic_eq_lem_15176.complex
  let u : V (Fin h) →ₗ[ℝ] V (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (polynomial_rings_ne_zero_of_matrix_abs_lem m) = polynomial_rings_ne_zero_of_matrix_abs_lem m') : u (polynomial_rings_ne_zero_of_matrix_abs_lem m) = polynomial_rings_ne_zero_of_matrix_abs_lem (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
  have hu : CoreArithmeticNs1914 W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (core_arithmetic_eq_lem_15176.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec, smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, matrix_linear_eq_lem_7036, matrix_linear_eq_lem_3146, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_5394, matrix_linear_eq_lem_5394, Complex.ofReal_natCast, Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change CoreArithmeticNs596 W R r (r * n) (fun a c => sym (u a) (u c)) fun a => coreArithmeticDef_1590 W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨diff_exists_of_matrix_lem hW (diff_matrix_exists_lem hW κ _ l) hM' fun a c => (one_mul _).symm, fun m x => ?_,
    fun i m => b.core_arithmetic_mem_lem_1186 (pow_ne_zero 2 r₀) (hu.core_arithmetic_eq_lem_80 (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := core_arithmetic_eq_lem_15176.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, core_arithmetic_eq_lem_3454 hW (pow_ne_zero 2 r₀), ← zpow_natCast, ← _root_.zpow_mul,
    ← artin_galois_ne_zero_lem_124, ← artin_galois_ne_zero_lem_124]
  congr 1
  refine complex_analytic_exists_lem_2 (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n * (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem CoreArithmeticNs1914.core_arithmetic_eq_lem_19130 (core_arithmetic_eq_lem_15176 : CoreArithmeticNs1914 W v) (hW : MatrixLinearNs1282 W) (b : CoreArithmeticNs76 r W κ R) (r₀ : r ≠ 0) (l) :
    CoreArithmeticNs596 W R r 0 (fun a c => 2 * sym (v a) (v c)) fun a => coreArithmeticDef_1590 W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := core_arithmetic_eq_lem_15176.complex
  refine ⟨diff_exists_of_matrix_lem hW (core_arithmetic_eq_lem_24576 (diff_matrix_exists_lem hW κ _ l) 2) hM fun a c => by norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.core_arithmetic_mem_lem_1186 (pow_ne_zero 2 r₀) (core_arithmetic_eq_lem_15176.core_arithmetic_eq_lem_80 (pow_ne_zero i r₀) m) l) 2⟩
  obtain ⟨m', e⟩ := core_arithmetic_eq_lem_15176.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ), core_arithmetic_eq_lem_18152, ← mul_pow,
    core_arithmetic_eq_lem_3454 hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem PolynomialRingsNs1366.CoreArithmeticNs1690.core_arithmetic_eq_lem_8854 (e : X.CoreArithmeticNs1690 W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ} {F : V (Fin g) → ℂ}
    (hF : MatrixLinearNs1424 X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.IntegralAt r R F) :
    CoreArithmeticNs596 W R r 0 (fun a c => d * sym (N (Q a)) (N (Q c))) fun a => F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.nat_deg_ne_zero_of_coeff_lem.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨diff_exists_of_matrix_lem X.absDef_314 hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a => ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [matrix_linear_eq_lem_5394, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.combinatorics_graph_eq_lem_462 m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), mvpoly_poly_eq_lem_4, e.pullback, map_add, map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)), matrix_linear_eq_lem_5380,
      matrix_linear_eq_lem_7888]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.combinatorics_graph_eq_lem_462 m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [core_arithmetic_lt_lem_684, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv, mul_smul] at this
    rwa [core_arithmetic_eq_lem_118, map_smul]

theorem PolynomialRingsNs1366.CoreArithmeticNs1690.matrix_linear_eq_lem_3130 (e : X.CoreArithmeticNs1690 W N Q' Q q n) (b : CoreArithmeticNs76 r W κ R) (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : V (Fin g) → ℂ} (hF : F = fun a =>
      coreArithmeticDef_1590 W κ (r ^ 2) (N (r ^ 2 • a)) l * coreArithmeticDef_1590 W κ (r ^ 2) (N (r ^ 2 • a)) l' ^ d) :
    MatrixLinearNs1424 X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.IntegralAt r R F := by
  obtain ⟨M, hM⟩ := e.nat_deg_ne_zero_of_coeff_lem.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) : sym (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * sym a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_7888, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem (k := (r ^ 4 * q * (d + 1) : ℕ)) X.absDef_314 (α := Unit) (fun _ => e.absDef_314)
      (fun _ => schemes_curves_prop_of_matrix_lem_10 (diff_matrix_exists_lem e.absDef_314 κ (r ^ 2) l) (core_arithmetic_eq_lem_24576 (diff_matrix_exists_lem e.absDef_314 κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, matrix_linear_eq_lem_5394, hM, Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply, map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.matrix_linear_mem_lem_2820 m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (sym (linear_recurrence_eq_of_computable_lem m) a : ℂ) =
        sym (r ^ 2 • polynomial_rings_ne_zero_of_matrix_abs_lem u) (N (r ^ 2 • a)) + d * sym (r ^ 2 • polynomial_rings_ne_zero_of_matrix_abs_lem u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [mvpoly_poly_eq_lem_4, s, artin_galois_eq_lem_10166, core_arithmetic_eq_lem_18152, smul_add, map_add, map_nsmul N _ (linear_recurrence_eq_of_computable_lem m), hu, mul_mul_mul_comm, ← mul_pow,
      core_arithmetic_eq_lem_3454 e.absDef_314 k₀, core_arithmetic_eq_lem_3454 e.absDef_314 k₀, mul_pow, mul_mul_mul_comm, ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.matrix_linear_mem_lem_2820 _ ha
    have rat : IsRat (N (r ^ 2 • linear_recurrence_eq_of_computable_lem a)) := ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [core_arithmetic_lt_lem_866, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, core_arithmetic_lt_lem_684, Rat.cast_natCast, map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.core_arithmetic_mem_lem_1186 k₀ rat l) (R.pow_mem (b.core_arithmetic_mem_lem_1186 k₀ rat l') d)

end CoreArithmeticNs2522
