import Proofs.CoreArithmetic.CoreArithmeticNs1376CoreArithmetic422

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs1376
open Matrix Complex MatrixLinearNs2372.PolynomialRingsNs244
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)

theorem artin_galois_eq_lem_10166 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, exp_add]
theorem core_arithmetic_eq_lem_23546 {x : ℚ} (h : ex x = 1) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  rw [mul_comm] at hn
  exact ⟨n, by exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hn⟩
theorem core_arithmetic_eq_lem_25028 {f : ℂ → ℂ} {ρ w : ℚ} {T : ℕ} (h : IsTendstoExistsPred4 f ρ) (e : ∀ u ∈ MatrixLinearNs4, f u = ex w * f (u + T)) :
    ∃ n : ℤ, ρ * T + w = n := by
  obtain ⟨c, c0, hc⟩ := h
  have : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective
  have t : Tendsto (fun u : ℂ => u + T) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have := tendsto_nhds_unique (((hc.comp t).const_mul (ex (ρ * T + w : ℚ))).congr' (by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with u hu
    have a := torus_fourier_ne_zero_lem_4 (ρ * u)
    have b := torus_fourier_ne_zero_lem_4 (ρ * T)
    rw [e u hu, Function.comp, mul_add]
    push_cast
    rw [artin_galois_eq_lem_10166, artin_galois_eq_lem_10166]
    field_simp)) hc
  exact core_arithmetic_eq_lem_23546 ((mul_eq_right₀ c0).1 this)
theorem matrixDef_20 {l : ℕ} (lp : l.Prime) (sqrtNormIntegralDef : ¬ l ∣ 2) {X : AbelianHeightsNs14 g ℤ} (s : CoreArithmeticNs1746 l (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X))
    (h : ∀ a, (l : ℤ) ∣ coreArithmeticDef_62 (X *ᵥ a) a) : CoreArithmeticNs1746 l X := by
  have matrix_linear_eq_lem_2540 : ∀ a b, (l : ℤ) ∣ coreArithmeticDef_62 (X *ᵥ a) b - coreArithmeticDef_62 (X *ᵥ b) a := fun a b => by
    have : coreArithmeticDef_62 (X *ᵥ a) b - coreArithmeticDef_62 (X *ᵥ b) a = a ⬝ᵥ (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X) *ᵥ b := by
      rw [CoreArithmeticInjNs.matrix_linear_eq_zero_lem_1124 a, sub_neg_eq_add, coreArithmeticDef_62, coreArithmeticDef_62, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Xᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  intro i j
  have := CoreArithmeticInjNs.abs_dvd_lem_10 (l := l) (d := X *ᵥ Pi.single j 1) (fun n => by
    have k := dvd_add (dvd_sub (dvd_sub (h (Pi.single j 1 + n)) (h n)) (h (Pi.single j 1))) (matrix_linear_eq_lem_2540 (Pi.single j 1) n)
    rw [CoreArithmeticInjNs.matrix_linear_eq_zero_lem_1124, dvd_neg]
    refine ((Nat.prime_iff_prime_int.1 lp).dvd_or_dvd (a := 2) ?_).resolve_left fun e => sqrtNormIntegralDef (by exact_mod_cast e)
    convert k using 1
    simp only [mulVec_add, CoreArithmeticInjNs.matrix_linear_eq_lem_7984, CoreArithmeticInjNs.matrix_linear_eq_lem_2212]
    ring) i
  simpa using this

theorem core_arithmetic_eq_lem_24358 (ac : IsPolynomialRingsExistsPred286) (sys : IsCoreArithmeticLtPred76) : IsPrimeExistsPred188 := by
  intro g M lv c₀ τ z R e l s₀ N s lp lt e0 hR combinatoricsGraphDef_634 sq sk hu az cont_eq_lem_108 h
  obtain ⟨𝒯, ⟨M0, ⟨q, hq⟩, -⟩, -⟩ := lv.2.1
  have convexMeasureDef_642 := lp.pos
  have MvpolyPolyCardStruct14 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
  have sqrtNormIntegralDef : ¬ l ∣ 2 := fun e => MvpolyPolyCardStruct14 (e.trans ⟨2 * q, by omega⟩)
  have mvpolyPolyDef_976 := Nat.prime_iff_prime_int.1 lp
  obtain ⟨-, κ, hκ⟩ := ac g M lv c₀ R hR combinatoricsGraphDef_634
  obtain ⟨m, hm⟩ := core_arithmetic_eq_lem_25028 (w := 0) az fun u a => by rw [(hu u a).2.2.2, ← Int.cast_zero, Rat.cast_intCast, artin_galois_ne_zero_lem_124, one_mul]
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq sk ⊢
  have up : ∀ n : ℕ, ∀ u ∈ MatrixLinearNs4, u + n ∈ MatrixLinearNs4 := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ MatrixLinearNs4, subsetEqualIndicator l c₀ (τ u) x =
      (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * subsetEqualIndicator l c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := hu _ (up (n * e) u a)
      rw [ih, ((hκ _ mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).2.2 l convexMeasureDef_642).1, ← polynomial_rings_eq_lem_3516, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have matrix_linear_mem_lem_1776 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (artin_galois_eq_lem_9808 (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨-2 * m, matrixDef_20 lp sqrtNormIntegralDef (fun i j => ?_) fun a => ?_⟩
  · rw [show (s • ν - (-2 * m) • N)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (s • ν - (-2 * m) • N) =
      s • (νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν) + (2 * m) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) by
        simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
      show νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν = 0 from sk, smul_zero, zero_add]
    exact (cont_eq_lem_108 i j).mul_left _
  obtain ⟨η, D, k, ρ, CoreArithmeticNs646, h_step_hyp_33182, e1, b, t, ht, e2⟩ := h a
  generalize hx : (4 : ℤ) • a + (2 * l : ℤ) • η = x at h_step_hyp_33182
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast convexMeasureDef_642.ne'
  obtain ⟨c, hc⟩ := core_arithmetic_eq_lem_25028 (w := (4 * q ^ 2 * coreArithmeticDef_62 (ν *ᵥ x) x : ℤ) / l) (T := 8 * M ^ 2 * l * e) h_step_hyp_33182 fun u a => by
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := hu _ (up (8 * M ^ 2 * l * e) u a)
    rw [it (8 * M ^ 2 * l) x u a, pow_right_comm, pow_mul, matrix_linear_mem_lem_1776, one_pow, one_pow, one_mul,
      show ((8 * M ^ 2 * l : ℕ) : ℤ) • ν *ᵥ x = (4 * (2 * l) : ℤ) • ((M : ℤ) ^ 2) • ν *ᵥ x by push_cast; module,
      CoreArithmeticInjNs.core_arithmetic_eq_lem_23608 (artin_galois_prop_lem_422 sys convexMeasureDef_642 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406).1, CoreArithmeticInjNs.matrix_linear_eq_lem_5892, coreArithmeticDef_2886]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have matrix_linear_eq_lem_9940 : 8 * M ^ 2 * m * l ^ 2 * k = D * (l * c - 4 * q ^ 2 * coreArithmeticDef_62 (ν *ᵥ x) x) := by
    have l1 : (l : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * l ^ 2 * e * e1 - 8 * M ^ 2 * l ^ 2 * k * hm
  have matrix_linear_eq_lem_662 : t * s * (l * c - 4 * q ^ 2 * coreArithmeticDef_62 (ν *ᵥ x) x) = 8 * M ^ 2 * m * (t * coreArithmeticDef_62 (N *ᵥ a) a + l * b) :=
    mul_left_cancel₀ (show (D : ℤ) ≠ 0 by positivity) (by linear_combination 8 * M ^ 2 * m * e2 - t * s * matrix_linear_eq_lem_9940)
  have matrix_linear_eq_lem_8308 : (l : ℤ) ∣ t * ((2 * M) ^ 2 * coreArithmeticDef_62 ((s • ν - (-2 * m) • N) *ᵥ a) a) := by
    refine ⟨t * s * c - 8 * M ^ 2 * m * b - t * s * 4 * q ^ 2 *
      (8 * coreArithmeticDef_62 (ν *ᵥ a) η + 8 * coreArithmeticDef_62 (ν *ᵥ η) a + 4 * l * coreArithmeticDef_62 (ν *ᵥ η) η), ?_⟩
    rw [← hx] at matrix_linear_eq_lem_662
    simp only [sub_mulVec, smul_mulVec, mulVec_add, mulVec_smul, CoreArithmeticInjNs.matrix_linear_eq_lem_7984, CoreArithmeticInjNs.matrix_linear_eq_lem_2212, CoreArithmeticInjNs.matrix_linear_eq_lem_5892, CoreArithmeticInjNs.matrix_linear_eq_lem_10496,
      CoreArithmeticInjNs.matrix_linear_eq_lem_2928, hq] at matrix_linear_eq_lem_662 ⊢
    push_cast at matrix_linear_eq_lem_662 ⊢
    linear_combination -matrix_linear_eq_lem_662
  exact (mvpolyPolyDef_976.dvd_or_dvd ((mvpolyPolyDef_976.dvd_or_dvd matrix_linear_eq_lem_8308).resolve_left ht)).resolve_left fun d =>
    lp.not_dvd_mul sqrtNormIntegralDef MvpolyPolyCardStruct14 (by exact_mod_cast mvpolyPolyDef_976.dvd_of_dvd_pow d)

end MatrixLinearNs2372.CoreArithmeticNs1376
