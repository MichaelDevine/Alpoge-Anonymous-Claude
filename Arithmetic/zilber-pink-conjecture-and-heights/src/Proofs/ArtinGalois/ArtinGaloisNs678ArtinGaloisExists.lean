import Proofs.MatrixLinear.ArtinGaloisNs678WittSubspaceWitt

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 abs_sum_iff_lem_2 matrix_le_lem_102 norm_le_lem_690)
open B (linear_recurrence_iff_lem_16 sum_exists_of_lin_indep_lem)
variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {𝔱 V : MatrixLinearNs1520 D.n} {N d : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℤ} {f : Polynomial ℤ}

theorem artin_galois_exists_lem_598 (mvpoly_poly_deriv_eq_lem_24 : PolynomialRingsMapsNs → FinrankSubmoduleStruct2) (h_step_hyp_24102 : IsDiscrFinrankEqPred) (polynomial_rings_eventually_lem_80 : IsDiscrPrimeExistsPred2) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (diff_matrix_det_eq_lem : IsArtinGaloisExistsPred580) (wf : MatrixLinearNs126) (abs_exists_lem_148 : IsPrimeExistsPred94) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (st : IsAbsMemPred40) (ta : combinatoricsGraphDef_604) (matrix_linear_eq_lem_9946 : IsDiffLePred)
    (sl : IsMvpolyPolyExistsPred266) (witt_subspace_eq_lem_654 : IsFinrankNormExistsPred) (core_arithmetic_eq_lem_10620 : CoreArithmeticNs2568.IsTotDegExistsPred4) (S : WittSubspaceNs1120) : IsArtinGaloisEqPred18 S := by
  intro ch ty abelian_heights_le_lem_94 f₀ D
  obtain ⟨c₁, ch⟩ := mvpoly_poly_deriv_eq_lem_24 ch
  obtain ⟨c₂, abelian_heights_le_lem_94⟩ := abelian_heights_le_lem_94 D
  obtain ⟨c₃, tr⟩ := tor ta D
  obtain ⟨c₄, wf⟩ := wf D.n
  obtain ⟨h_step_hyp_20200, core_arithmetic_eq_lem_10620⟩ := core_arithmetic_eq_lem_10620 ((D.n + 1) ^ (D.n + 1))
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * h_step_hyp_20200 + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h matrixLinearDef_580 => ?_⟩
  have artin_galois_iff_lem_86 := (ty D U y G.IsSumPrimeExistsPred2.1).1
  obtain ⟨s1, -, witt_subspace_eq_lem_2272⟩ := st D U y G.IsSumPrimeExistsPred2.1.1
  obtain ⟨matrix_linear_le_lem_2338, -, cm, -⟩ := witt_subspace_eq_lem_2272 e F
  obtain ⟨le, B', z, f, d, b', T⟩ := tr h
  obtain ⟨-, matrix_deriv_coeff_eq_lem, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.IsSumPrimeExistsPred2.1.1 F T le
  obtain ⟨fd, fr, IsMvpolyPolyCoeffNeZeroPred, st'⟩ := polynomialRingsDef_528 T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := sum_exists_of_lin_indep_lem F₁
  have polynomial_rings_eq_lem_3844 := core_arithmetic_eq_lem_10620 F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.matrix_linear_eq_of_mvpoly_poly_lem_274.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.matrix_linear_eq_of_mvpoly_poly_lem_274.2.2.2.2 _ (IsMvpolyPolyCoeffNeZeroPred σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, cont_sum_eq_lem_2, IsCoreArithmeticLtPred24, abelian_heights_le_lem_94⟩ := abelian_heights_le_lem_94 k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  obtain ⟨h_step_hyp_2390, nb, deriv_norm_integral_le_lem_2⟩ := G.IsSumPrimeExistsPred2.2
  obtain ⟨⟨Ω, core_arithmetic_eq_lem_3926, matrix_linear_le_lem_2040, polynomial_rings_iff_lem_290⟩, -⟩ := wf D.L e _ (det_ne_zero_lem_14 D.mem) matrix_linear_le_lem_2338 matrix_deriv_coeff_eq_lem
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * h_step_hyp_2390 := ⟨_, rfl⟩
  have core_arithmetic_ne_zero_lem_70 := h.1
  have abelianHeightsDef_526 : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.artin_galois_exists_lem_598.1; have := deriv_norm_integral_le_lem_2.1; rw [hr]; positivity
  have linear_recurrence_eq_lem_476 := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => matrixLinearDef_580 _ (matrix_linear_le_lem_2040 ω.2)
  choose l u _ l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 using fun ω : Ω => ch (IsPolynomialRingsEqPred380 F₁ ⊓ IsPolynomialRingsEqPred380 K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (ArtinGaloisNs896.B.linear_recurrence_le_lem_58 le_sup_left) (ArtinGaloisNs896.B.linear_recurrence_le_lem_58 le_sup_right)⟩ (fun ρ m => ⟨linear_recurrence_iff_lem_16.2 fun a i => (congrArg (τ ω)
      (linear_recurrence_iff_lem_16.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (IsPolynomialRingsEqPred380 K).mul_mem ((IsPolynomialRingsEqPred380 K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(h_step_hyp_24102 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (h_step_hyp_24102 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have val_iff_lem_160 : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' val_fld_846 δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := tr h'
    obtain ⟨-, ca', -, complexAnalyticDef_42, -⟩ := sl D U y e val_fld_846 _ z' f' d' G.IsSumPrimeExistsPred2.1.1 F T' le'
    have lv := norm_abs_le_lem_8 v.hp.1 core_arithmetic_ne_zero_lem_70 fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have matrixLinearDef_832 := norm_abs_le_lem_8 v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin diff_matrix_det_eq_lem (a := polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w (3 * N)).1)) (a' := (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w' (3 * N)).1))⁻¹) matrix_linear_le_lem_2338 matrix_deriv_coeff_eq_lem polynomial_rings_iff_lem_290 fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := sum_exists_of_lin_indep_lem (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', supp_coeff_eq_lem_16, complex_analytic_eq_lem_432⟩, -⟩ := polynomial_rings_eventually_lem_80 _ (u ω) (F₁ ⊔ K)
    have h_step_hyp_46078 : ∀ {A : AlgClosureLoc10}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ IsPolynomialRingsEqPred380 A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (complex_analytic_eq_lem_432 a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (linear_recurrence_iff_lem_16.1 j a m))
    exact matrix_linear_eq_lem_192 mvpoly_poly_eq_lem_1152 abs_exists_lem_148 mvpolyPolySuppDef_90 st matrix_linear_eq_lem_9946 witt_subspace_eq_lem_654 R G artin_galois_iff_lem_86 F s s' h h' T T' matrix_deriv_coeff_eq_lem ca' complexAnalyticDef_42 deriv_norm_integral_le_lem_2 (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (val_iff_lem_160 ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (val_iff_lem_160 ω) cn
      (fun W => abelian_heights_le_lem_94 _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (sqrtNormIntegralDef ω)) lv matrixLinearDef_832 supp_coeff_eq_lem_16
      (linear_recurrence_iff_lem_16.2 fun a m => (h_step_hyp_46078 le_sup_right (core_arithmetic_le_lem_1308 ω).2 a m).trans (linear_recurrence_iff_lem_16.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => h_step_hyp_46078 le_sup_left (core_arithmetic_le_lem_1308 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have convexMeasureDef_642 : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have h_eq_hyp_8362 := Real.log_nonneg q0
    have matrix_linear_eq_lem_4104 : (0 : ℝ) ≤ B := B.cast_nonneg
    have core_arithmetic_le_lem_1694 : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (polynomial_rings_eq_lem_3844.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.artin_galois_exists_lem_598.2.1.trans ‹_›)) (cont_sum_eq_lem_2.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have h_val_hyp_172 := Real.log_le_log (Nat.cast_pos.2 abelianHeightsDef_526) (Nat.cast_le.2 y2)
    have IsWittSubspaceLtPred50 := Real.log_le_log (by positivity) (Nat.cast_le.2 (IsCoreArithmeticLtPred24.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at h_val_hyp_172 IsWittSubspaceLtPred50
    have h_eventually_hyp_96 : ((IsPolynomialRingsEqPred380 F₁ ⊓ IsPolynomialRingsEqPred380 K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((h_step_hyp_24102 F₁).1.trans_le fr) ((h_step_hyp_24102 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at core_arithmetic_le_lem_2090
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have core_arithmetic_le_lem_5742 : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using core_arithmetic_eq_lem_3926)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((core_arithmetic_le_lem_2090 ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (ArtinGaloisNs896.B.linear_recurrence_le_lem_88 core_arithmetic_le_lem_5742 _) (by linarith))) _)) _
    push_cast at IsWittSubspaceLtPred50 h_val_hyp_172 core_arithmetic_le_lem_1694 ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]

end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678
