import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists
import Proofs.CoreArithmetic.CoreArithmeticNs3310CoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P
open MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1854 CoreArithmeticNs2720 Matrix Complex IntermediateField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ArtinGaloisNs986.sum_eq_lem_20 (matrix_linear_eq_lem_266 : CombinatoricsGraphNs1000) {g M R₀ : ℕ} (hR : CoreArithmeticNs1418.ContainsSpecialLinear R₀) (hκ : g ≤ R₀) (norm_le_lem_740 : CoreArithmeticNs1418.PolynomialRingsNs2324 g M R₀) (lt : CoreArithmeticNs1418.MatrixLinearNs514 g M R₀)
    (ht : CoreArithmeticNs1418.PolynomialRingsNs1464 g M R₀) : ∃ b ≤ CoreArithmeticNs1418.E 2 R₀, ∀ (τ : ArtinGaloisNs1088 g) k, ArtinGaloisNs846 M k τ →
      ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
  have key : ∀ r : ℕ, ∃ b : ℕ, b ≤ CoreArithmeticNs1418.absDef_436 (99 * r) R₀ ∧ ∀ (τ : ArtinGaloisNs1088 g) k, ArtinGaloisNs846 M k τ → Module.finrank ℚ (submoduleDef_14 τ) < r →
      ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (Module.finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, matrix_linear_eq_lem_13958⟩ : ∃ a, a = ((1 + R₀ + 1 + 1 + 1) * R₀ +
        (R₀ + (1 + (R₀ + 1 + 1) * R₀ + 1 + 1) * b + 1 + 1 + 1) * R₀) := ⟨_, rfl⟩
      have hb := matrix_linear_le_of_log_lem_6 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, CoreArithmeticNs1418.core_arithmetic_le_lem_3878 hR (by
        rw [matrix_linear_eq_lem_13958]; have := CoreArithmeticNs1418.core_arithmetic_le_lem_5336 (99 * r) R₀; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14), fun τ k hk hr => ?_⟩
      clear β
      have e := (matrix_linear_eq_lem_266 g τ hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht τ k _ hk hN
      have d0 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (Module.finrank ℚ k : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize Module.finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨𝔫, X, n0, polynomial_rings_exists_of_coeff_lem_6, nm, nn, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := norm_le_lem_740 τ k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨τ₁, k₁, i₁, d₁, r₁, up⟩ := lt τ k 𝔫 X hk ((matrix_linear_eq_lem_266 g τ hk.1).2.2.2.2 𝔫 polynomial_rings_exists_of_coeff_lem_6 nm nn) nm n0 nd
        obtain ⟨N₁, c1, mvpoly_poly_eq_lem_1986⟩ := ih τ₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (Module.finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (R₀ + 1 + 1) * R₀) := by
          refine (show _ ≤ (Module.finrank ℚ k : ℝ) * (X + 2) ^ R₀ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (Module.finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast mvpoly_poly_eq_lem_1986).trans
          (matrix_linear_le_lem_414 (by positivity) (matrix_linear_le_lem_944 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ R₀ by exact_mod_cast hN').trans ((matrix_linear_le_lem_414 (by positivity)
          (matrix_linear_le_lem_944 p2 (matrix_linear_le_lem_944 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (Module.finrank ℚ (AbelianHeightsNs14 g ℚ) + 1)
  replace β := β.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_2260 (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 hR (by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (by with_reducible assumption) | exact CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_4396 (by with_reducible assumption) (by positivity) | exact CoreArithmeticNs1418.CoreArithmeticNs580.log_sqrt_eq_lem (by with_reducible assumption) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.CoreArithmeticNs580.matrix_det_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.add | apply CoreArithmeticNs1418.CoreArithmeticNs580.mul | apply CoreArithmeticNs1418.CoreArithmeticNs580.pow | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_300 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_prop_lem_12 | apply CoreArithmeticNs1418.CoreArithmeticNs580.exp_abs_eq_lem | apply CoreArithmeticNs1418.CoreArithmeticNs580.log_eq_lem_2 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_44 | apply CoreArithmeticNs1418.CoreArithmeticNs580.core_arithmetic_eq_lem_16 | apply CoreArithmeticNs1418.CoreArithmeticNs580.sqrt_le_lem) | exact CoreArithmeticNs1418.Le.abelian_heights_le_lem_14 | exact CoreArithmeticNs1418.CoreArithmeticNs580.abelian_heights_le_lem_14)))
  exact ⟨b, β, fun τ k hk => key τ k hk (Nat.lt_succ_of_le (Submodule.finrank_le (submoduleDef_14 τ).toSubmodule))⟩

open CoreArithmeticNs1418 in
theorem artin_galois_eq_lem_6830 (num : CoreArithmeticNs938) : IsArtinGaloisExistsPred522 := by
  intro g R k τ s f o
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := s.2 g le_rfl
  have hM : 0 < core_arithmetic_eq_of_matrix_lem_476 g := Nat.factorial_pos _
  have tac_step_4 := core_arithmetic_eq_lem_2178 g _ hM dvd_rfl
  have IsCoreArithmeticLePred110 : E 80 (E 20 (core_arithmetic_eq_of_matrix_lem_476 g)) ≤ R := by
    rw [abs_le_lem_1444]
    exact ((abs_le_lem_1778 (lt_ack_right 5 _).le _).trans (ack_le_ack le_rfl (by norm_num))).trans witt_subspace_eq_lem_336
  clear witt_subspace_eq_lem_336
  generalize core_arithmetic_eq_of_matrix_lem_476 g = M at hM tac_step_4 IsCoreArithmeticLePred110
  generalize E 20 M = b at tac_step_4 IsCoreArithmeticLePred110
  have abs_lt_lem_418 := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨e1, e2⟩ := matrix_linear_eq_lem_9222 J.core_arithmetic_eq_lem_22106 card_eq_lem_134 g M b tac_step_4
  have lv : ComplexAnalyticNs108.ConvexMeasureSitesNs g M := ⟨dvd_trans ⟨4, rfl⟩ tac_step_4.dvd, ⟨_, tac_step_4.polynomial_rings_prop_lem_952, J.core_arithmetic_iff_lem_596 g M hM⟩, tac_step_4.galois_mem_lem_4, _, e1⟩
  have h := J.core_arithmetic_eq_lem_4152 g M _ lv ⟨tac_step_4.mono (core_arithmetic_le_lem_4468 30 b), e1, (IsCombinatoricsGraphLtPred14.eqn (core_arithmetic_eq_lem_21038 ⟨⟩) IsCombinatoricsGraphLtPred14.cut g M b tac_step_4 lv).mono (up le_rfl)⟩
  rw [abs_le_lem_1444] at h
  obtain ⟨β, hβ, key⟩ := ArtinGaloisNs986.sum_eq_lem_20 (core_arithmetic_eq_lem_15398 ⟨⟩) (abs_lt_lem_418.E _) (core_arithmetic_le_lem_5026 _ tac_step_4.core_arithmetic_le_lem_1050) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [abs_le_lem_1444] at hβ
  replace hβ : β ≤ R := (up hβ).trans IsCoreArithmeticLePred110
  obtain ⟨C, hC, matrix_linear_lt_lem_352⟩ := T.combinatorics_graph_lt_lem_716 abelian_heights_eq_lem_1568 (core_arithmetic_eq_lem_21310 ⟨⟩) (core_arithmetic_prop_lem_3652.val_fld_1424 core_arithmetic_prop_lem_3652.val_fld_5610) g M _ _ tac_step_4.base hM b abs_lt_lem_418 tac_step_4.le.1 tac_step_4.le.2
  have matrix_linear_prop_lem_1058 : 8 * M ^ 2 * C ≤ R := le_trans (up (matrix_linear_eq_lem_192 (k := 1) abs_lt_lem_418
    (Le.mul (Le.mul Le.abelian_heights_le_lem_14 (Le.pow (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 1 tac_step_4.le.1)) Le.abelian_heights_le_lem_14)) (Le.coreArithmeticDef_56 hC)))) IsCoreArithmeticLePred110
  clear IsCoreArithmeticLePred110 h e1 e2 hC
  have pr := artin_galois_eq_lem_1596 hM
  have core_arithmetic_eq_of_matrix_lem_184 : IsIntegral ℚ _ := (pr.isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional core_arithmetic_eq_of_matrix_lem_184
  have mvpoly_poly_tot_deg_le_lem_236 : Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ ≤ 8 * M ^ 2 := by
    rw [adjoin.finrank core_arithmetic_eq_of_matrix_lem_184, ← Polynomial.cyclotomic_eq_minpoly_rat pr (by positivity), Polynomial.natDegree_cyclotomic]
    exact Nat.totient_le _
  obtain ⟨k₁, a, d₁⟩ := matrix_linear_lt_lem_352 τ (ℚ⟮ex (1 / (8 * M ^ 2))⟯ ⊔ k) {τ} inferInstance
    (le_sup_left (b := k) (mem_adjoin_simple_self _ _)) fun σ s => by
      obtain ⟨τ', u, γ, x, y⟩ := o.2 σ fun a m => s a (le_sup_right (b := k) m)
      exact ⟨τ', u, γ, x, Finset.mem_singleton.2 y⟩
  have d₂ : Module.finrank ℚ k₁ ≤ tensorPower 1 R (Module.finrank ℚ k) := by
    refine le_trans ?_ ((num.2.1 0 R _ s.1).2.2 R le_rfl).1
    rw [Finset.card_singleton, mul_one] at d₁
    refine (d₁.trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ mvpoly_poly_tot_deg_le_lem_236)))).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (matrix_linear_prop_lem_1058.trans ((Nat.le_mul_self R).trans (Nat.lt_pow_self (by norm_num)).le))
  obtain ⟨N, cN, hN⟩ := key τ k₁ a
  replace hN : N ≤ tensorPower 2 R (Module.finrank ℚ k) := (hN.trans (Nat.pow_le_pow_right (by omega) hβ)).trans
    (num.1 0 1 2 R _ _ s.1 (by omega) (by omega) d₂)
  obtain ⟨γ, hγ⟩ := tac_step_4.red.1 τ o.1
  have matrix_linear_exists_lem_470 := tac_step_4.red.2.1 _ hγ
  obtain ⟨𝔥, a1, a2⟩ := (core_arithmetic_eq_lem_15510 ⟨⟩ g γ τ).1 N cN
  have IsMvpolyPolyCoeffEventuallyPred : (0 : ℝ) < MatrixLinearNs2372.N.zmodZmodDef g := by exact_mod_cast MatrixLinearNs2372.N.abelian_heights_lt_lem_88 g
  obtain ⟨κ, hκ, artin_galois_eq_lem_4184⟩ := matrix_linear_exists_lem_66 matrix_linear_eq_lem_1458 core_arithmetic_eq_lem_24072 g _ (one_div_pos.2 IsMvpolyPolyCoeffEventuallyPred) R s.1 (by omega)
    (by rw [one_div, inv_inv]; exact_mod_cast core_arithmetic_exists_lem_182)
  have l : (N + 2) ^ κ ≤ tensorPower 16 R (Module.finrank ℚ k) := (Nat.pow_le_pow_right (by omega) hκ).trans
    (num.1 13 2 16 R _ _ s.1 (by omega) (by omega) hN)
  refine ⟨γ, 𝔥, matrix_linear_exists_lem_470, a1, fun x m => Submodule.span_mono ?_
    ((artin_galois_eq_lem_4184 𝔥 _ ((matrix_linear_eq_lem_10910 g _).2.1 𝔥 a1.1).1).1 N matrix_linear_exists_lem_470 a2 m)⟩
  rintro y ⟨core_arithmetic_le_lem_1694, z, y2, h_val_hyp_172⟩
  exact ⟨core_arithmetic_le_lem_1694, z, y2, fun i j => (h_val_hyp_172 i j).trans (by exact_mod_cast l)⟩

end TorsionPoints.P
