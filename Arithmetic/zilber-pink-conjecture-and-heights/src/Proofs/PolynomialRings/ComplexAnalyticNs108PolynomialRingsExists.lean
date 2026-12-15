import Proofs.CoreArithmetic.GRingPolynomialRings562
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108.G

theorem polynomial_rings_exists_lem_188 (A B : ℕ) : ∃ m, A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]

theorem card_exists_of_norm_lem {κ : Type} [Fintype κ] [DecidableEq κ] (J : ℕ) (v : ℕ → κ → κ → ℤ) (B E : ℝ) (hB : 1 ≤ B)
    (hE : 0 ≤ E) (core_arithmetic_eq_lem_15176 : ∀ j < J, ∀ a b, ‖v j a b‖ ≤ B)
    (matrix_eq_zero_lem_168 : (3 * B) ^ (Fintype.card κ * Fintype.card κ) * E ≤ J) :
    ∃ (w : κ → κ → ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w := by
  obtain ⟨w, -, hw⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J) (f := v)
    (t := Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : κ => Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊) (b := E)
    (fun j hj => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by
      have h := core_arithmetic_eq_lem_15176 j (Finset.mem_range.1 hj) a b
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.le_floor, ← Int.natCast_floor_eq_floor (by linarith)] at h
      exact Finset.mem_Icc.2 (abs_le.1 h))
    ⟨0, Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by simp⟩ (by
      have h1 : (Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊).card = 2 * ⌊B⌋₊ + 1 := by
        rw [Int.card_Icc]
        omega
      have h2 := Nat.floor_le (zero_le_one.trans hB)
      rw [Finset.card_range, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hE) matrix_eq_zero_lem_168
      rw [Fintype.card_piFinset]
      simp only [Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ]
      push_cast
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _)
  exact ⟨w, _, hw, fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩⟩

theorem polynomial_rings_eq_lem_410 : IsPolynomialRingsEqPred496 := by
  intro core_arithmetic_le_lem_6338 val_fld_5530 matrix_linear_eq_lem_2406 matrix_linear_le_lem_506 matrix_linear_eq_lem_13066 g c₀
  obtain ⟨C0, -, hE⟩ := matrix_linear_le_lem_506 g
  obtain ⟨C, hC, hT⟩ := matrix_linear_eq_lem_13066 g
  obtain ⟨c1, h1⟩ := core_arithmetic_le_lem_288 (16 * C) 4
  set n := Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) * Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g) with hn
  obtain ⟨m, hm⟩ := polynomial_rings_exists_lem_188 (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have h_eq_hyp_8532 : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, h2⟩ := core_arithmetic_le_lem_288 p 1
  obtain ⟨matrix_linear_eq_lem_12938, h3⟩ := core_arithmetic_le_lem_288 ((D + 6) ^ c₀) c₀
  refine ⟨c2 + matrix_linear_eq_lem_12938, fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ h_step_hyp_5020 => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ := hG.base
  have hY := hG.two
  have hR := mvpoly_poly_eq_lem_1986.1
  have val_fld_588 : 1 ≤ Z := by linarith
  set E := Real.exp Z with h_exp_le_hyp_114
  have h_step_hyp_29334 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have val_fld_2826 : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 h_step_hyp_5020
  have h_le_hyp_11368 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with matrix_eq_zero_lem_168
  have witt_subspace_eq_lem_336 : 18 * E ≤ q := Nat.le_ceil _
  have ConvexMeasureNs1344 : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have ConvexMeasureNs1902 : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_ne_zero_hyp_604 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 ConvexMeasureNs1902
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have core_arithmetic_exists_lem_182 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have CoreArithmeticNs820 : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ val_fld_2826
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_ne_zero_hyp_604, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul core_arithmetic_exists_lem_182 CoreArithmeticNs820 (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul polynomial_rings_eq_lem_3516 hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_ne_zero_hyp_604, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [polynomial_rings_eq_lem_4406, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : PlacedSiteTensor g ℤ, j < J → AbelianHeightsNs314 (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, IsComplexAnalyticMemPred8 𝔥 (τ false) ∧ MatrixLinearNs80 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + matrix_linear_eq_lem_12938) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.norm_le_lem_740 j (q * J) (mul_pos q0 ConvexMeasureNs1902)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((val_fld_5530 g _).2.1 𝔥 a1.1).1
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := ((core_arithmetic_le_lem_6338 g 𝔥 _ hN).2.2.2.1 N).1 a2
    have polynomial_rings_le_lem_1128 : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := matrix_linear_eq_lem_2406 g a mvpoly_poly_eq_lem_1986 (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, polynomial_rings_eq_lem_4406, ← core_arithmetic_le_lem_4402] at e1
    have e2 := ((hE _ (hG.lin_indep_exists_lem.mem _ polynomial_rings_exists_lem_690 false)).2.2.2 _ a1.1.1).2
    have matrix_linear_eq_lem_9940 := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨artin_galois_le_lem_50 ((hT 𝔥 _ N v hN core_arithmetic_eq_lem_15176).2.2.1 _ (by linarith) matrix_linear_eq_lem_9940) ?_, τ, hτ1, hτ2, 𝔥, N, a1, core_arithmetic_eq_lem_15176, ?_⟩⟩
    · have polynomial_rings_le_lem_1056 : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := polynomial_rings_le_lem_1128.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (h_eq_hyp_8532.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) polynomial_rings_le_lem_1056 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at polynomial_rings_le_lem_1128
      exact (polynomial_rings_le_lem_1128.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ val_fld_588 (by omega))
  choose v core_arithmetic_eq_lem_15176 using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : PlacedSiteTensor g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    card_exists_of_norm_lem J v (E ^ p) E (one_le_pow₀ val_fld_2826) (by linarith) (fun j hj => (core_arithmetic_eq_lem_15176 j hj).1) (by
    refine le_trans ?_ ConvexMeasureNs1344
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 ConvexMeasureNs1902).ne')).1 h
  · refine artin_galois_le_lem_50 ((p2 ideal_zmod_eventually_lem hj0).2 ▸ (core_arithmetic_eq_lem_15176 ideal_zmod_eventually_lem (p2 ideal_zmod_eventually_lem hj0).1).1) ?_
    rw [h_exp_le_hyp_114, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ val_fld_588 (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (core_arithmetic_eq_lem_15176 j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)

end MatrixLinearNs2372.ComplexAnalyticNs108
