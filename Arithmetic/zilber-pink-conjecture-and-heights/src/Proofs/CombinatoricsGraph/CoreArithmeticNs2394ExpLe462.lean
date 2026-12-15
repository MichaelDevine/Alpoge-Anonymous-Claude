import Proofs.CoreArithmetic.GRingPolynomialRings562
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open MatrixLinearNs2372.ComplexAnalyticNs108.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exp_le_lem_462 (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

theorem exp_exists_lem_6 (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  rw [← mul_one (k : ℝ), Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) k

theorem exp_le_lem_386 (K L M : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L) (hM : 0 ≤ M) (c₁ : ℕ) : ∃ c : ℕ, ∀ Y : ℝ, 2 ≤ Y →
    Y ≤ Y ^ c ∧ (K * ((Y ^ c) ^ c₁ + L * Y) + 1) * Real.exp (M * Y) ≤ Real.exp (Y ^ c) := by
  set d := c₁ + 1 with hd
  set W : ℝ := (K * (1 + L) + 1) * (2 ^ (d + 1) * (d + 1).factorial) with hW
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := by positivity
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_288 (W + 2 * M + 1) 1
  refine ⟨c, fun Y hY => ?_⟩
  have h := hc Y hY
  rw [pow_one] at h
  generalize Y ^ c = Z at h
  have h1 : Y ≤ Z := by nlinarith
  have h2 : M * Y ≤ Z / 2 := by nlinarith
  have h3 : W ≤ Z := by nlinarith
  have IsConvexMeasureExistsPred82 : 1 ≤ Z := by linarith
  have h4 : Z ^ c₁ ≤ Z ^ d := pow_le_pow_right₀ IsConvexMeasureExistsPred82 (Nat.le_succ _)
  have h5 : Z ≤ Z ^ d := le_self_pow₀ IsConvexMeasureExistsPred82 (Nat.succ_ne_zero _)
  have core_arithmetic_eq_lem_23628 : K * (Z ^ c₁ + L * Y) + 1 ≤ (K * (1 + L) + 1) * Z ^ d := by
    have : L * Y ≤ L * Z ^ d := mul_le_mul_of_nonneg_left (h1.trans h5) hL
    have : K * (Z ^ c₁ + L * Y) ≤ K * (Z ^ d + L * Z ^ d) := mul_le_mul_of_nonneg_left (by linarith) hK
    linarith
  have h7 : (K * (1 + L) + 1) * Z ^ d ≤ Real.exp (Z / 2) := by
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (Z / 2) (by linarith) (d + 1))
    rw [div_pow, div_div, le_div_iff₀ (by positivity), pow_succ Z d, mul_right_comm, ← hW, mul_comm W]
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  refine ⟨h1, ?_⟩
  calc _ ≤ Real.exp (Z / 2) * Real.exp (Z / 2) :=
        mul_le_mul (core_arithmetic_eq_lem_23628.trans h7) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp Z := by rw [← Real.exp_add, add_halves]

theorem combinatorics_graph_eq_lem_1126 : IsPolynomialRingsEqPred1274 := by
  intro core_arithmetic_eq_lem_9840 core_arithmetic_le_lem_2090 val_fld_5530 matrix_linear_le_lem_506 ch matrix_linear_le_lem_2088 prop sum_exists_lem_330 polynomial_rings_eq_lem_410 matrix_linear_eq_lem_6368 g c₀
  obtain ⟨C, hC, hE⟩ := matrix_linear_le_lem_506 g
  obtain ⟨C₃, -, hT⟩ := matrix_linear_le_lem_2088 g
  obtain ⟨cF, hF⟩ := sum_exists_lem_330 g
  obtain ⟨c₁, h₁⟩ := polynomial_rings_eq_lem_410 g c₀
  obtain ⟨c₂, h₂⟩ := matrix_linear_eq_lem_6368 g
  have hc₂ : (0 : ℝ) ≤ c₂ := Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := exp_le_lem_386 ((2 * cF + 1 + c₂ : ℕ) : ℝ) (C + 2 * c₂ + 6) (2 * c₂ + 1) (Nat.cast_nonneg _)
    (by linarith) (by linarith) c₁
  refine ⟨c * c₁, ?_⟩
  intro G _ ρ 𝒯 A a τ₀ Y D hb
  have hY := D.two
  obtain ⟨h_step_hyp_5020, hnum⟩ := hc Y hY
  obtain ⟨v, P, hP, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_7230⟩ := h₁ G ρ 𝒯 A a τ₀ Y (Y ^ c) D hb h_step_hyp_5020
  obtain ⟨t₁, ht₁⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (Real.exp_pos _).trans_le hP)
  obtain ⟨hball, τ, hτ, h_step_hyp_1286, 𝔥, N, h_iff_hyp_74, hpr, hN⟩ := core_arithmetic_eq_lem_7230 t₁ ht₁
  have F := D.lin_indep_exists_lem
  obtain ⟨h_step_hyp_7150, hc0, -, h_step_hyp_15398, h0⟩ := D.base
  rw [← hc0] at h0
  have h_eq_hyp_2056 := F.mem τ₀ h_step_hyp_15398 false
  have hS := F.mem τ hτ false
  have matrix_linear_prop_lem_2132 : ∀ (t : ArtinGaloisNs1088 g) (𝔩 : Lie g), IsComplexAnalyticMemPred8 𝔩 t → ArtinGaloisNs1668 𝔩 t := fun t 𝔩 h => ((val_fld_5530 g t).2.1 𝔩 h.1).1
  refine ⟨τ, hτ, 𝔥, N, h_iff_hyp_74, ⟨hpr.1, fun X => ⟨matrix_linear_exists_lem_20 v X, hpr.2 X⟩⟩, by rwa [pow_mul], ?_⟩
  obtain ⟨k, hk, hch⟩ := D.ch
  set k' : ℕ := c₂ * (k + 1) + 1 with hk'
  have h_step_hyp_58398 : (k' : ℝ) ≤ (2 * c₂ + 1) * Y := by
    rw [hk']; push_cast; nlinarith
  have h_le_hyp_2840 : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₂ + 1) * Y) := (exp_exists_lem_6 k').trans (Real.exp_le_exp.2 h_step_hyp_58398)
  have h_eq_hyp_4966 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ (by norm_num)
  have h_diff_hyp : 0 ≤ (Y ^ c) ^ c₁ := by positivity
  set U : ℝ := (Y ^ c) ^ c₁ + (C + 2 * c₂ + 6) * Y with hU
  have val_fld_4958 : 2 ≤ U := by nlinarith
  set B := Real.exp U with hB
  have val_fld_2436 : 2 ≤ B := val_fld_4958.trans (exp_le_lem_462 U)
  have zmodDef_270 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have mvpoly_poly_eq_lem_1986 : C * Real.exp Y * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp C * Real.exp Y * Real.exp Y := by gcongr; exact exp_le_lem_462 C
      _ = Real.exp (C + Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have polynomial_rings_eq_lem_4406 : 3 * 2 ^ k' * Real.exp Y ≤ B := by
    calc _ ≤ Real.exp 3 * Real.exp ((2 * c₂ + 1) * Y) * Real.exp Y := by gcongr; exact exp_le_lem_462 3
      _ = Real.exp (3 + (2 * c₂ + 1) * Y + Y) := by rw [Real.exp_add, Real.exp_add]
      _ ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have polynomial_rings_eq_lem_3516 : AbelianHeightsNs314 B v := artin_galois_le_lem_50 core_arithmetic_eq_lem_15176 (Real.exp_le_exp.2 (by nlinarith))
  have matrix_eq_zero_lem_168 : ∀ (j : ℕ), j ≤ k' → ∀ t ∈ absDef_314 g, Eqv (3 * 2 ^ j) (sym (a.β a.c)) t → AbelianHeightsNs314 B (artinGaloisDef_132 t) := by
    intro j hj t ht h
    rw [← h0] at h
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ k' := pow_le_pow_right₀ (by norm_num) hj
    refine artin_galois_le_lem_50 ((((hE _ h_eq_hyp_2056).2.2.2 t ht).2 _ (by linarith) h).2.2.2.2.1 _ hb) (le_trans ?_ polynomial_rings_eq_lem_4406)
    gcongr
  set n : ℕ := ⌈((2 * cF + 1 + c₂ : ℕ) : ℝ) * U⌉₊ with hn
  have hn1 : n * 2 ^ k' ≤ P.card := by
    have h1 : (n : ℝ) ≤ ((2 * cF + 1 + c₂ : ℕ) : ℝ) * U + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) * 2 ^ k' ≤ P.card :=
      (mul_le_mul h1 h_le_hyp_2840 (by positivity) (by positivity)).trans (hnum.trans hP)
    exact_mod_cast h2
  obtain ⟨Φ, hΦ, h_eq_hyp_5178⟩ := hF (submoduleDef_244 v)
  have key := h₂ G ρ 𝒯 A B (B ^ cF * (B ^ cF * B * (1 / 4) ^ n)) v F D.gen val_fld_2436 (fun γ hγ => by
      have h := (((hE _ h_eq_hyp_2056).2.2.2 _ (F.mem _ (F.artin_galois_exists_of_submodule_lem γ τ₀ h_step_hyp_15398) false)).2 _ zmodDef_270 (D.eq γ hγ false)).2.2.2.2.2
        _ (ρ false γ) rfl hb
      exact ⟨artin_galois_le_lem_50 h.1 mvpoly_poly_eq_lem_1986, artin_galois_le_lem_50 h.2 mvpoly_poly_eq_lem_1986⟩) polynomial_rings_eq_lem_3516 τ hτ
    (matrix_eq_zero_lem_168 0 (Nat.zero_le _) _ hS (by
      rw [h_step_hyp_1286]
      exact (prop g 0 0 a a (fun _ => 0) 0 ∅ h_step_hyp_7150 (differentiable_const _)
        ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (fun _ _ _ => norm_zero.le)
        (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₁ hball).2))
    (hT 𝔥 _ N v (matrix_linear_prop_lem_2132 _ _ h_iff_hyp_74) hpr).1 (by
      have h1 : B ^ (2 * cF + 1 + c₂) ≤ 4 ^ n := by
        rw [hB, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (Nat.le_ceil _)).trans ?_
        rw [← hn, ← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ = B ^ (2 * cF + 1 + c₂) * (1 / 4) ^ n := by ring
        _ ≤ 4 ^ n * (1 / 4) ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num)
    (fun γ hγ p q => by
      have hst := (ch g k a h_step_hyp_7150).2.2 G (ρ false) A c₂ γ hch hγ
      have hS' : arithmeticAction (ρ false γ).1 (τ false) ∈ absDef_314 g := F.mem _ (F.artin_galois_exists_of_submodule_lem γ τ hτ) false
      have hw : sym (complexAnalyticDef_36 (ρ false γ) (a.β t₁)) = arithmeticAction (ρ false γ).1 (τ false) := by
        rw [complexAnalyticDef_36, ← h_step_hyp_1286, (core_arithmetic_eq_lem_9840 g).1 _ hS']
      have hw' : complexAnalyticDef_36 (ρ false γ) (a.β t₁) ∈ ArtinGaloisNs2080 g := by
        change sym _ ∈ absDef_314 g
        rwa [hw]
      have hp := fun p q => prop g k' n a _ (fun w => Φ w p q) (B ^ cF * B) P h_step_hyp_7150 (hΦ p q) hst
        (fun w hw he => ((h_eq_hyp_5178 w hw).2 B B val_fld_2436 (matrix_eq_zero_lem_168 k' le_rfl _ hw he)).1 (matrix_iff_lem_2.2 polynomial_rings_eq_lem_3516) p q)
        (fun z hz => by
          obtain ⟨matrix_linear_mem_lem_1776, t, ht, matrix_linear_ne_zero_lem_38, 𝔩, N', matrix_linear_mem_lem_616, polynomialRingsDef_754, -⟩ := core_arithmetic_eq_lem_7230 z hz
          have h1 := (hT 𝔩 _ N' v (matrix_linear_prop_lem_2132 _ _ matrix_linear_mem_lem_616) polynomialRingsDef_754).1
          have h2 := F.mem t ht false
          rw [matrix_linear_ne_zero_lem_38] at h1 h2
          exact ⟨matrix_linear_mem_lem_1776, by rw [(h_eq_hyp_5178 _ h2).1 h1]; rfl⟩) hn1 t₁ hball
      rw [← hw]
      exact ((h_eq_hyp_5178 _ hw').2 B _ val_fld_2436 (matrix_eq_zero_lem_168 k' le_rfl _ hw' (hp p q).2)).2 (fun p q => (hp p q).1) p q)
  intro τ' hτ'
  exact ⟨F.mem τ' hτ' false, h_iff_hyp_74.1.2.1,
    ((core_arithmetic_le_lem_2090 g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N v (matrix_linear_prop_lem_2132 _ _ h_iff_hyp_74) hpr).2.2.2.1 _ (key τ' hτ'))⟩

end MatrixLinearNs2372.ComplexAnalyticNs108.CoreArithmeticNs2394
