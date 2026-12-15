module
public import Proofs.AbelianHeights.CorollariesMatrixDet74
public import Proofs.ComplexAnalytic.ComplexAnalyticNs124ComplexAnalyticNs20
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart108
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart110
public import Proofs.CoreArithmetic.CorollariesNormAbsLe
public import Proofs.ComplexAnalytic.CorollariesCoeffNormLe
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticSum
public import Proofs.CoreArithmetic.CorollariesNormAbsNe
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart52

@[expose] public section

namespace Corollaries

open AbcStatement Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

namespace ComplexAnalyticNs124

theorem abs_mem_lem_252 {s : Set ℂ} (hs : s.Countable) :
    {τ : ℍ | Function.Periodic.qParam 1 τ ∈ s}.Countable := by
  have hinj : Set.InjOn (fun τ : ℍ ↦ (Function.Periodic.qParam 1 τ, ⌊τ.re⌋)) Set.univ := by
    intro τ _ τ' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.1
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hτ : (τ : ℂ) = τ' + n := by
      refine mul_left_cancel₀ h2 ?_
      simp only [Complex.ofReal_one, div_one] at hn
      rw [hn]
      ring
    have core_arithmetic_eq_of_has_deriv_lem_2 : τ.re = τ'.re + n := by simpa using congrArg Complex.re hτ
    have core_arithmetic_le_lem_1142 : n = 0 := by
      have h3 := h.2
      rw [core_arithmetic_eq_of_has_deriv_lem_2, Int.floor_add_intCast] at h3
      omega
    ext
    simp [hτ, core_arithmetic_le_lem_1142]
  refine ((hs.prod (Set.countable_univ : (Set.univ : Set ℤ).Countable)).preimage_of_injOn
    (hinj.mono (Set.subset_univ _))).mono fun τ hτ ↦ ?_
  exact ⟨hτ, trivial⟩

theorem complex_analytic_prop_of_has_sum_lem_6 {β : ℕ → ℤ} {f : ℂ → ℂ}
    (h : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (β n : ℂ) * q ^ n) (f q)) :
    ComplexAnalyticNs20 ((PowerSeries.mk β).map (Int.castRingHom ℂ)) f :=
  complex_analytic_prop_of_has_sum_coeff_lem (by filter_upwards [h] with q hq; simpa using hq)

theorem complex_analytic_prop_of_has_sum_norm_lem (h_mem_hyp_3946 : MatrixLinearNs178) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (val_fld_4958 : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (polynomial_rings_le_lem_644 : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (h_le_hyp_8378 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ) (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (m D : ℕ) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (c : Fin m × Fin (D + 1) → ℤ) (hc : c ≠ 0) :
    ∑ x, c x • (PowerSeries.mk b ^ (x.1 : ℕ) * PowerSeries.mk (b' 0) ^ (x.2 : ℕ) *
      PowerSeries.mk (b' 1) ^ (D - x.2)) ≠ 0 := by
  intro witt_subspace_eq_zero_lem_174
  have h_eventually_hyp_58 : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      val_fld_4958 i q (mem_ball_zero_iff.mp hq)
  set Φ : ℂ → ℂ := fun q ↦ ∑ x : Fin m × Fin (D + 1),
    (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)) with hΦ
  have h_step_hyp_37298 : ComplexAnalyticNs20 0 Φ := by
    have h := ComplexAnalyticNs20.core_arithmetic_prop_lem_8 Finset.univ
      (fun x ↦ c x • ((PowerSeries.mk b).map (Int.castRingHom ℂ) ^ (x.1 : ℕ) *
        (PowerSeries.mk (b' 0)).map (Int.castRingHom ℂ) ^ (x.2 : ℕ) *
          (PowerSeries.mk (b' 1)).map (Int.castRingHom ℂ) ^ (D - x.2)))
      (fun x q ↦ (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)))
      fun x _ ↦
      ((((complex_analytic_prop_of_has_sum_lem_6 hb).pow (x.1 : ℕ)).mul
        ((complex_analytic_prop_of_has_sum_lem_6 (h_eventually_hyp_58 0)).pow (x.2 : ℕ))).mul
          ((complex_analytic_prop_of_has_sum_lem_6 (h_eventually_hyp_58 1)).pow (D - x.2))).combinatorics_graph_prop_lem (c x)
    have h0 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) witt_subspace_eq_zero_lem_174
    simp only [map_sum, map_zsmul, map_mul, map_pow, map_zero] at h0
    rw [h0] at h
    exact h
  have h_step_hyp_13782 : MeromorphicOn Φ (Metric.ball 0 1) := by
    have h_step_hyp_16730 : ∀ i, MeromorphicOn (U i) (Metric.ball 0 1) := fun i ↦
      (analytic_prop_of_has_sum_norm_lem 1 _ _ (val_fld_4958 i)).meromorphicOn
    intro q hq
    exact MeromorphicAt.fun_sum fun x _ ↦ (MeromorphicAt.const _ q).mul
      ((((hu q hq).pow _).mul ((h_step_hyp_16730 0 q hq).pow _)).mul ((h_step_hyp_16730 1 q hq).pow _))
  have IsConvexMeasureExistsPred82 := norm_abs_ne_zero_lem_12 Φ h_step_hyp_13782
    (h_step_hyp_37298.complex_analytic_eventually_lem.filter_mono nhdsWithin_le_nhds)
  set P : Fin m → ℍ → ℂ := fun i τ ↦ ∑ k : Fin (D + 1), (c (i, k) : ℂ) *
    U 0 (Function.Periodic.qParam 1 τ) ^ (k : ℕ) * U 1 (Function.Periodic.qParam 1 τ) ^ (D - k)
    with hP
  have h_step_hyp_42774 : ∀ i, ∀ (σ : SL(2, ℤ)) (τ : ℍ), P i (σ • τ) =
      ((σ 1 0 : ℤ) * (τ : ℂ) + (σ 1 1 : ℤ)) ^ (12 * D) * P i τ := by
    intro i σ τ
    simp only [hP, polynomial_rings_le_lem_644, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (k : ℕ) + (D - k) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp k.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (k : ℕ)) * j ^ (12 * (D - k)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have hsub : {τ : ℍ | ∑ i, P i τ * w τ ^ (i : ℕ) ≠ 0} ⊆
      {τ : ℍ | Function.Periodic.qParam 1 τ ∈ {q : ℂ | ‖q‖ < 1 ∧ Φ q ≠ 0}} := by
    intro τ hτ
    refine ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), ?_⟩
    have heq : ∑ i, P i τ * w τ ^ (i : ℕ) = Φ (Function.Periodic.qParam 1 τ) := by
      simp only [hP, hΦ, hw, Fintype.sum_prod_type, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact heq ▸ hτ
  have h_lin_indep_not_hyp := h_mem_hyp_3946 w m (12 * D) γ P h_step_hyp_42774 hinj ((abs_mem_lem_252 IsConvexMeasureExistsPred82).mono hsub)
  obtain ⟨⟨i₀, k₀⟩, hx⟩ := Function.ne_iff.mp hc
  have hc' : (fun k : Fin (D + 1) ↦ (c (i₀, k) : ℂ)) ≠ 0 := fun h ↦
    hx (by simpa using congrFun h k₀)
  refine h_lin_indep_not_hyp ((abs_mem_lem_252 (h_le_hyp_8378 D _ hc')).mono fun τ hτ ↦ ?_)
  exact ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), hτ i₀⟩


theorem complex_analytic_eq_lem_504 (M : ℕ) (τ : ℍ) :
    (((matrixDetDef_74 M) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((matrixDetDef_74 M) 1 1 : ℤ) : ℂ) =
      (M : ℂ) * τ + 1 := by
  simp [matrixDetDef_74]

theorem complex_analytic_prop_of_has_sum_norm_lem_2 (h_step_hyp_57512 : ConvexMeasureNs286) (h_step_hyp_15638 : CombinatoricsGraphNs950)
    (h_mem_hyp_3946 : MatrixLinearNs178) (C : ℝ) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (val_fld_4958 : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (polynomial_rings_le_lem_644 : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (h_lt_hyp_20 : ∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖U i q‖ ≤ C / Y ^ 12)
    (h_le_hyp_8378 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (M : ℕ) (hM : 1 ≤ M) (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ)
    (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (hinv : ∀ τ : ℍ, w (matrixDetDef_74 M • τ) = w τ) (m : ℕ) (hm : 1 ≤ m) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (B : Polynomial ℂ) (A : ℂ → ℂ) (hB0 : B.eval 0 = 1)
    (hA : AnalyticOnNhd ℂ A (Metric.closedBall 0 (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))))))
    (hAB : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → B.eval q ≠ 0 →
      A q = B.eval q * u q)
    (Y : ℝ) (h_mem_hyp_2608 : 1 / (8 * (M : ℝ) ^ 2) ≤ Y) (h_le_hyp_11368 : Y ≤ 1 / (4 * (M : ℝ) ^ 2))
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (hK : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖B.eval (Function.Periodic.qParam 1 τ)‖ ≤
        K₀ * ‖B.eval (Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ))‖)
    (matrix_linear_exists_lem_1118 MatrixLinearNs1958 : ℝ) (hSA : 1 ≤ matrix_linear_exists_lem_1118) (hSB : 1 ≤ MatrixLinearNs1958)
    (h_step_hyp_146 : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖A q‖ ≤ matrix_linear_exists_lem_1118)
    (hBS : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖B.eval q‖ ≤ MatrixLinearNs1958)
    (D : ℕ) (hD : 1 ≤ D) :
    2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      (log 3 + 2 * log m + 2 * log (matrix_linear_exists_lem_1118 ^ m * MatrixLinearNs1958 ^ m) + 2 * Y * (m * log K₀)) +
        D * (2 * log (max C 1 / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + 2 * log (D + 1) := by
  set C₁ := max C 1 with hC₁
  have h_le_hyp_10612 : 1 ≤ C₁ := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
  have h_lt_hyp_2004 : 0 < Y := lt_of_lt_of_le (by positivity) h_mem_hyp_2608
  have h_step_hyp_51648 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h_le_hyp_11368
    linarith
  have h_val_hyp_214 : Y ≤ 1 / 4 := by nlinarith
  have h_le_hyp_6406 : Y ≤ 1 := by linarith
  have h_lt_hyp_216 : 0 < (M : ℝ) * Y := by positivity
  have h_le_hyp_12894 : (M : ℝ) * Y ≤ 1 := by nlinarith
  set r₀ := exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) with hr₀
  set r := exp (-2 * π * Y) with hr
  have h_finrank_lt_hyp_28 : 0 < r := exp_pos _
  have h_le_hyp_6816 : r ≤ r₀ := exp_le_exp.mpr (by nlinarith [pi_pos])
  have h_le_hyp_2440 : r₀ < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc r₀ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  have hr1 : r ≤ 1 := h_le_hyp_6816.trans h_le_hyp_2440.le
  have h_le_hyp_3900 : 1 ≤ m * (D + 1) / 2 := (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
  have h_step_hyp_3524 : 2 * (m * (D + 1) / 2) ≤ m * (D + 1) := Nat.mul_div_le _ 2
  have hcard : Fintype.card (Fin m × Fin (D + 1)) = m * (D + 1) := by simp
  obtain ⟨a, ha⟩ : ∃ a : Fin m × Fin (D + 1) → PowerSeries ℤ,
      a = fun x ↦ PowerSeries.mk b ^ (x.1 : ℕ) *
      PowerSeries.mk (b' 0) ^ (x.2 : ℕ) * PowerSeries.mk (b' 1) ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin m × Fin (D + 1) → ℂ → ℂ, f = fun x q ↦ A q ^ (x.1 : ℕ) *
      B.eval q ^ (m - x.1) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Fin m × Fin (D + 1) → ℂ → ℂ, g = fun x q ↦ u q ^ (x.1 : ℕ) *
      U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2) := ⟨_, rfl⟩
  have hfg : ∀ x q, ‖q‖ ≤ r₀ → f x q = B.eval q ^ m * g x q := by
    intro x q hq
    have hi : (x.1 : ℕ) < m := x.1.is_lt
    simp only [hf, hg]
    by_cases h_step_hyp_25968 : B.eval q = 0
    · rw [h_step_hyp_25968, zero_pow (by omega), zero_pow (by omega)]
      simp
    · rw [hAB q hq h_step_hyp_25968, mul_pow]
      have deriv_coeff_nat_deg_le_lem_6 : B.eval q ^ m = B.eval q ^ (x.1 : ℕ) * B.eval q ^ (m - x.1) := by
        rw [← pow_add, Nat.add_sub_cancel' hi.le]
      rw [deriv_coeff_nat_deg_le_lem_6]
      ring
  have h_eventually_hyp_58 : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      val_fld_4958 i q (mem_ball_zero_iff.mp hq)
  have h_step_hyp_4180 : ∀ x, ComplexAnalyticNs20 ((a x).map (Int.castRingHom ℂ)) (g x) := fun x ↦ by
    have h := (((complex_analytic_prop_of_has_sum_lem_6 hb).pow (x.1 : ℕ)).mul
      ((complex_analytic_prop_of_has_sum_lem_6 (h_eventually_hyp_58 0)).pow (x.2 : ℕ))).mul
        ((complex_analytic_prop_of_has_sum_lem_6 (h_eventually_hyp_58 1)).pow (D - x.2))
    simpa only [ha, hg, map_mul, map_pow] using h
  obtain ⟨MatrixLinearNs540, val_fld_3706⟩ : ∃ MatrixLinearNs540 : PowerSeries ℂ, MatrixLinearNs540 = (B : PowerSeries ℂ) ^ m := ⟨_, rfl⟩
  have h_step_hyp_1058 : PowerSeries.constantCoeff MatrixLinearNs540 = 1 := by
    rw [val_fld_3706, map_pow, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hB0,
      one_pow]
  have h_step_hyp_11220 : Metric.closedBall (0 : ℂ) r₀ ∈ 𝓝 0 := Metric.closedBall_mem_nhds 0 (exp_pos _)
  have h_step_hyp_53750 : ∀ x, ComplexAnalyticNs20 (MatrixLinearNs540 * (a x).map (Int.castRingHom ℂ)) (f x) := fun x ↦ by
    rw [val_fld_3706]
    exact (((complex_analytic_prop_of_poly_lem B).pow m).mul (h_step_hyp_4180 x)).congr
      (eventually_of_mem h_step_hyp_11220 fun q hq ↦ (hfg x q (mem_closedBall_zero_iff.mp hq)).symm)
  have h_analytic_hyp_24 : ∀ i, AnalyticOnNhd ℂ (U i) (Metric.ball 0 1) := fun i ↦
    analytic_prop_of_has_sum_norm_lem 1 _ _ (val_fld_4958 i)
  have h_ne_zero_hyp_1272 : ∀ x, AnalyticOnNhd ℂ (f x) (Metric.closedBall 0 r) := fun x q hq ↦ by
    have hq' : ‖q‖ ≤ r := mem_closedBall_zero_iff.mp hq
    have h1 : q ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have h2 : q ∈ Metric.closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr (hq'.trans h_le_hyp_6816)
    rw [hf]
    exact ((((hA q h2).pow _).mul ((B.differentiable.analyticAt q).pow _)).mul
      ((h_analytic_hyp_24 0 q h1).pow _)).mul ((h_analytic_hyp_24 1 q h1).pow _)
  set h_eq_hyp_7058 := matrix_linear_exists_lem_1118 ^ m * MatrixLinearNs1958 ^ m * (C₁ / Y ^ 12) ^ D with h_step_hyp_43204
  have h_step_hyp_33500 : 1 ≤ C₁ / Y ^ 12 :=
    (one_le_div (pow_pos h_lt_hyp_2004 12)).mpr ((pow_le_one₀ h_lt_hyp_2004.le h_le_hyp_6406).trans h_le_hyp_10612)
  have h_le_hyp_8080 : 1 ≤ h_eq_hyp_7058 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hSA)
      (one_le_pow₀ hSB)) (one_le_pow₀ h_step_hyp_33500)
  have artin_galois_exists_lem_314 : ∀ x q, ‖q‖ ≤ r → ‖f x q‖ ≤ h_eq_hyp_7058 := by
    intro x q hq
    have polynomial_rings_eq_lem_1442 : ‖q‖ ≤ r₀ := hq.trans h_le_hyp_6816
    have hU : ∀ i, ‖U i q‖ ≤ C₁ / Y ^ 12 := fun i ↦
      (h_lt_hyp_20 i Y h_lt_hyp_2004 h_le_hyp_6406 q hq).trans (by gcongr; exact le_max_left _ _)
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have h1 : ‖A q‖ ^ (x.1 : ℕ) ≤ matrix_linear_exists_lem_1118 ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (h_step_hyp_146 q polynomial_rings_eq_lem_1442) _).trans
        (pow_le_pow_right₀ hSA x.1.is_lt.le)
    have h2 : ‖B.eval q‖ ^ (m - x.1) ≤ MatrixLinearNs1958 ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (hBS q polynomial_rings_eq_lem_1442) _).trans
        (pow_le_pow_right₀ hSB (Nat.sub_le _ _))
    have h3 : ‖U 0 q‖ ^ (x.2 : ℕ) ≤ (C₁ / Y ^ 12) ^ (x.2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 0) _
    have h4 : ‖U 1 q‖ ^ (D - x.2) ≤ (C₁ / Y ^ 12) ^ (D - x.2) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 1) _
    calc ‖f x q‖ = ‖A q‖ ^ (x.1 : ℕ) * ‖B.eval q‖ ^ (m - x.1) * ‖U 0 q‖ ^ (x.2 : ℕ) *
          ‖U 1 q‖ ^ (D - x.2) := by simp [hf, norm_pow]
      _ ≤ matrix_linear_exists_lem_1118 ^ m * MatrixLinearNs1958 ^ m * (C₁ / Y ^ 12) ^ (x.2 : ℕ) * (C₁ / Y ^ 12) ^ (D - x.2) := by
          gcongr
      _ = h_eq_hyp_7058 := by rw [h_step_hyp_43204, mul_assoc (matrix_linear_exists_lem_1118 ^ m * MatrixLinearNs1958 ^ m), ← pow_add, hk]
  set e₀ := m * (D + 1) / 2 with he₀
  set S := h_eq_hyp_7058 / r ^ e₀ with hS
  have h_le_hyp_948 : r ^ e₀ ≤ 1 := pow_le_one₀ h_finrank_lt_hyp_28.le hr1
  have hS1 : 1 ≤ S := by
    rw [hS, le_div_iff₀ (pow_pos h_finrank_lt_hyp_28 _)]
    nlinarith
  have h_step_hyp_40776 : ∀ x, ∀ j < e₀,
      ‖PowerSeries.coeff j (MatrixLinearNs540 * (a x).map (Int.castRingHom ℂ))‖ ≤ S := by
    intro x j hj
    refine (coeff_norm_le_of_analytic_has_sum_lem r h_eq_hyp_7058 h_finrank_lt_hyp_28 (f x) _ (h_ne_zero_hyp_1272 x) (artin_galois_exists_lem_314 x)
      (h_step_hyp_53750 x).has_sum_coeff_eq_of_has_prod_norm_lem j).trans ?_
    exact div_le_div_of_nonneg_left (by linarith) (pow_pos h_finrank_lt_hyp_28 _)
      (pow_le_pow_of_le_one h_finrank_lt_hyp_28.le hr1 hj.le)
  obtain ⟨c, hc0, hcb, h_exp_le_hyp_16⟩ := h_step_hyp_15638 (Fin m × Fin (D + 1)) e₀ S a MatrixLinearNs540 h_le_hyp_3900
    (by rw [hcard]; exact h_step_hyp_3524) hS1 h_step_hyp_1058 h_step_hyp_40776
  have hane : (∑ x, c x • a x) ≠ 0 := by
    rw [ha]
    exact complex_analytic_prop_of_has_sum_norm_lem h_mem_hyp_3946 U b' val_fld_4958 polynomial_rings_le_lem_644 h_le_hyp_8378 w u b hu hw hb m D γ hinj c hc0
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun q ↦ ∑ x, (c x : ℂ) * f x q := ⟨_, rfl⟩
  have h_step_hyp_45098 : ComplexAnalyticNs20 (MatrixLinearNs540 * (∑ x, c x • a x).map (Int.castRingHom ℂ)) F := by
    have h := ComplexAnalyticNs20.core_arithmetic_prop_lem_8 Finset.univ (fun x ↦ c x • (MatrixLinearNs540 * (a x).map (Int.castRingHom ℂ)))
      (fun x q ↦ (c x : ℂ) * f x q) fun x _ ↦ (h_step_hyp_53750 x).combinatorics_graph_prop_lem (c x)
    have heq : MatrixLinearNs540 * (∑ x, c x • a x).map (Int.castRingHom ℂ) =
        ∑ x, c x • (MatrixLinearNs540 * (a x).map (Int.castRingHom ℂ)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_zsmul, mul_smul_comm]
    rw [heq, hF]
    exact h
  have h_mem_hyp_488 : AnalyticOnNhd ℂ F (Metric.closedBall 0 r) := fun q hq ↦ by
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun x _ ↦ analyticAt_const.mul (h_ne_zero_hyp_1272 x q hq)
  obtain ⟨e, G, he, h_mem_hyp_530, h_ne_zero_hyp_1506, hFG⟩ := complex_analytic_prop_of_analytic_has_sum_lem r h_finrank_lt_hyp_28 F MatrixLinearNs540 _ e₀ h_mem_hyp_488 h_step_hyp_1058
    hane h_exp_le_hyp_16 h_step_hyp_45098.has_sum_coeff_eq_of_has_prod_norm_lem
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun q ↦ ∑ x, (c x : ℂ) * g x q := ⟨_, rfl⟩
  have h_step_hyp_39738 : ∀ q, ‖q‖ ≤ r₀ → F q = B.eval q ^ m * Φ q := by
    intro q hq
    simp only [hF, hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hfg x q hq]; ring
  have h_step_hyp_104 : ∀ τ : ℍ, Φ (Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ)) =
      ((M : ℂ) * τ + 1) ^ (12 * D) * Φ (Function.Periodic.qParam 1 τ) := by
    intro τ
    have hu' : u (Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ)) =
        u (Function.Periodic.qParam 1 τ) := by
      rw [← hw, ← hw]
      exact hinv τ
    have hU' : ∀ i, U i (Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ)) =
        ((M : ℂ) * τ + 1) ^ 12 * U i (Function.Periodic.qParam 1 τ) := fun i ↦ by
      rw [polynomial_rings_le_lem_644 i (matrixDetDef_74 M) τ, complex_analytic_eq_lem_504]
    simp only [hΦ, hg, hu', hU', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (x.2 : ℕ)) * j ^ (12 * (D - x.2)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have h_step_hyp_35594 : ∀ τ : ℍ, τ.im = Y → ‖Function.Periodic.qParam 1 τ‖ ≤ r₀ := fun τ hτ ↦ by
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, hτ, div_one]
    exact h_le_hyp_6816
  have h_step_hyp_21634 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ)‖ ≤ r₀ := fun τ hτ hx ↦ by
    have core_arithmetic_eq_of_has_deriv_lem := core_arithmetic_le_of_abs_lem_58 M hM τ (hτ ▸ hx)
    rw [hτ] at core_arithmetic_eq_of_has_deriv_lem
    have hle : 1 / (8 * (M : ℝ) ^ 2) ≤ (matrixDetDef_74 M • τ : ℍ).im :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans core_arithmetic_eq_of_has_deriv_lem
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one, hr₀]
    exact exp_le_exp.mpr (by nlinarith [pi_pos])
  set K := K₀ ^ m / ((M : ℝ) * Y) ^ (12 * D) with h_step_hyp_26958
  have hK1 : 1 ≤ K := by
    rw [h_step_hyp_26958, le_div_iff₀ (pow_pos h_lt_hyp_216 _), one_mul]
    exact (pow_le_one₀ h_lt_hyp_216.le h_le_hyp_12894).trans (one_le_pow₀ hK₀)
  have h_step_hyp_44144 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ))‖ := by
    intro τ hτ hx
    rw [← hFG, ← hFG, h_step_hyp_39738 _ (h_step_hyp_35594 τ hτ), h_step_hyp_39738 _ (h_step_hyp_21634 τ hτ hx), h_step_hyp_104 τ, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_pow, norm_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK τ hτ hx) m
    have h2 : ((M : ℝ) * Y) ^ (12 * D) ≤ ‖(M : ℂ) * τ + 1‖ ^ (12 * D) :=
      pow_le_pow_left₀ h_lt_hyp_216.le (hτ ▸ norm_le_lem_556 M τ) _
    have hX : 0 < ((M : ℝ) * Y) ^ (12 * D) := pow_pos h_lt_hyp_216 _
    calc ‖B.eval (Function.Periodic.qParam 1 τ)‖ ^ m * ‖Φ (Function.Periodic.qParam 1 τ)‖
        ≤ (K₀ * ‖B.eval (Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ))‖) ^ m *
            ‖Φ (Function.Periodic.qParam 1 τ)‖ := by gcongr
      _ = K * (‖B.eval (Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ))‖ ^ m *
            (((M : ℝ) * Y) ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          rw [h_step_hyp_26958, mul_pow, div_mul_eq_mul_div, eq_div_iff hX.ne']
          ring
      _ ≤ K * (‖B.eval (Function.Periodic.qParam 1 (matrixDetDef_74 M • τ : ℍ))‖ ^ m *
            (‖(M : ℂ) * τ + 1‖ ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          gcongr
  have h_lt_hyp_2038 : 0 < S := lt_of_lt_of_le one_pos hS1
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < m * (D + 1) := by positivity
  set SmoothHypersurfaces := ((m : ℝ) * (D + 1)) * (3 * ((m : ℝ) * (D + 1)) * S) * h_eq_hyp_7058 with h_mem_hyp_232
  have hbound : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖q ^ e * G q‖ ≤ SmoothHypersurfaces := by
    intro q hq
    rw [← hFG, hF]
    calc ‖∑ x, (c x : ℂ) * f x q‖ ≤ ∑ x, ‖(c x : ℂ) * f x q‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin m × Fin (D + 1), 3 * ((m : ℝ) * (D + 1)) * S * h_eq_hyp_7058 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_mul]
        have hcx : ‖(c x : ℂ)‖ ≤ 3 * ((m : ℝ) * (D + 1)) * S := by
          have h := hcb x
          rw [hcard] at h
          simpa [Complex.norm_intCast] using h
        exact mul_le_mul hcx (artin_galois_exists_lem_314 x q hq) (norm_nonneg _) (by positivity)
      _ = SmoothHypersurfaces := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, h_mem_hyp_232]
        push_cast
        ring
  have h_eq_hyp_9822 := h_step_hyp_57512 M e Y SmoothHypersurfaces K G hM h_lt_hyp_2004 h_le_hyp_11368 hK1 h_mem_hyp_530 h_ne_zero_hyp_1506 hbound h_step_hyp_44144
  have h_step_hyp_47926 : 0 ≤ 1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y := by
    have h4 : 4 * Y ≤ 1 / (M : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 : 2 * Y ^ 2 ≤ 2 * Y * (1 / 4) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_val_hyp_214 h_lt_hyp_2004.le) (by norm_num)
    linarith
  have matrix_linear_eq_zero_lem_1192 : (e₀ : ℝ) ≤ e := by exact_mod_cast he
  have hLHS : 2 * π * (e₀ : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) ≤
      2 * π * (e : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) := by
    gcongr
  have h_lt_hyp_712 : 0 < h_eq_hyp_7058 := lt_of_lt_of_le one_pos h_le_hyp_8080
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D + 1 := by positivity
  have h_card_le_hyp_258 : log ((m : ℝ) * (D + 1)) = log m + log (D + 1) := Real.log_mul hm0.ne' hD0.ne'
  have h_step_hyp_19060 : log h_eq_hyp_7058 = log (matrix_linear_exists_lem_1118 ^ m * MatrixLinearNs1958 ^ m) + D * log (C₁ / Y ^ 12) := by
    rw [h_step_hyp_43204, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_log_hyp_372 : log S = log h_eq_hyp_7058 + e₀ * (2 * π * Y) := by
    rw [hS, Real.log_div h_lt_hyp_712.ne' (pow_pos h_finrank_lt_hyp_28 _).ne', Real.log_pow, hr, Real.log_exp]
    ring
  have h_step_hyp_27276 : log SmoothHypersurfaces = log 3 + 2 * (log m + log (D + 1)) + 2 * log (matrix_linear_exists_lem_1118 ^ m * MatrixLinearNs1958 ^ m) +
      2 * (D * log (C₁ / Y ^ 12)) + e₀ * (2 * π * Y) := by
    rw [h_mem_hyp_232, Real.log_mul (by positivity) h_lt_hyp_712.ne', Real.log_mul core_arithmetic_le_lem_1142.ne' (by positivity),
      Real.log_mul (by positivity) h_lt_hyp_2038.ne', Real.log_mul (by norm_num) core_arithmetic_le_lem_1142.ne', h_card_le_hyp_258, h_log_hyp_372,
      h_step_hyp_19060]
    ring
  have h_log_hyp_524 : log K = m * log K₀ + 12 * D * log (1 / (M * Y)) := by
    rw [h_step_hyp_26958, Real.log_div (by positivity) (pow_pos h_lt_hyp_216 _).ne', Real.log_pow, Real.log_pow,
      one_div, Real.log_inv]
    push_cast
    ring
  rw [h_step_hyp_27276, h_log_hyp_524] at h_eq_hyp_9822
  linarith

end ComplexAnalyticNs124

theorem complex_analytic_eq_lem_316 : ComplexAnalyticNs124 := by
  intro h_step_hyp_57512 h_step_hyp_15638 hLP h_le_hyp_1434 h_mem_hyp_3946
  obtain ⟨C, U, b', val_fld_4958, polynomial_rings_le_lem_644, h_lt_hyp_20, h_le_hyp_8378⟩ := hLP
  obtain ⟨C', hC'⟩ := core_arithmetic_le_lem_5180 (max C 1)
  refine ⟨C', fun M w hM hw hinv m γ hinj ↦ ?_⟩
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have h_le_hyp_11368 : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h_le_hyp_13354 : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log (max C 1 / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le h_le_hyp_11368).trans (le_max_right _ _)))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h_le_hyp_13354)
    refine hC' M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact ComplexAnalyticNs124.analytic_prop_of_has_sum_norm_lem ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have h_le_hyp_2440 : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := h_le_hyp_1434 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 h_le_hyp_2440
  obtain ⟨Y, h_mem_hyp_2608, h_le_hyp_11368, h_step_hyp_56102⟩ := core_arithmetic_ne_zero_of_poly_lem_2 M hM B hB0
  have h_lt_hyp_2004 : 0 < Y := lt_of_lt_of_le (by positivity) h_mem_hyp_2608
  obtain ⟨K₀, hK₀, hK⟩ := norm_abs_le_of_poly_lem M hM Y h_lt_hyp_2004 B
    fun τ hτ ↦ (h_step_hyp_56102 τ hτ).2
  obtain ⟨matrix_linear_exists_lem_1118, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨MatrixLinearNs1958, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine hC' M m Y (log 3 + 2 * log m + 2 * log (max matrix_linear_exists_lem_1118 1 ^ m * max MatrixLinearNs1958 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM h_mem_hyp_2608 h_le_hyp_11368 fun D hD ↦ ?_
  exact ComplexAnalyticNs124.complex_analytic_prop_of_has_sum_norm_lem_2 h_step_hyp_57512 h_step_hyp_15638 h_mem_hyp_3946 C U b' val_fld_4958 polynomial_rings_le_lem_644 h_lt_hyp_20 h_le_hyp_8378 M hM w u b hu hwu hb
    hinv m hm γ hinj B A hB0 hA hAB Y h_mem_hyp_2608 h_le_hyp_11368 K₀ hK₀ hK (max matrix_linear_exists_lem_1118 1) (max MatrixLinearNs1958 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD

end Corollaries
