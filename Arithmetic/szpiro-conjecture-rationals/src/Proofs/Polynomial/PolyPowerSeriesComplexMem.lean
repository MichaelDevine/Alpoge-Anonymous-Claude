module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7
public import Proofs.Polynomial.PolyPowerSeriesComplex2
public import Proofs.Norm.ComplexNormEq2
public import Proofs.Polynomial.PolyComplexEvalEq
public import Proofs.Polynomial.PolyComplexContinuousLe
public import Proofs.PowerSeries.PowerSeriesComplexDerivLe2
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic4
public import Proofs.Topology.ComplexEventuallyFilterNeZero
public import Proofs.General.LogLe31

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

namespace AuxNs4400

theorem mem_of_complex_lem_115 {s : Set ℂ} (hs : s.Countable) :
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
    have aux_sym_8919 : τ.re = τ'.re + n := by simpa using congrArg Complex.re hτ
    have aux_sym_1930 : n = 0 := by
      have h3 := h.2
      rw [aux_sym_8919, Int.floor_add_intCast] at h3
      omega
    ext
    simp [hτ, aux_sym_1930]
  refine ((hs.prod (Set.countable_univ : (Set.univ : Set ℤ).Countable)).preimage_of_injOn
    (hinj.mono (Set.subset_univ _))).mono fun τ hτ ↦ ?_
  exact ⟨hτ, trivial⟩

theorem power_series_complex_of_eventually_lem {β : ℕ → ℤ} {f : ℂ → ℂ}
    (h : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (β n : ℂ) * q ^ n) (f q)) :
    AuxNs983 ((PowerSeries.mk β).map (Int.castRingHom ℂ)) f :=
  of_power_series_complex_lem_3 (by filter_upwards [h] with q hq; simpa using hq)

theorem power_series_sum_ne_zero_of_complex_lem (h_step_50880 : AuxNs579) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (aux_sym_8118 : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (aux_sym_3777 : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (h_step_29993 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ) (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (m D : ℕ) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (c : Fin m × Fin (D + 1) → ℤ) (hc : c ≠ 0) :
    ∑ x, c x • (PowerSeries.mk b ^ (x.1 : ℕ) * PowerSeries.mk (b' 0) ^ (x.2 : ℕ) *
      PowerSeries.mk (b' 1) ^ (D - x.2)) ≠ 0 := by
  intro aux_sym_6647
  have h_step_11143 : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      aux_sym_8118 i q (mem_ball_zero_iff.mp hq)
  set Φ : ℂ → ℂ := fun q ↦ ∑ x : Fin m × Fin (D + 1),
    (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)) with hΦ
  have h_step_32926 : AuxNs983 0 Φ := by
    have h := AuxNs983.aux_sym_39 Finset.univ
      (fun x ↦ c x • ((PowerSeries.mk b).map (Int.castRingHom ℂ) ^ (x.1 : ℕ) *
        (PowerSeries.mk (b' 0)).map (Int.castRingHom ℂ) ^ (x.2 : ℕ) *
          (PowerSeries.mk (b' 1)).map (Int.castRingHom ℂ) ^ (D - x.2)))
      (fun x q ↦ (c x : ℂ) * (u q ^ (x.1 : ℕ) * U 0 q ^ (x.2 : ℕ) * U 1 q ^ (D - x.2)))
      fun x _ ↦
      ((((power_series_complex_of_eventually_lem hb).pow (x.1 : ℕ)).mul
        ((power_series_complex_of_eventually_lem (h_step_11143 0)).pow (x.2 : ℕ))).mul
          ((power_series_complex_of_eventually_lem (h_step_11143 1)).pow (D - x.2))).aux_sym_128 (c x)
    have h0 := congrArg (PowerSeries.map (Int.castRingHom ℂ)) aux_sym_6647
    simp only [map_sum, map_zsmul, map_mul, map_pow, map_zero] at h0
    rw [h0] at h
    exact h
  have h_step_12148 : MeromorphicOn Φ (Metric.ball 0 1) := by
    have h_step_14736 : ∀ i, MeromorphicOn (U i) (Metric.ball 0 1) := fun i ↦
      (complex_dist_of_norm_lem_2 1 _ _ (aux_sym_8118 i)).meromorphicOn
    intro q hq
    exact MeromorphicAt.fun_sum fun x _ ↦ (MeromorphicAt.const _ q).mul
      ((((hu q hq).pow _).mul ((h_step_14736 0 q hq).pow _)).mul ((h_step_14736 1 q hq).pow _))
  have aux_sym_5944 := complex_norm_ne_zero_of_eventually_lem_2 Φ h_step_12148
    (h_step_32926.eventually_nhds_eq_zero_lem.filter_mono nhdsWithin_le_nhds)
  set P : Fin m → ℍ → ℂ := fun i τ ↦ ∑ k : Fin (D + 1), (c (i, k) : ℂ) *
    U 0 (Function.Periodic.qParam 1 τ) ^ (k : ℕ) * U 1 (Function.Periodic.qParam 1 τ) ^ (D - k)
    with hP
  have h_step_37768 : ∀ i, ∀ (σ : SL(2, ℤ)) (τ : ℍ), P i (σ • τ) =
      ((σ 1 0 : ℤ) * (τ : ℂ) + (σ 1 1 : ℤ)) ^ (12 * D) * P i τ := by
    intro i σ τ
    simp only [hP, aux_sym_3777, Finset.mul_sum]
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
  have h_step_32633 := h_step_50880 w m (12 * D) γ P h_step_37768 hinj ((mem_of_complex_lem_115 aux_sym_5944).mono hsub)
  obtain ⟨⟨i₀, k₀⟩, hx⟩ := Function.ne_iff.mp hc
  have hc' : (fun k : Fin (D + 1) ↦ (c (i₀, k) : ℂ)) ≠ 0 := fun h ↦
    hx (by simpa using congrFun h k₀)
  refine h_step_32633 ((mem_of_complex_lem_115 (h_step_29993 D _ hc')).mono fun τ hτ ↦ ?_)
  exact ⟨Function.Periodic.norm_qParam_lt_one zero_lt_one (by simpa using τ.im_pos), hτ i₀⟩


theorem complex_lem_189 (M : ℕ) (τ : ℍ) :
    (((aux_sym_9510 M) 1 0 : ℤ) : ℂ) * (τ : ℂ) + (((aux_sym_9510 M) 1 1 : ℤ) : ℂ) =
      (M : ℂ) * τ + 1 := by
  simp [aux_sym_9510]

theorem log_le_of_poly_complex_lem (h_step_50900 : AuxNs1130) (h_step_13802 : AuxNs6108)
    (h_step_50880 : AuxNs579) (C : ℝ) (U : Fin 2 → ℂ → ℂ) (b' : Fin 2 → ℕ → ℤ)
    (aux_sym_8118 : ∀ i, ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q))
    (aux_sym_3777 : ∀ i, ∀ (γ : SL(2, ℤ)) (τ : ℍ), U i (Function.Periodic.qParam 1 (γ • τ : ℍ)) =
      ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ 12 * U i (Function.Periodic.qParam 1 τ))
    (h_step_832 : ∀ i, ∀ Y : ℝ, 0 < Y → Y ≤ 1 → ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖U i q‖ ≤ C / Y ^ 12)
    (h_step_29993 : ∀ (D : ℕ) (c : Fin (D + 1) → ℂ), c ≠ 0 →
      {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * U 0 q ^ (k : ℕ) * U 1 q ^ (D - k) = 0}.Countable)
    (M : ℕ) (hM : 1 ≤ M) (w : ℍ → ℂ) (u : ℂ → ℂ) (b : ℕ → ℤ)
    (hu : MeromorphicOn u (Metric.ball 0 1))
    (hw : ∀ τ : ℍ, w τ = u (Function.Periodic.qParam 1 τ))
    (hb : ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b n : ℂ) * q ^ n) (u q))
    (hinv : ∀ τ : ℍ, w (aux_sym_9510 M • τ) = w τ) (m : ℕ) (hm : 1 ≤ m) (γ : Fin m → SL(2, ℤ))
    (hinj : ¬ {τ : ℍ | Function.Injective fun i ↦ w (γ i • τ)}.Countable)
    (B : Polynomial ℂ) (A : ℂ → ℂ) (hB0 : B.eval 0 = 1)
    (hA : AnalyticOnNhd ℂ A (Metric.closedBall 0 (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))))))
    (hAB : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → B.eval q ≠ 0 →
      A q = B.eval q * u q)
    (Y : ℝ) (h_step_33655 : 1 / (8 * (M : ℝ) ^ 2) ≤ Y) (h_step_40752 : Y ≤ 1 / (4 * (M : ℝ) ^ 2))
    (K₀ : ℝ) (hK₀ : 1 ≤ K₀) (hK : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖B.eval (Function.Periodic.qParam 1 τ)‖ ≤
        K₀ * ‖B.eval (Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ))‖)
    (aux_sym_8085 aux_sym_7659 : ℝ) (hSA : 1 ≤ aux_sym_8085) (hSB : 1 ≤ aux_sym_7659)
    (h_step_109 : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖A q‖ ≤ aux_sym_8085)
    (hBS : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) → ‖B.eval q‖ ≤ aux_sym_7659)
    (D : ℕ) (hD : 1 ≤ D) :
    2 * π * (((m * (D + 1)) / 2 : ℕ) : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - 2 * Y) ≤
      (log 3 + 2 * log m + 2 * log (aux_sym_8085 ^ m * aux_sym_7659 ^ m) + 2 * Y * (m * log K₀)) +
        D * (2 * log (max C 1 / Y ^ 12) + 24 * Y * log (1 / (M * Y))) + 2 * log (D + 1) := by
  set C₁ := max C 1 with hC₁
  have h_step_37859 : 1 ≤ C₁ := le_max_right _ _
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
  have h_step_48149 : 0 < Y := lt_of_lt_of_le (by positivity) h_step_33655
  have h_step_45740 : 4 * (M : ℝ) ^ 2 * Y ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at h_step_40752
    linarith
  have h_step_38062 : Y ≤ 1 / 4 := by nlinarith
  have h_step_23020 : Y ≤ 1 := by linarith
  have h_step_5604 : 0 < (M : ℝ) * Y := by positivity
  have h_step_46367 : (M : ℝ) * Y ≤ 1 := by nlinarith
  set r₀ := exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) with hr₀
  set r := exp (-2 * π * Y) with hr
  have h_step_54435 : 0 < r := exp_pos _
  have h_step_24517 : r ≤ r₀ := exp_le_exp.mpr (by nlinarith [pi_pos])
  have h_step_8946 : r₀ < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc r₀ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  have hr1 : r ≤ 1 := h_step_24517.trans h_step_8946.le
  have h_step_14258 : 1 ≤ m * (D + 1) / 2 := (Nat.le_div_iff_mul_le two_pos).mpr (by nlinarith)
  have h_step_3098 : 2 * (m * (D + 1) / 2) ≤ m * (D + 1) := Nat.mul_div_le _ 2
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
    by_cases h_step_22959 : B.eval q = 0
    · rw [h_step_22959, zero_pow (by omega), zero_pow (by omega)]
      simp
    · rw [hAB q hq h_step_22959, mul_pow]
      have aux_sym_5406 : B.eval q ^ m = B.eval q ^ (x.1 : ℕ) * B.eval q ^ (m - x.1) := by
        rw [← pow_add, Nat.add_sub_cancel' hi.le]
      rw [aux_sym_5406]
      ring
  have h_step_11143 : ∀ i, ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ ↦ (b' i n : ℂ) * q ^ n) (U i q) :=
    fun i ↦ eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun q hq ↦
      aux_sym_8118 i q (mem_ball_zero_iff.mp hq)
  have h_step_3674 : ∀ x, AuxNs983 ((a x).map (Int.castRingHom ℂ)) (g x) := fun x ↦ by
    have h := (((power_series_complex_of_eventually_lem hb).pow (x.1 : ℕ)).mul
      ((power_series_complex_of_eventually_lem (h_step_11143 0)).pow (x.2 : ℕ))).mul
        ((power_series_complex_of_eventually_lem (h_step_11143 1)).pow (D - x.2))
    simpa only [ha, hg, map_mul, map_pow] using h
  obtain ⟨aux_sym_1872, aux_sym_6184⟩ : ∃ aux_sym_1872 : PowerSeries ℂ, aux_sym_1872 = (B : PowerSeries ℂ) ^ m := ⟨_, rfl⟩
  have h_step_876 : PowerSeries.constantCoeff aux_sym_1872 = 1 := by
    rw [aux_sym_6184, map_pow, Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, hB0,
      one_pow]
  have h_step_9854 : Metric.closedBall (0 : ℂ) r₀ ∈ 𝓝 0 := Metric.closedBall_mem_nhds 0 (exp_pos _)
  have h_step_47571 : ∀ x, AuxNs983 (aux_sym_1872 * (a x).map (Int.castRingHom ℂ)) (f x) := fun x ↦ by
    rw [aux_sym_6184]
    exact (((power_series_complex_of_poly_lem B).pow m).mul (h_step_3674 x)).congr
      (eventually_of_mem h_step_9854 fun q hq ↦ (hfg x q (mem_closedBall_zero_iff.mp hq)).symm)
  have h_step_37350 : ∀ i, AnalyticOnNhd ℂ (U i) (Metric.ball 0 1) := fun i ↦
    complex_dist_of_norm_lem_2 1 _ _ (aux_sym_8118 i)
  have h_step_35405 : ∀ x, AnalyticOnNhd ℂ (f x) (Metric.closedBall 0 r) := fun x q hq ↦ by
    have hq' : ‖q‖ ≤ r := mem_closedBall_zero_iff.mp hq
    have h1 : q ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have h2 : q ∈ Metric.closedBall (0 : ℂ) r₀ := mem_closedBall_zero_iff.mpr (hq'.trans h_step_24517)
    rw [hf]
    exact ((((hA q h2).pow _).mul ((B.differentiable.analyticAt q).pow _)).mul
      ((h_step_37350 0 q h1).pow _)).mul ((h_step_37350 1 q h1).pow _)
  set h_step_40585 := aux_sym_8085 ^ m * aux_sym_7659 ^ m * (C₁ / Y ^ 12) ^ D with h_step_38150
  have h_step_29497 : 1 ≤ C₁ / Y ^ 12 :=
    (one_le_div (pow_pos h_step_48149 12)).mpr ((pow_le_one₀ h_step_48149.le h_step_23020).trans h_step_37859)
  have h_step_28981 : 1 ≤ h_step_40585 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hSA)
      (one_le_pow₀ hSB)) (one_le_pow₀ h_step_29497)
  have aux_sym_3593 : ∀ x q, ‖q‖ ≤ r → ‖f x q‖ ≤ h_step_40585 := by
    intro x q hq
    have aux_sym_2439 : ‖q‖ ≤ r₀ := hq.trans h_step_24517
    have hU : ∀ i, ‖U i q‖ ≤ C₁ / Y ^ 12 := fun i ↦
      (h_step_832 i Y h_step_48149 h_step_23020 q hq).trans (by gcongr; exact le_max_left _ _)
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have h1 : ‖A q‖ ^ (x.1 : ℕ) ≤ aux_sym_8085 ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (h_step_109 q aux_sym_2439) _).trans
        (pow_le_pow_right₀ hSA x.1.is_lt.le)
    have h2 : ‖B.eval q‖ ^ (m - x.1) ≤ aux_sym_7659 ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) (hBS q aux_sym_2439) _).trans
        (pow_le_pow_right₀ hSB (Nat.sub_le _ _))
    have h3 : ‖U 0 q‖ ^ (x.2 : ℕ) ≤ (C₁ / Y ^ 12) ^ (x.2 : ℕ) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 0) _
    have h4 : ‖U 1 q‖ ^ (D - x.2) ≤ (C₁ / Y ^ 12) ^ (D - x.2) :=
      pow_le_pow_left₀ (norm_nonneg _) (hU 1) _
    calc ‖f x q‖ = ‖A q‖ ^ (x.1 : ℕ) * ‖B.eval q‖ ^ (m - x.1) * ‖U 0 q‖ ^ (x.2 : ℕ) *
          ‖U 1 q‖ ^ (D - x.2) := by simp [hf, norm_pow]
      _ ≤ aux_sym_8085 ^ m * aux_sym_7659 ^ m * (C₁ / Y ^ 12) ^ (x.2 : ℕ) * (C₁ / Y ^ 12) ^ (D - x.2) := by
          gcongr
      _ = h_step_40585 := by rw [h_step_38150, mul_assoc (aux_sym_8085 ^ m * aux_sym_7659 ^ m), ← pow_add, hk]
  set e₀ := m * (D + 1) / 2 with he₀
  set S := h_step_40585 / r ^ e₀ with hS
  have h_step_3382 : r ^ e₀ ≤ 1 := pow_le_one₀ h_step_54435.le hr1
  have hS1 : 1 ≤ S := by
    rw [hS, le_div_iff₀ (pow_pos h_step_54435 _)]
    nlinarith
  have h_step_36023 : ∀ x, ∀ j < e₀,
      ‖PowerSeries.coeff j (aux_sym_1872 * (a x).map (Int.castRingHom ℂ))‖ ≤ S := by
    intro x j hj
    refine (power_series_norm_le_of_complex_lem r h_step_40585 h_step_54435 (f x) _ (h_step_35405 x) (aux_sym_3593 x)
      (h_step_47571 x).aux_sym_132 j).trans ?_
    exact div_le_div_of_nonneg_left (by linarith) (pow_pos h_step_54435 _)
      (pow_le_pow_of_le_one h_step_54435.le hr1 hj.le)
  obtain ⟨c, hc0, hcb, h_step_8070⟩ := h_step_13802 (Fin m × Fin (D + 1)) e₀ S a aux_sym_1872 h_step_14258
    (by rw [hcard]; exact h_step_3098) hS1 h_step_876 h_step_36023
  have hane : (∑ x, c x • a x) ≠ 0 := by
    rw [ha]
    exact power_series_sum_ne_zero_of_complex_lem h_step_50880 U b' aux_sym_8118 aux_sym_3777 h_step_29993 w u b hu hw hb m D γ hinj c hc0
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun q ↦ ∑ x, (c x : ℂ) * f x q := ⟨_, rfl⟩
  have h_step_39822 : AuxNs983 (aux_sym_1872 * (∑ x, c x • a x).map (Int.castRingHom ℂ)) F := by
    have h := AuxNs983.aux_sym_39 Finset.univ (fun x ↦ c x • (aux_sym_1872 * (a x).map (Int.castRingHom ℂ)))
      (fun x q ↦ (c x : ℂ) * f x q) fun x _ ↦ (h_step_47571 x).aux_sym_128 (c x)
    have heq : aux_sym_1872 * (∑ x, c x • a x).map (Int.castRingHom ℂ) =
        ∑ x, c x • (aux_sym_1872 * (a x).map (Int.castRingHom ℂ)) := by
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [map_zsmul, mul_smul_comm]
    rw [heq, hF]
    exact h
  have h_step_5792 : AnalyticOnNhd ℂ F (Metric.closedBall 0 r) := fun q hq ↦ by
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun x _ ↦ analyticAt_const.mul (h_step_35405 x q hq)
  obtain ⟨e, G, he, h_step_6545, h_step_41509, hFG⟩ := complex_dist_le_of_power_series_lem r h_step_54435 F aux_sym_1872 _ e₀ h_step_5792 h_step_876
    hane h_step_8070 h_step_39822.aux_sym_132
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun q ↦ ∑ x, (c x : ℂ) * g x q := ⟨_, rfl⟩
  have h_step_35088 : ∀ q, ‖q‖ ≤ r₀ → F q = B.eval q ^ m * Φ q := by
    intro q hq
    simp only [hF, hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hfg x q hq]; ring
  have h_step_76 : ∀ τ : ℍ, Φ (Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ)) =
      ((M : ℂ) * τ + 1) ^ (12 * D) * Φ (Function.Periodic.qParam 1 τ) := by
    intro τ
    have hu' : u (Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ)) =
        u (Function.Periodic.qParam 1 τ) := by
      rw [← hw, ← hw]
      exact hinv τ
    have hU' : ∀ i, U i (Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ)) =
        ((M : ℂ) * τ + 1) ^ 12 * U i (Function.Periodic.qParam 1 τ) := fun i ↦ by
      rw [aux_sym_3777 i (aux_sym_9510 M) τ, complex_lem_189]
    simp only [hΦ, hg, hu', hU', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hk : (x.2 : ℕ) + (D - x.2) = D := Nat.add_sub_cancel' (Nat.lt_succ_iff.mp x.2.is_lt)
    have hj : ∀ j : ℂ, j ^ (12 * D) = j ^ (12 * (x.2 : ℕ)) * j ^ (12 * (D - x.2)) := fun j ↦ by
      rw [← pow_add, ← mul_add, hk]
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hj]
    ring
  have h_step_31389 : ∀ τ : ℍ, τ.im = Y → ‖Function.Periodic.qParam 1 τ‖ ≤ r₀ := fun τ hτ ↦ by
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, hτ, div_one]
    exact h_step_24517
  have h_step_19141 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ)‖ ≤ r₀ := fun τ hτ hx ↦ by
    have aux_sym_6739 := aux_le_lem_9262 M hM τ (hτ ▸ hx)
    rw [hτ] at aux_sym_6739
    have hle : 1 / (8 * (M : ℝ) ^ 2) ≤ (aux_sym_9510 M • τ : ℍ).im :=
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)).trans aux_sym_6739
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im, div_one, hr₀]
    exact exp_le_exp.mpr (by nlinarith [pi_pos])
  set K := K₀ ^ m / ((M : ℝ) * Y) ^ (12 * D) with h_step_23840
  have hK1 : 1 ≤ K := by
    rw [h_step_23840, le_div_iff₀ (pow_pos h_step_5604 _), one_mul]
    exact (pow_le_one₀ h_step_5604.le h_step_46367).trans (one_le_pow₀ hK₀)
  have h_step_38998 : ∀ τ : ℍ, τ.im = Y → |(M : ℝ) * τ.re + 1| ≤ M * Y →
      ‖Function.Periodic.qParam 1 τ ^ e * G (Function.Periodic.qParam 1 τ)‖ ≤
        K * ‖Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ) ^ e *
          G (Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ))‖ := by
    intro τ hτ hx
    rw [← hFG, ← hFG, h_step_35088 _ (h_step_31389 τ hτ), h_step_35088 _ (h_step_19141 τ hτ hx), h_step_76 τ, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_pow, norm_pow]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK τ hτ hx) m
    have h2 : ((M : ℝ) * Y) ^ (12 * D) ≤ ‖(M : ℂ) * τ + 1‖ ^ (12 * D) :=
      pow_le_pow_left₀ h_step_5604.le (hτ ▸ complex_norm_le_lem_70 M τ) _
    have hX : 0 < ((M : ℝ) * Y) ^ (12 * D) := pow_pos h_step_5604 _
    calc ‖B.eval (Function.Periodic.qParam 1 τ)‖ ^ m * ‖Φ (Function.Periodic.qParam 1 τ)‖
        ≤ (K₀ * ‖B.eval (Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ))‖) ^ m *
            ‖Φ (Function.Periodic.qParam 1 τ)‖ := by gcongr
      _ = K * (‖B.eval (Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ))‖ ^ m *
            (((M : ℝ) * Y) ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          rw [h_step_23840, mul_pow, div_mul_eq_mul_div, eq_div_iff hX.ne']
          ring
      _ ≤ K * (‖B.eval (Function.Periodic.qParam 1 (aux_sym_9510 M • τ : ℍ))‖ ^ m *
            (‖(M : ℂ) * τ + 1‖ ^ (12 * D) * ‖Φ (Function.Periodic.qParam 1 τ)‖)) := by
          gcongr
  have h_step_49122 : 0 < S := lt_of_lt_of_le one_pos hS1
  have aux_sym_1930 : (0 : ℝ) < m * (D + 1) := by positivity
  set aux_sym_4033 := ((m : ℝ) * (D + 1)) * (3 * ((m : ℝ) * (D + 1)) * S) * h_step_40585 with h_step_2522
  have hbound : ∀ q : ℂ, ‖q‖ ≤ exp (-2 * π * Y) → ‖q ^ e * G q‖ ≤ aux_sym_4033 := by
    intro q hq
    rw [← hFG, hF]
    calc ‖∑ x, (c x : ℂ) * f x q‖ ≤ ∑ x, ‖(c x : ℂ) * f x q‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Fin m × Fin (D + 1), 3 * ((m : ℝ) * (D + 1)) * S * h_step_40585 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [norm_mul]
        have hcx : ‖(c x : ℂ)‖ ≤ 3 * ((m : ℝ) * (D + 1)) * S := by
          have h := hcb x
          rw [hcard] at h
          simpa [Complex.norm_intCast] using h
        exact mul_le_mul hcx (aux_sym_3593 x q hq) (norm_nonneg _) (by positivity)
      _ = aux_sym_4033 := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, h_step_2522]
        push_cast
        ring
  have h_step_56058 := h_step_50900 M e Y aux_sym_4033 K G hM h_step_48149 h_step_40752 hK1 h_step_6545 h_step_41509 hbound h_step_38998
  have h_step_42392 : 0 ≤ 1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y := by
    have h4 : 4 * Y ≤ 1 / (M : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h5 : 2 * Y ^ 2 ≤ 2 * Y * (1 / 4) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_38062 h_step_48149.le) (by norm_num)
    linarith
  have aux_sym_7719 : (e₀ : ℝ) ≤ e := by exact_mod_cast he
  have hLHS : 2 * π * (e₀ : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) ≤
      2 * π * (e : ℝ) * (1 / (M : ℝ) ^ 2 - 2 * Y ^ 2 - Y) := by
    gcongr
  have h_step_18176 : 0 < h_step_40585 := lt_of_lt_of_le one_pos h_step_28981
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hD0 : (0 : ℝ) < D + 1 := by positivity
  have h_step_31351 : log ((m : ℝ) * (D + 1)) = log m + log (D + 1) := Real.log_mul hm0.ne' hD0.ne'
  have h_step_16862 : log h_step_40585 = log (aux_sym_8085 ^ m * aux_sym_7659 ^ m) + D * log (C₁ / Y ^ 12) := by
    rw [h_step_38150, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h_step_39578 : log S = log h_step_40585 + e₀ * (2 * π * Y) := by
    rw [hS, Real.log_div h_step_18176.ne' (pow_pos h_step_54435 _).ne', Real.log_pow, hr, Real.log_exp]
    ring
  have h_step_24129 : log aux_sym_4033 = log 3 + 2 * (log m + log (D + 1)) + 2 * log (aux_sym_8085 ^ m * aux_sym_7659 ^ m) +
      2 * (D * log (C₁ / Y ^ 12)) + e₀ * (2 * π * Y) := by
    rw [h_step_2522, Real.log_mul (by positivity) h_step_18176.ne', Real.log_mul aux_sym_1930.ne' (by positivity),
      Real.log_mul (by positivity) h_step_49122.ne', Real.log_mul (by norm_num) aux_sym_1930.ne', h_step_31351, h_step_39578,
      h_step_16862]
    ring
  have h_step_51460 : log K = m * log K₀ + 12 * D * log (1 / (M * Y)) := by
    rw [h_step_23840, Real.log_div (by positivity) (pow_pos h_step_5604 _).ne', Real.log_pow, Real.log_pow,
      one_div, Real.log_inv]
    push_cast
    ring
  rw [h_step_24129, h_step_51460] at h_step_56058
  linarith

end AuxNs4400

theorem aux_lem_10098 : AuxNs4400 := by
  intro h_step_50900 h_step_13802 hLP h_step_5293 h_step_50880
  obtain ⟨C, U, b', aux_sym_8118, aux_sym_3777, h_step_832, h_step_29993⟩ := hLP
  obtain ⟨C', hC'⟩ := log_le_lem_669 (max C 1)
  refine ⟨C', fun M w hM hw hinv m γ hinj ↦ ?_⟩
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases Nat.eq_zero_or_pos m with rfl | hm
  ·
    have hY : 0 < 1 / (4 * (M : ℝ) ^ 2) := by positivity
    have h_step_40752 : 1 / (4 * (M : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    have h_step_48145 : (M : ℝ) * (1 / (4 * (M : ℝ) ^ 2)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      nlinarith
    have h1 : 0 ≤ log (max C 1 / (1 / (4 * (M : ℝ) ^ 2)) ^ 12) :=
      Real.log_nonneg ((one_le_div (pow_pos hY 12)).mpr
        ((pow_le_one₀ hY.le h_step_40752).trans (le_max_right _ _)))
    have h2 : 0 ≤ log (1 / (M * (1 / (4 * (M : ℝ) ^ 2)))) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr h_step_48145)
    refine hC' M 0 (1 / (4 * (M : ℝ) ^ 2)) 0 0 hM
      (one_div_le_one_div_of_le (by positivity) (by nlinarith)) le_rfl fun D _ ↦ ?_
    simp only [zero_mul, Nat.zero_div, Nat.cast_zero, mul_zero, zero_add, add_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg zero_le_two h1) (mul_nonneg (by positivity) h2))
  have hu0 : AnalyticAt ℂ u 0 := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
    exact AuxNs4400.complex_dist_of_norm_lem_2 ε _ u (fun q hq ↦ hball (by simpa using hq)) 0
      (Metric.mem_ball_self hε)
  have h_step_8946 : exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2))) < 1 := by
    have : 0 < 1 / (8 * (M : ℝ) ^ 2) := by positivity
    calc _ < exp 0 := exp_lt_exp.mpr (by nlinarith [pi_pos])
      _ = 1 := exp_zero
  obtain ⟨B, A, hB0, hA, hAB⟩ := h_step_5293 u (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))) hu hu0 h_step_8946
  obtain ⟨Y, h_step_33655, h_step_40752, h_step_49671⟩ := eval_ne_zero_of_poly_complex_lem M hM B hB0
  have h_step_48149 : 0 < Y := lt_of_lt_of_le (by positivity) h_step_33655
  obtain ⟨K₀, hK₀, hK⟩ := norm_eval_le_of_poly_lem_2 M hM Y h_step_48149 B
    fun τ hτ ↦ (h_step_49671 τ hτ).2
  obtain ⟨aux_sym_8085, hSA⟩ :=
    (isCompact_closedBall (0 : ℂ) _).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨aux_sym_7659, hSB⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℂ) (exp (-2 * π * (1 / (8 * (M : ℝ) ^ 2)))))
    B.differentiable.continuous.continuousOn
  refine hC' M m Y (log 3 + 2 * log m + 2 * log (max aux_sym_8085 1 ^ m * max aux_sym_7659 1 ^ m) +
    2 * Y * (m * log K₀)) 2 hM h_step_33655 h_step_40752 fun D hD ↦ ?_
  exact AuxNs4400.log_le_of_poly_complex_lem h_step_50900 h_step_13802 h_step_50880 C U b' aux_sym_8118 aux_sym_3777 h_step_832 h_step_29993 M hM w u b hu hwu hb
    hinv m hm γ hinj B A hB0 hA hAB Y h_step_33655 h_step_40752 K₀ hK₀ hK (max aux_sym_8085 1) (max aux_sym_7659 1)
    (le_max_right _ _) (le_max_right _ _)
    (fun q hq ↦ (hSA q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _))
    (fun q hq ↦ (hSB q (mem_closedBall_zero_iff.mpr hq)).trans (le_max_left _ _)) D hD

end AuxNs3019
