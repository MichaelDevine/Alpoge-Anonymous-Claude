module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasure1624
public import Proofs.ConvexMeasure.FilterMono
public import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_prop_lem_622 {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : ConvexMeasureNs1216 K Q) (hK : K' ≤ K) :
    ConvexMeasureNs1216 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem convex_measure_le_lem_1060 {sc : CoreArithmeticNs3364} {x ϖ : ℝ} (hx : x ≤ sc.T ^ (1 / 2 : ℝ)) (hϖ : sc.T ≤ ϖ) :
    x / ϖ ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have h1 : x / ϖ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by
    rcases le_or_gt x 0 with h0 | h0
    · have : x / ϖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 (by linarith)
      exact this.trans (by positivity)
    · calc x / ϖ ≤ x / sc.T := div_le_div_of_nonneg_left h0.le val_fld_2864 hϖ
        _ ≤ sc.T ^ (1 / 2 : ℝ) / sc.T := by gcongr
  have h2 : sc.T ^ (1 / 2 : ℝ) / sc.T = sc.T ^ ((1 / 2 : ℝ) - 1) := by
    rw [Real.rpow_sub_one val_fld_2864.ne']
  rw [h2] at h1
  refine h1.trans ?_
  unfold ConvexMeasureNs1482.tendstoDef
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem convex_measure_le_lem_112 {sc : CoreArithmeticNs3364} (hT : (10 : ℝ) ^ 41 ≤ sc.T) : 10 * ConvexMeasureNs1482.tendstoDef sc 3 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_48100 : (10 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have e1 : ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) = (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : (10 : ℝ) ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) := by
      calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
        _ ≤ (10 : ℝ) ^ ((41 : ℝ) * (2 / 81)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    calc (10 : ℝ) ≤ ((10 : ℝ) ^ (41 : ℕ)) ^ (2 / 81 : ℝ) := e1 ▸ e2
      _ ≤ sc.T ^ (2 / 81 : ℝ) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  unfold ConvexMeasureNs1482.tendstoDef
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (-((1 / 3 : ℝ) ^ 3)) * sc.T ^ (2 / 81 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  rw [hsplit, mul_comm]
  exact mul_le_mul_of_nonneg_left h_step_hyp_48100 (by positivity)

theorem convex_measure_prop_of_measurable_log_lem_6 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (Θ : ℝ), 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (κ m : ℕ), 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (𝒥 : Set ℝ), MeasurableSet 𝒥 → 𝒥 ⊆ Set.Ici (10 * (ϖ : ℝ)) →
    ∀ J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc.n (𝒥.indicator fun _ => (1 : ℝ≥0))),
      PolynomialRingsNs52.MatrixLinearExpansionNs (convexMeasureDef_876 ϖ R fun v => convexMeasureDef_134 (κ := κ) J v)
        (ConvexMeasureNs1988.smul ((5 * m : ℕ) : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988))
        (ConvexMeasureNs1482.tendstoDef sc 4) := by
  obtain ⟨-, c₁, h_coeff_eq_hyp_48⟩ := log_le_lem_136
  obtain ⟨c₂, htu⟩ := ConvexMeasureNs1508.convex_measure_le_lem_3996
  obtain ⟨c₃, hra⟩ := ConvexMeasureNs1508.log_le_lem_1194
  refine ⟨0, max (max c₁ c₂) (max c₃ 40), ?_⟩
  intro w sc g h_le_hyp_8786 Θ hΘ prop_fld_1586 κ m hm h_le_hyp_6188 h_le_hyp_4042 ϖ R h_le_hyp_1090 h_le_hyp_4038 h_le_hyp_3638 h_le_hyp_11810 Q _ hQ h_log_le_hyp_894 𝒥 h_measurable_hyp_16 h_subset_hyp_84 J
  unfold PolynomialRingsNs52.MatrixLinearExpansionNs
  intro X hX
  have hc₁ : c₁ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc₃ : c₃ ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_hyp_10134 : 40 ≤ max (max c₁ c₂) (max c₃ 40) := le_trans (le_max_right _ _) (le_max_right _ _)
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_4846 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_le_hyp_10286 h).trans prop_fld_1586
  have h_mem_hyp_3552 : sc.T ^ (max (max c₁ c₂) (max c₃ 40)) ≤ g.β := h_le_hyp_8786.exp_eventually_lem_18.2.2.2.1
  have h_le_hyp_2086 : (100 : ℝ) ≤ g.β := le_trans h_le_hyp_13692 (le_trans (le_self_pow₀ val_fld_5822 (by omega)) h_mem_hyp_3552)
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_eq_hyp_7536 : ∀ c', c' ≤ max (max c₁ c₂) (max c₃ 40) → ConvexMeasureNs1216 ((g.β * sc.T) ^ c') Q :=
    fun c' h => convex_measure_prop_lem_622 hQ (pow_le_pow_right₀ h_le_hyp_5008 h)
  have h_step_hyp_17974 := h_le_hyp_8786.polynomial_rings_exists_lem_300
  have hlo : (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) ≤ sc.lo := h_le_hyp_8786.exp_eventually_lem_18.2.2.2.2.1
  have h_step_hyp_49914 : (1 : ℝ≥0) ≤ ϖ := by
    have : (1 : ℝ) ≤ ϖ := by linarith
    exact_mod_cast this
  have hS := h_coeff_eq_hyp_48 w sc g (ConvexMeasureNs1330.mono h_le_hyp_8786 hc₁) Θ hΘ (h_le_hyp_4846 c₁ hc₁) κ m hm h_le_hyp_6188 h_le_hyp_4042 ϖ R h_le_hyp_1090 h_le_hyp_4038 h_le_hyp_3638 h_le_hyp_11810 Q
    (h_eq_hyp_7536 c₁ hc₁) h_log_le_hyp_894 _ J X hX
  have hU := htu w sc g (ConvexMeasureNs1330.mono h_le_hyp_8786 hc₂) Θ hΘ (h_le_hyp_4846 c₂ hc₂) κ m h_le_hyp_6188 h_le_hyp_4042 Q _ J X hX
  obtain ⟨hA, hA'⟩ := hra w sc g (ConvexMeasureNs1330.mono h_le_hyp_8786 hc₃) Θ hΘ (h_le_hyp_4846 c₃ hc₃) κ m hm h_le_hyp_6188 h_le_hyp_4042 ϖ R h_le_hyp_1090 h_le_hyp_4038
    h_le_hyp_3638 h_le_hyp_11810 Q (h_eq_hyp_7536 c₃ hc₃) h_log_le_hyp_894 _ J X hX
  have hprime : ∀ P ∈ sc.ω.S, (m : ℝ) < ((P : ℕ) : ℝ) ∧
      (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ ((P : ℕ) : ℝ) ≤ sc.Y := by
    intro P hP
    obtain ⟨h_lt_hyp_416, h_step_hyp_49020⟩ := sc.computable_exists_lem_38 P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
    refine ⟨?_, ?_, h_step_hyp_49020⟩
    · have h1 : (m : ℝ) ≤ sc.T := h_le_hyp_6188.trans ((le_self_pow₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586)
      have h2 : sc.T < g.β * sc.T := by nlinarith
      have h3 : g.β * sc.T ≤ (g.β * sc.T) ^ (max (max c₁ c₂) (max c₃ 40)) := le_self_pow₀ h_le_hyp_5008 (by omega)
      have h4 : sc.lo ≤ ((P : ℕ) : ℝ) := by exact_mod_cast h_lt_hyp_416
      linarith
    · calc (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.n * Real.log sc.Y := by
            gcongr
            all_goals exact_mod_cast h_step_hyp_49020
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_hyp_17974.2.1
  have hτ1 : sc.τ ≤ 1 := by
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]
      linarith [sc.tot_deg_le_lem_36, (div_le_one val_fld_2864).mpr val_fld_5822, show 1 / sc.T ≤ 1 from (div_le_one val_fld_2864).mpr val_fld_5822]
    exact sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) he)
  have prop_fld_166 : ∀ P ∈ sc.ω.S, ∃ E : MatrixLinearNs1586 κ m → towerBound → ZMod ((P : ℕ) ^ sc.n),
      CombinatoricsGraphNs150 sc.τ E (fun α o => ((X o α).val : ℤ)) := by
    intro P hP
    have h_step_hyp_49020 := (hprime P hP).2.2
    have hQP : ∀ α : MatrixLinearNs1586 κ m, (((P : ℕ) : ℝ) ^ sc.n) ≤ sc.τ / 10 * Q α.2 := by
      intro α
      have hh := (J α.2).hat
      have : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_step_hyp_49020 _
      linarith
    have h_lt_hyp_742 : ∀ α : MatrixLinearNs1586 κ m, (0 : ℝ) < Q α.2 := fun α => by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := zmod_ne_of_prime_lem_2 (q := fun α : MatrixLinearNs1586 κ m => Q α.2)
      (X := fun α o => X o α) hX (m := (P : ℕ) ^ sc.n) (fun α => by
        have h1 := hQP α
        have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ Q α.2 := by nlinarith [h_lt_hyp_742 α, sc.core_arithmetic_lt_lem_244]
        exact_mod_cast h2)
    refine ⟨E, h_step_hyp_57612, fun α => (h_le_hyp_11748 α).trans ?_⟩
    rw [div_le_iff₀ (h_lt_hyp_742 α)]
    push_cast
    nlinarith [hQP α, h_lt_hyp_742 α, sc.core_arithmetic_lt_lem_244]
  have h_step_hyp_55342 : sc.ω.ConvexMeasureNs2124 (1 / 8 + 1 / 8) fun P =>
      dist (w.A.primeDef_126 P ((convexMeasureDef_876 ϖ R fun v => convexMeasureDef_134 (κ := κ) J v).Y X))
        (w.A.primeDef_126 P ((ConvexMeasureNs1988.smul ((5 * m : ℕ) : ℝ≥0)
          (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : MatrixLinearNs1586 κ m => (J α.2).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X)) ≤ 3 * ConvexMeasureNs1482.tendstoDef sc 3 := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hS hU) le_rfl ?_
    rintro P hP ⟨hPs, h_val_hyp_196⟩
    obtain ⟨h_eq_hyp_7688, h_step_hyp_63368, -⟩ := hprime P hP
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prop_fld_2172 P hP
    obtain ⟨E, hE⟩ := prop_fld_166 P hP
    have h1 := hPs h7 E hE
    have h2 := h_val_hyp_196 h7 E hE
    have h_step_hyp_37324 : m < (P : ℕ) := by exact_mod_cast h_eq_hyp_7688
    have h_log_le_hyp_12 : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast P.2.pos)
    have h3 := (ConvexMeasureNs1508.convex_measure_eq_of_measurable_prime_lem_2 w sc h7 h_step_hyp_37324 h_step_hyp_49914 h_measurable_hyp_16 h_subset_hyp_84 E hE.1).trans
      (convex_measure_le_lem_1060 ?_ h_le_hyp_1090)
    · have h13 := (dist_triangle _ _ _).trans (add_le_add h1 h3)
      have := (dist_triangle_right _ _ _).trans (add_le_add h13 h2)
      linarith
    · rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      have h_le_hyp_3220 : Θ ^ 10 ≤ sc.T := h_le_hyp_4846 10 (by omega)
      have h_le_hyp_3244 : Θ ^ 5 ≤ sc.T ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        calc Θ ^ 5 = Real.sqrt ((Θ ^ 5) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by rw [← pow_mul]; exact h_le_hyp_3220)
      have hL : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
        h_step_hyp_63368.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
      have h_le_hyp_4022 : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := by positivity
      have hk : (κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2 ≤ Θ * (2 * Θ) * Θ ^ 2 := by
        have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
        have h2 : (m : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ (by positivity) h_le_hyp_6188 2
        gcongr
      have h_step_hyp_51584 : Θ * (2 * Θ) * Θ ^ 2 ≤ Θ ^ 5 := by
        have : 0 ≤ Θ ^ 4 := by positivity
        nlinarith
      have h_step_hyp_26376 : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
        rw [← Real.rpow_add val_fld_2864]
        norm_num
      calc (κ : ℝ) * (((m : ℝ) + 1) * (m : ℝ) ^ 2 * sc.n * Real.log ((P : ℕ) : ℝ))
          = ((κ : ℝ) * ((m : ℝ) + 1) * (m : ℝ) ^ 2) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
        _ ≤ Θ ^ 5 * sc.T ^ (1 / 2 : ℝ) := by
            apply mul_le_mul (hk.trans h_step_hyp_51584) hL h_le_hyp_4022 (by positivity)
        _ ≤ sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) := by gcongr
        _ = sc.T := h_step_hyp_26376
  have hG : (100 : ℝ) ≤ sc.G := h_le_hyp_13692.trans sc.polynomial_rings_le_lem_1844
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_le_hyp_6862 : 0 < sc.ω.Λ := sc.ω.val_fld_550
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : ℝ, S = sc.G ^ 10 + 2 := ⟨_, rfl⟩
  obtain ⟨N, h_step_hyp_57466⟩ : ∃ N : ℝ, N = sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T)) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [h_step_hyp_43226]; positivity
  have val_fld_4070 : 0 < N := by rw [h_step_hyp_57466]; positivity
  have val_fld_3972 : S ≤ 3 * sc.G ^ 10 := by
    have : (1 : ℝ) ≤ sc.G ^ 10 := one_le_pow₀ val_fld_2938
    linarith
  have hN' : N ≤ 36002 * sc.G ^ 21 := by
    have e : N = 2 * sc.G ^ 10 + 4000 * S ^ 2 * sc.T := by
      rw [h_step_hyp_57466]
      field_simp
      ring
    have h_eq_hyp_1450 : sc.G ^ 10 ≤ sc.G ^ 21 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have hS2 : S ^ 2 ≤ (3 * sc.G ^ 10) ^ 2 := pow_le_pow_left₀ hS0.le val_fld_3972 2
    have h1 : 4000 * S ^ 2 * sc.T ≤ 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G := by
      gcongr
      exact sc.polynomial_rings_le_lem_1844
    have h2 : 4000 * (3 * sc.G ^ 10) ^ 2 * sc.G = 36000 * sc.G ^ 21 := by ring
    rw [e]
    linarith
  have h_eq_hyp_6070 : 32 * S * N * sc.T ^ 2 ≤ sc.ω.Λ := by
    have h1 : 32 * S * N * sc.T ^ 2 ≤ 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 := by
      gcongr
      exact sc.polynomial_rings_le_lem_1844
    have h2 : 32 * (3 * sc.G ^ 10) * (36002 * sc.G ^ 21) * sc.G ^ 2 = 3456192 * sc.G ^ 33 := by ring
    have h3 : (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 40 := by
      have h7 : (3456192 : ℝ) ≤ sc.G ^ 7 :=
        calc (3456192 : ℝ) ≤ 100 ^ 7 := by norm_num
          _ ≤ sc.G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
      calc (3456192 : ℝ) * sc.G ^ 33 ≤ sc.G ^ 7 * sc.G ^ 33 := by gcongr
        _ = sc.G ^ 40 := by ring
    have h4 : sc.G ^ 40 ≤ sc.G ^ (max (max c₁ c₂) (max c₃ 40)) := pow_le_pow_right₀ val_fld_2938 h_step_hyp_10134
    have h5 := h_le_hyp_8786.prop_fld_1558
    linarith
  have hK0 : 0 < 4 * N / sc.ω.Λ := by positivity
  have h_le_hyp_6056 : sc.G ^ 10 + 2 * (1 / sc.T) ≤ S := by
    have : 1 / sc.T ≤ 1 := (div_le_one val_fld_2864).mpr val_fld_5822
    rw [h_step_hyp_43226]
    linarith
  have hε : 1 / 8 + 1 / 8 + (sc.G ^ 10 + sc.G ^ 10 + 2000 * S * (2 * S / (1 / sc.T))) /
      (4 * N / sc.ω.Λ * sc.ω.Λ) < 1 := by
    rw [← h_step_hyp_57466]
    have e : N / (4 * N / sc.ω.Λ * sc.ω.Λ) = 1 / 4 := by
      field_simp
    rw [e]
    norm_num
  have hfin := AnalyticZeroFree.CombinatoricsGraphNs232.sqrt_le_of_card_lem w hA hA' (δ := 1 / sc.T) (S := S) (K := 4 * N / sc.ω.Λ)
    (by positivity) h_le_hyp_6056 h_le_hyp_6056 hK0 sc.ω h_step_hyp_55342 hε
  have hsq : Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ 1 / sc.T := by
    have h1 : 8 * S * (4 * N / sc.ω.Λ) ≤ (1 / sc.T) ^ 2 := by
      calc 8 * S * (4 * N / sc.ω.Λ) = 32 * S * N / sc.ω.Λ := by ring
        _ ≤ 32 * S * N / (32 * S * N * sc.T ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_eq_hyp_6070
        _ = (1 / sc.T) ^ 2 := by
            field_simp
    calc Real.sqrt (8 * S * (4 * N / sc.ω.Λ)) ≤ Real.sqrt ((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  have h_le_hyp_6364 : (10 : ℝ) ^ 41 ≤ sc.T := (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans h_step_hyp_17974.1
  have h_le_hyp_11612 : (409 : ℝ) / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
    refine convex_measure_le_lem_1060 ?_ le_rfl
    rw [← Real.sqrt_eq_rpow]
    calc (409 : ℝ) = Real.sqrt (409 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt sc.T := Real.sqrt_le_sqrt (by
          have : (409 : ℝ) ^ 2 ≤ 10 ^ 41 := by norm_num
          linarith)
  have h_step_hyp_48100 := convex_measure_le_lem_112 h_le_hyp_6364
  have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_step_hyp_8672 : 2 * (100 / sc.T + 100 / sc.T + 4 * (1 / sc.T)) + 1 / sc.T = 409 / sc.T := by
    field_simp
    ring
  linarith

end ArtinDedekindLSeries.Filter
