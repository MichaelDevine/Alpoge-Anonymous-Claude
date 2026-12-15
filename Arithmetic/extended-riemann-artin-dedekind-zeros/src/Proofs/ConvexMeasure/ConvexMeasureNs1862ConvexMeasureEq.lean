module

public import Proofs.ConvexMeasure.ConvexMeasureNs1862ExpEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1862

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

private theorem convex_measure_eq_lem_4928 (g : CoreArithmeticNs2422) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) :
    i = j := by
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.val_fld_6058.le))
      g.val_fld_5168.le
  by_contra coeff_ne_zero_of_val_lem
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with h | h
  · exact absurd (hi.2.trans (key i j h)) (not_le.mpr hj.1)
  · exact absurd (hj.2.trans (key j i h)) (not_le.mpr hi.1)

private theorem convex_measure_le_lem_836 (g : CoreArithmeticNs2422) (n m i₀ kl val_fld_1420 : ℕ) (hmn : m ≤ n) (hK : i₀ + val_fld_1420 ≤ g.K) :
    ConvexMeasureNs1910 n (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1)) ∧
      g.CoreArithmeticNs2604 (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1)) ∧
      ∀ d μ, Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1) d μ ≤ 1 := by
  classical
  have hle : ∀ μ, (IsExpEqPred g i₀ kl val_fld_1420).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun μ =>
    Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  have hle' : ∀ d μ, Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1) d μ ≤ 1 := fun d μ => by
    simp only [Cone.IsPrimeZmodLtPred4]
    split_ifs
    · exact hle μ
    · exact zero_le_one
  have hmeas : MeasurableSet (IsExpEqPred g i₀ kl val_fld_1420) := by
    unfold IsExpEqPred
    exact Finset.measurableSet_biUnion _ (fun i _ => by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc)
  have key : ∀ i ν, ν ∈ g.absDef_114 i →
      (ν ∈ IsExpEqPred g i₀ kl val_fld_1420 ↔ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420)) := by
    intro i ν hν
    simp only [IsExpEqPred, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, h_step_hyp_12668⟩
      obtain rfl := convex_measure_eq_lem_4928 g hν h_step_hyp_12668
      exact hj
    · intro h
      exact ⟨i, h, hν⟩
  refine ⟨⟨fun d => ?_, ⟨1, hle'⟩, fun d μ => ?_, fun d hd => ?_⟩, ⟨fun d i _ μ hμ μ' hμ' => ?_, fun d μ hμ => ?_⟩,
    hle'⟩
  · simp only [Cone.IsPrimeZmodLtPred4]
    split_ifs
    · exact measurable_one.indicator hmeas
    · exact measurable_zero
  · simp only [Cone.IsPrimeZmodLtPred4]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · simp
    · exact le_rfl
  · simp only [Cone.IsPrimeZmodLtPred4]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  · simp only [Cone.IsPrimeZmodLtPred4]
    split_ifs
    · simp only [Set.indicator_apply, key i μ hμ, key i μ' hμ', Pi.one_apply]
    · rfl
  · simp only [Cone.IsPrimeZmodLtPred4]
    split_ifs
    · have hnot : μ ∉ IsExpEqPred g i₀ kl val_fld_1420 := by
        intro hb
        simp only [IsExpEqPred, Set.mem_iUnion, exists_prop, Finset.mem_Ico] at hb
        obtain ⟨j, ⟨_, hj⟩, h_log_height_le_hyp_6⟩ := hb
        exact hμ j (by omega) h_log_height_le_hyp_6
      simp [hnot]
    · rfl

private theorem convex_measure_eq_lem_7708 {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (B M : ℕ) (hM1 : 1 ≤ M)
    (hM : ((m : ℝ) + 1) * 6 ^ m * K ≤ M) :
    ArtinDedekindLSeries.Filter.ConvexMeasureNs1216 K (fun i : Fin (m + 1) => B * M ^ (m - (i : ℕ))) := by
  intro i
  dsimp only
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h_le_hyp_13224 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  by_cases hi : (i : ℕ) < m
  · obtain ⟨d, hd⟩ : ∃ d, m - (i : ℕ) = d + 1 := ⟨m - (i : ℕ) - 1, by omega⟩
    have h_abs_hyp_36 : ∀ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
        ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (((B * M ^ (m - (l : ℕ)) : ℕ) : ℝ)) * K ≤
          6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have artin_galois_eq_lem_4524 : (i : ℕ) < l := hl
      have hlm : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.2
      have h1 : ((l : ℕ).choose i : ℝ) ≤ 2 ^ m := by
        calc ((l : ℕ).choose i : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) := by exact_mod_cast Nat.choose_le_two_pow _ _
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hlm
      have h2 : (3 : ℝ) ^ ((l : ℕ) - i) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (M : ℝ) ^ (m - (l : ℕ)) ≤ (M : ℝ) ^ d := pow_le_pow_right₀ h_le_hyp_13224 (by omega)
      have core_arithmetic_eq_lem_23628 : (6 : ℝ) ^ m = 2 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
      push_cast
      rw [core_arithmetic_eq_lem_23628]
      gcongr
    have hcard : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) ≤ m + 1 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) (fun l => i < l)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have s1 := (Finset.sum_le_sum h_abs_hyp_36)
    rw [Finset.sum_const, nsmul_eq_mul] at s1
    have s2 : ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤ (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) := by
      have e : (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) = B * (M : ℝ) ^ d * M := by
        push_cast
        rw [hd, pow_succ, ← mul_assoc]
      rw [e]
      have h_card_le_hyp_130 : 0 ≤ (B : ℝ) * (M : ℝ) ^ d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hM h_card_le_hyp_130]
    have witt_subspace_eq_lem_2272 : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤
        ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    exact s1.trans (witt_subspace_eq_lem_2272.trans s2)
  · have hemp : Finset.univ.filter (fun l : Fin (m + 1) => i < l) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l _ h
      have h' : (i : ℕ) < l := h
      have := l.2
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private theorem convex_measure_le_lem_4076 {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a * b * c ∧ b ≤ a * b * c ∧ c ≤ a * b * c := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  refine ⟨?_, ?_, ?_⟩
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc b = 1 * b := (one_mul b).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc c = 1 * c := (one_mul c).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_right hab (by linarith)

set_option maxHeartbeats 800000 in
theorem convex_measure_exists_of_log_lem (hH : IsExpGaloisExistsPred) : ∀ c₁ : ℕ, ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 → sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
      ArtinGaloisNs1314 c sc g sc.e⁻¹ → (g.β * sc.e⁻¹) ^ c ≤ sc.G → sc.τ ≤ (sc.e⁻¹ ^ c)⁻¹ →
    ∀ IsMatrixLinearNePred4 : ℝ, Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∃ (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (∀ i, max 1 IsMatrixLinearNePred4 * (g.β * sc.T) ^ c₁ ≤ Q' i) ∧ (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧ ConvexMeasureNs1216 ((g.β * sc.T) ^ c₁) Q' ∧
      Nonempty (∀ i, w.ConvexMeasureNs1206 sc (Q' i) (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1))) ∧
      ∃ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  intro c₁
  obtain ⟨cF, hF⟩ := exp_le_lem_168 hH
  refine ⟨0, 4000 * (c₁ + cF + 10), ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS h_le_hyp_15186 hW hG hτ IsMatrixLinearNePred4 h_abs_hyp_42
  have hc : cF ≤ 4000 * (c₁ + cF + 10) := by omega
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_step_hyp_45116 : sc.T ≤ sc.e⁻¹ := (le_inv_comm₀ val_fld_2864 he0).2 (by simpa [one_div] using sc.tot_deg_le_lem_36)
  have he1 : (1 : ℝ) ≤ sc.e⁻¹ := val_fld_5822.trans h_step_hyp_45116
  have h_le_hyp_2188 : ArtinGaloisNs1314 cF sc g sc.e⁻¹ := ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW he1 hc
  obtain ⟨⟨-, h_mem_hyp_2884⟩, h_norm_le_hyp_174⟩ := hE.exp_eventually_lem_18
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_norm_le_hyp_174.2.2.1
  have h_le_hyp_10468 : (1 : ℝ) ≤ g.β * sc.e⁻¹ := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 he1
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_14450 : (g.β * sc.e⁻¹) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_le_hyp_10468 hc).trans hG
  have h_mem_hyp_1220 : sc.τ ≤ (sc.e⁻¹ ^ cF)⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ he1 hc))
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := (sc.computable_exists_lem_38 P₀ hP₀).1.trans (sc.computable_exists_lem_38 P₀ hP₀).2
  have h_le_hyp_15244 : (g.β * sc.e⁻¹) ^ cF ≤ sc.lo := (pow_le_pow_right₀ h_le_hyp_10468 hc).trans hW.2.2.2.1
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ h_le_hyp_10468).trans h_le_hyp_15244).trans h_le_hyp_11400
  have h_mem_hyp_2608 : (0 : ℝ) < sc.Y := by linarith
  have h_le_hyp_8826 : g.β ≤ sc.Y := by
    have h1 : g.β ≤ g.β ^ (4000 * (c₁ + cF + 10)) := le_self_pow₀ h_le_hyp_2972 (by omega)
    have h2 : g.β ^ (4000 * (c₁ + cF + 10)) ≤ (g.β * sc.T) ^ (4000 * (c₁ + cF + 10)) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) val_fld_5822) _
    exact ((h1.trans h2).trans h_norm_le_hyp_174.2.2.2.1).trans h_le_hyp_11400
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have h_step_hyp_98 : sc.T = u ^ (4000 : ℕ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_le_hyp_2288 : sc.T ^ (1 / 2000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_step_hyp_58010 : sc.T ^ (1 / 1000 : ℝ) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have hΘ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_1720 : Θ ^ (c₁ + cF + 10) ≤ u := by
    have h : (Θ ^ (c₁ + cF + 10)) ^ (4000 : ℕ) ≤ u ^ (4000 : ℕ) := by
      rw [← h_step_hyp_98, ← pow_mul, mul_comm]; exact hS.prop_fld_538
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h
  have h_step_hyp_36694 : Θ ≤ u := (le_self_pow₀ (by linarith) (by omega)).trans h_le_hyp_1720
  have hc0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have h_step_hyp_100 : 10 ^ 6 * ((c₁ : ℝ) + 1) ≤ u := by
    have hb : (c₁ : ℝ) + 1 ≤ 100 ^ c₁ := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) c₁
      norm_num at this
      linarith
    have h_le_hyp_11280 : (100 : ℝ) ^ (c₁ + cF + 10) ≤ Θ ^ (c₁ + cF + 10) := pow_le_pow_left₀ (by norm_num) hΘ _
    have h2 : (100 : ℝ) ^ c₁ * 100 ^ 10 ≤ 100 ^ (c₁ + cF + 10) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (10 : ℝ) ^ 6 * ((c₁ : ℝ) + 1) ≤ 100 ^ c₁ * 100 ^ 10 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) c₁]
    linarith
  have hu1 : 1 ≤ u := by linarith
  have h_eq_hyp_9392 : (m : ℝ) ≤ u := by
    have h1 : (m : ℝ) ≤ r := by exact_mod_cast hS.prop_fld_800
    linarith [hS.r_le]
  have h_log_hyp_74 : Real.log sc.Y ≤ u := hS.log_le_fld_64.trans h_step_hyp_36694
  have h_log_le_hyp_372 : Real.log g.β ≤ u := (Real.log_le_log (by linarith) h_le_hyp_8826).trans h_log_hyp_74
  have h_log_height_hyp_12 : Real.log sc.T ≤ 4000 * u := by
    rw [h_step_hyp_98, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu0
    push_cast
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (g.β * sc.T) ^ c₁ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ h_le_hyp_5008
  have h_log_hyp_524 : Real.log K ≤ c₁ * (4001 * u) := by
    rw [hK, Real.log_pow, Real.log_mul (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  have hR1 : (1 : ℝ) ≤ max 1 IsMatrixLinearNePred4 := le_max_left _ _
  have h_step_hyp_37910 : Real.log (max 1 IsMatrixLinearNePred4) ≤ u ^ 2 := by
    have h_le_hyp_2356 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) h_step_hyp_36694 2
    rcases le_or_gt IsMatrixLinearNePred4 1 with h | h
    · rw [max_eq_left h, Real.log_one]; positivity
    · rw [max_eq_right h.le]; linarith
  obtain ⟨MatrixLinearNs1284, val_fld_4034⟩ : ∃ MatrixLinearNs1284 : ℝ, MatrixLinearNs1284 = sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF := ⟨_, rfl⟩
  have h_le_hyp_12446 : 1 ≤ MatrixLinearNs1284 := by
    rw [val_fld_4034]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_11368) (one_le_pow₀ h_le_hyp_10468)
  have h_log_le_hyp_780 : Real.log MatrixLinearNs1284 ≤ u ^ 4 / 4 + u := by
    rw [val_fld_4034, Real.log_mul (pow_pos h_mem_hyp_2608 _).ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h1 : Real.log ((g.β * sc.e⁻¹) ^ cF) ≤ Real.log sc.Y :=
      Real.log_le_log (pow_pos (by linarith) _) (h_le_hyp_15244.trans h_le_hyp_11400)
    have h2 := h_le_hyp_15186
    rw [h_step_hyp_58010] at h2
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (u ^ 2) * (max 1 IsMatrixLinearNePred4 * K) * MatrixLinearNs1284 := ⟨_, rfl⟩
  have val_fld_2826 : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (by positivity)
  have hRK : 1 ≤ max 1 IsMatrixLinearNePred4 * K := one_le_mul_of_one_le_of_one_le hR1 hK1
  obtain ⟨hXE, h_step_hyp_56894, h_step_hyp_56630⟩ := convex_measure_le_lem_4076 val_fld_2826 hRK h_le_hyp_12446
  rw [← hX] at hXE h_step_hyp_56894 h_step_hyp_56630
  have hX1 : 1 ≤ X := val_fld_2826.trans hXE
  have h_log_le_hyp_386 : Real.log X ≤ u ^ 2 + (u ^ 2 + c₁ * (4001 * u)) + (u ^ 4 / 4 + u) := by
    have h_step_hyp_4904 : 0 < Real.exp (u ^ 2) := Real.exp_pos _
    have h_lt_hyp_1588 : 0 < max 1 IsMatrixLinearNePred4 * K := by linarith
    rw [hX, Real.log_mul (mul_pos h_step_hyp_4904 h_lt_hyp_1588).ne' (by linarith : (0 : ℝ) < MatrixLinearNs1284).ne',
      Real.log_mul h_step_hyp_4904.ne' h_lt_hyp_1588.ne', Real.log_exp,
      Real.log_mul (by linarith : (0 : ℝ) < max 1 IsMatrixLinearNePred4).ne' (by linarith : (0 : ℝ) < K).ne']
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈X⌉₊ := ⟨_, rfl⟩
  have hXB : X ≤ B := by rw [hB]; exact Nat.le_ceil X
  have val_fld_2436 : (B : ℝ) ≤ 2 * X := by
    rw [hB]; linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]
  have hB1 : 1 ≤ B := by exact_mod_cast hX1.trans hXB
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈K⌉₊ * ((m + 1) * 6 ^ m) := ⟨_, rfl⟩
  have hKc : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have h_le_hyp_1110 : (⌈K⌉₊ : ℝ) ≤ 2 * K := by linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
  have h_eq_hyp_5284 : (M : ℝ) = (⌈K⌉₊ : ℝ) * (((m : ℝ) + 1) * 6 ^ m) := by rw [hM]; push_cast; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * 6 ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have h_step_hyp_19976 : ((m : ℝ) + 1) * 6 ^ m * K ≤ M := by
    rw [h_eq_hyp_5284, mul_comm]; exact mul_le_mul_of_nonneg_right hKc (by linarith)
  have h_card_le_hyp_86 : (1 : ℝ) ≤ M := by rw [h_eq_hyp_5284]; exact one_le_mul_of_one_le_of_one_le (hK1.trans hKc) hP1
  have hM1 : 1 ≤ M := by exact_mod_cast h_card_le_hyp_86
  have h_log_le_hyp_12 : Real.log (((m : ℝ) + 1) * 6 ^ m) ≤ 6 * u := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith [mul_le_mul_of_nonneg_left h2 hm0]
  have h_le_hyp_3986 : Real.log M ≤ 1 + c₁ * (4001 * u) + 6 * u := by
    have prop_fld_1538 : (0 : ℝ) < M := by linarith
    have h1 : Real.log M ≤ Real.log (2 * K * (((m : ℝ) + 1) * 6 ^ m)) :=
      Real.log_le_log prop_fld_1538 (by rw [h_eq_hyp_5284]; exact mul_le_mul_of_nonneg_right h_le_hyp_1110 (by linarith))
    rw [Real.log_mul (by linarith : (0 : ℝ) < 2 * K).ne' (by linarith : (0 : ℝ) < ((m : ℝ) + 1) * 6 ^ m).ne',
      Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < K).ne'] at h1
    linarith [Real.log_two_lt_d9]
  have h_log_hyp_64 : ∀ i : Fin (m + 1), Real.log ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ u ^ 4 / 2 := by
    intro i
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
    push_cast
    rw [Real.log_mul hB0.ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h_log_le_hyp_1030 : Real.log B ≤ 1 + Real.log X := by
      have h := Real.log_le_log hB0 val_fld_2436
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith [Real.log_two_lt_d9]
    have h_log_le_hyp_1218 : 0 ≤ Real.log M := Real.log_nonneg h_card_le_hyp_86
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ) ≤ u := by
      have : ((m - (i : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
      linarith
    have h3 : ((m - (i : ℕ) : ℕ) : ℝ) * Real.log M ≤ u * (1 + c₁ * (4001 * u) + 6 * u) :=
      mul_le_mul hmi h_le_hyp_3986 h_log_le_hyp_1218 hu0.le
    have hu2 : u ≤ u ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hu0.le hu1
    have linear_recurrence_eq_lem_500 : c₁ * u ≤ c₁ * u ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg hc0 hu0.le) hu1
    have linear_recurrence_eq_lem_320 : 11 + 8002 * (c₁ : ℝ) ≤ u / 100 := by linarith
    have linear_recurrence_eq_lem_844 : u ^ 2 * (11 + 8002 * (c₁ : ℝ)) ≤ u ^ 2 * (u / 100) :=
      mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_320 (sq_nonneg u)
    have linear_recurrence_eq_lem_372 : u ^ 2 * (u / 100) ≤ u ^ 4 / 4 := by
      have := mul_nonneg (pow_nonneg hu0.le 3) (show (0 : ℝ) ≤ u / 4 - 1 / 100 by linarith)
      linarith
    linarith
  have h_le_hyp_12248 : u ^ 4 / 2 ≤ sc.T := by
    rw [← h_step_hyp_58010]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h2 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    linarith
  have h_lt_hyp_742 : ∀ i : Fin (m + 1), (0 : ℝ) < ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact mul_pos (by exact_mod_cast hB1) (pow_pos (by linarith) _)
  have h_step_hyp_49418 : ∀ i : Fin (m + 1), ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro i
    rw [← Real.exp_log (h_lt_hyp_742 i)]
    exact Real.exp_le_exp.mpr ((h_log_hyp_64 i).trans h_le_hyp_12248)
  have h_step_hyp_57196 : ∀ i : Fin (m + 1), (B : ℝ) ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_card_le_hyp_86)
  have prod_prop_lem : ∀ i : Fin (m + 1),
      sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    rw [← val_fld_4034]
    exact (h_step_hyp_56630.trans hXB).trans (h_step_hyp_57196 i)
  obtain ⟨hst, hon, hle⟩ := convex_measure_le_lem_836 g sc.n m i₀ kl val_fld_1420 (hS.prop_fld_800.trans hS.r_le_n) hS.prop_fld_540
  have h_step_hyp_28710 : ∀ i : Fin (m + 1), NeZero (B * M ^ (m - (i : ℕ))) := fun i =>
    NeZero.of_pos (Nat.mul_pos hB1 (pow_pos hM1 _))
  have hϖ : (ϖ : ℝ) ≤ sc.G := by
    rw [hS.val_fld_4342]
    have h1 : Real.exp (i₀ * g.η) ≤ sc.T := by
      refine le_trans (Real.exp_le_exp.mpr ?_) h_norm_le_hyp_174.2.1
      have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (show i₀ ≤ g.K by have := hS.prop_fld_540; omega)
      exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
    have h2 : g.β * sc.T ≤ sc.G := le_trans (le_self_pow₀ h_le_hyp_5008 (by omega)) hE.matrix_linear_mem_of_mvpoly_poly_lem_134
    have : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  rw [← hK]
  refine ⟨fun i => B * M ^ (m - (i : ℕ)), h_step_hyp_28710, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · exact (h_step_hyp_56894.trans hXB).trans (h_step_hyp_57196 i)
  · rw [h_le_hyp_2288, ← Real.log_exp (u ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) ((hXE.trans hXB).trans (h_step_hyp_57196 i))
  · rw [h_step_hyp_58010]
    exact h_log_hyp_64 i
  · exact convex_measure_eq_lem_7708 (by linarith) B M hM1 h_step_hyp_19976
  · exact ⟨fun i => by
      haveI := h_step_hyp_28710 i
      exact (hF w sc g sc.e⁻¹ h_step_hyp_45116 (by rw [inv_inv]) h_le_hyp_2188 h_le_hyp_14450 h_mem_hyp_1220 h_mem_hyp_2884 _ _ hst hon hle (prod_prop_lem i) (h_step_hyp_49418 i)).some⟩
  · refine ⟨⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have h0 : 0 ≤ (ϖ : ℝ) * sc.G ^ 2 := by positivity
    have hc' := Nat.ceil_lt_add_one h0
    have h_le_hyp_64 : 100 ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844, sc.artin_galois_le_lem_1846]
    have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hϖ (sq_nonneg sc.G)]
    have h4 : sc.G ^ 3 + 1 ≤ sc.G ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.G - 1 by linarith)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 3), one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ sc.G)]
    linarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1862
