module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs2214ConvexMeasureMeasurable
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLtPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1958
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full ArtinDedekindLSeries.Full.ConvexMeasureNs2214

theorem convex_measure_eq_lem_7334 (n : ℕ) : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem convex_measure_eq_lem_7502 (g : CoreArithmeticNs2422) : g.CoreArithmeticNs2604 (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem convex_measure_eq_lem_4578 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) : g.CoreArithmeticNs2604 (IsSumLtPred18 g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold IsSumLtPred18
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (AnalyticZeroFree.ConvexMeasureNs910.convex_measure_lt_lem_194 g h hμ)),
          Set.indicator_of_notMem (fun h => hi (AnalyticZeroFree.ConvexMeasureNs910.convex_measure_lt_lem_194 g h hμ'))]
    · rfl
  · unfold IsSumLtPred18
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem convex_measure_le_lem_64 (g : CoreArithmeticNs2422) (f : ℕ → ℕ) {n : ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ n) (p : Prop) [Decidable p] :
    ConvexMeasureNs1910 n (if p then (0 : ℕ → ℝ → ℝ≥0) else IsSumLtPred18 g f) ∧
      g.CoreArithmeticNs2604 (if p then (0 : ℕ → ℝ → ℝ≥0) else IsSumLtPred18 g f) ∧
      ∀ m μ, (if p then (0 : ℕ → ℝ → ℝ≥0) else IsSumLtPred18 g f) m μ ≤ 1 := by
  split_ifs
  · exact ⟨convex_measure_eq_lem_7334 n, convex_measure_eq_lem_7502 g, fun _ _ => by simp⟩
  · exact ⟨convex_measure_le_lem_1302 g matrix_eq_lem_224, convex_measure_eq_lem_4578 g f, prime_ne_zero_lem_22 g f⟩

theorem convex_measure_le_lem_3662 {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ a') (h2 : b ≤ b')
    (h3 : c ≤ c') : a * b * c ≤ a' * b' * c' :=
  mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc (mul_nonneg (ha.trans h1) (hb.trans h2))

theorem convex_measure_le_lem_3144 {x E : ℝ} {k : ℕ} (hx : 1 ≤ x) (hE : 2 ≤ E) (h : x ≤ E ^ k) :
    ∃ m : ℕ, 0 < m ∧ x ≤ m ∧ (m : ℝ) ≤ E ^ (k + 1) := by
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr (by linarith), Nat.le_ceil x, ?_⟩
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
  have h_exp_eq_hyp_8 : 0 ≤ E ^ k := pow_nonneg (by linarith) k
  calc (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    _ ≤ E * E ^ k := mul_le_mul hE h (by linarith) (by linarith)
    _ = E ^ (k + 1) := by ring

theorem log_le_lem_1316 {m : ℕ} {Θ E : ℝ} {K : ℕ} (hE : E = Real.exp Θ) (hm : 0 < m) (h : (m : ℝ) ≤ E ^ K) :
    Real.log m ≤ K * Θ := by
  subst hE
  have := Real.log_le_log (by exact_mod_cast hm) h
  rwa [Real.log_pow, Real.log_exp] at this

theorem combinatorics_graph_le_lem_2052 {r : ℕ} {Θ E : ℝ} (hr : (r : ℝ) ≤ Θ) (hE : E = Real.exp Θ) :
    (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := by
  subst hE
  have h2 : (r : ℝ) + 1 ≤ 2 ^ r := by
    have := Nat.lt_iff_add_one_le.mp (Nat.lt_two_pow_self (n := r))
    exact_mod_cast this
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h_dvd_hyp_98 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [h3]
    norm_num at h_dvd_hyp_98
    linarith
  calc (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ 3 ^ r * 2 ^ r := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 ^ r := by rw [← mul_pow]; norm_num
    _ ≤ Real.exp 3 ^ r := pow_le_pow_left₀ (by norm_num) core_arithmetic_eq_lem_23628 r
    _ = Real.exp (r * 3) := (Real.exp_nat_mul 3 r).symm
    _ ≤ Real.exp (3 * Θ) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp Θ ^ 3 := by rw [← Real.exp_nat_mul]; norm_num

theorem convex_measure_exists_of_log_lem (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : ∀ ce : ℕ, ∃ c K : ℕ, 1 ≤ K ∧
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), g.β⁻¹ ≤ sc.τ → ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
    ∃ (q' q Q' Q q₀ : ℕ) (_ : NeZero q') (_ : NeZero q) (_ : NeZero Q') (_ : NeZero Q) (_ : NeZero q₀),
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧
      (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      (q' : ℝ) * sc.T ^ 10 ≤ Q' ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * sc.T ≤ sc.τ * q₀ ∧
      Real.log q' ≤ K * Θ ∧ Real.log q ≤ K * Θ ∧ Real.log Q' ≤ K * Θ ∧ Real.log Q ≤ K * Θ ∧
      Real.log q₀ ≤ K * Θ ∧
      Nonempty (w.ConvexMeasureNs1206 sc q (IsSumLtPred18 g f)) ∧
      Nonempty (∀ α, w.ConvexMeasureNs1206 sc Q (IsConvexMeasureLtPred32 g f r k α)) ∧
      Nonempty (∀ α, w.ConvexMeasureNs1206 sc Q (IsZmodLtPred12 g f r (r - k) α)) ∧
      Nonempty (∀ α, w.ConvexMeasureNs1206 sc q₀ (IsConvexMeasureLePred42 r k g f α)) := by
  intro ce
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 h_step_hyp_10084 ce
  refine ⟨cF + 31, cF + 30, by omega, ?_⟩
  intro w sc g h_mem_hyp_2884 hW hG h_step_hyp_19914 he Θ r k hr hk h_step_hyp_50466 h_le_hyp_2382 hΘ h_eq_hyp_7168 h_le_hyp_15186 h_mem_hyp_3552 f hf
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_8702 : 0 < sc.τ := sc.core_arithmetic_lt_lem_244
  have hτi : 0 ≤ sc.τ⁻¹ := inv_nonneg.mpr h_le_hyp_8702.le
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB0 : 0 < g.β * sc.T := by linarith
  obtain ⟨E, h_step_hyp_46612⟩ : ∃ E : ℝ, E = Real.exp Θ := ⟨_, rfl⟩
  have hE : Θ + 1 ≤ E := by rw [h_step_hyp_46612]; exact Real.add_one_le_exp Θ
  have val_fld_1674 : (2 : ℝ) ≤ E := by linarith
  have val_fld_2826 : (1 : ℝ) ≤ E := by linarith
  have h_step_hyp_4904 : (0 : ℝ) ≤ E := by linarith
  have h_eq_hyp_6414 : ∀ a b : ℕ, a ≤ b → E ^ a ≤ E ^ b := fun a b h => pow_le_pow_right₀ val_fld_2826 h
  have h_exp_eq_hyp_8 : ∀ a : ℕ, 1 ≤ E ^ a := fun a => one_le_pow₀ val_fld_2826
  have h_step_hyp_35208 : g.β * sc.T ≤ E := by rw [h_step_hyp_46612]; exact (Real.log_le_iff_le_exp hB0).mp h_mem_hyp_3552
  have h_ne_zero_hyp_1558 : sc.T ≤ E := by nlinarith
  have h_le_hyp_5570 : sc.τ⁻¹ ≤ E := ((inv_le_comm₀ h_le_hyp_8702 h_ne_zero_hyp_1696).mpr h_mem_hyp_2884).trans (by nlinarith)
  have hYE : sc.Y ^ sc.n ≤ E := by
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · linarith
    · rw [h_step_hyp_46612]
      refine (Real.log_le_iff_le_exp h).mp ?_
      rw [Real.log_pow]
      exact h_le_hyp_15186
  have h_ne_zero_hyp_2010 : sc.T ^ 10 ≤ E ^ 10 := pow_le_pow_left₀ val_fld_2864.le h_ne_zero_hyp_1558 10
  have h_le_hyp_2208 : 0 ≤ sc.T ^ 10 := pow_nonneg val_fld_2864.le 10
  have hD : (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := combinatorics_graph_le_lem_2052 h_le_hyp_2382 h_step_hyp_46612
  have h_exists_hyp_264 : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) := by positivity
  have hA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E ^ (cF + 1) := by
    have h1 : (g.β * sc.T) ^ cF ≤ E ^ cF := pow_le_pow_left₀ hB0.le h_step_hyp_35208 cF
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E * E ^ cF :=
          (mul_le_mul_of_nonneg_right hYE (pow_nonneg hB0.le cF)).trans (mul_le_mul_of_nonneg_left h1 h_step_hyp_4904)
      _ = E ^ (cF + 1) := by ring
  have hx1 : max (10 * sc.Y ^ sc.n * sc.T / sc.τ) 1 ≤ E ^ 4 := by
    refine max_le ?_ (h_exp_eq_hyp_8 4)
    rw [div_eq_mul_inv]
    have h1 : 10 * sc.Y ^ sc.n ≤ E * E := by
      nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ E by linarith) h_step_hyp_4904]
    calc 10 * sc.Y ^ sc.n * sc.T * sc.τ⁻¹ ≤ (E * E) * sc.T * sc.τ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 val_fld_2864.le) hτi
      _ ≤ (E * E) * E * E := convex_measure_le_lem_3662 (mul_nonneg h_step_hyp_4904 h_step_hyp_4904) val_fld_2864.le hτi le_rfl h_ne_zero_hyp_1558 h_le_hyp_5570
      _ = E ^ 4 := by ring
  obtain ⟨q', h_ne_zero_hyp_1986, h_step_hyp_21960, h_step_hyp_36168⟩ := convex_measure_le_lem_3144 (le_max_right _ _) val_fld_1674 hx1
  have h_le_hyp_13456 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have h := le_trans (le_max_left _ _) h_step_hyp_21960
    rw [div_le_iff₀ h_le_hyp_8702] at h
    linarith
  have hx2 : max (max ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤
      E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (h_eq_hyp_6414 _ _ (by omega)))) (h_exp_eq_hyp_8 _)
    calc (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
      _ ≤ E ^ (4 + 1) * E ^ 3 * E ^ 10 := convex_measure_le_lem_3662 h_le_hyp_13456 h_exists_hyp_264 h_le_hyp_2208 h_step_hyp_36168 hD h_ne_zero_hyp_2010
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := h_eq_hyp_6414 _ _ (by omega)
  obtain ⟨q, polynomial_rings_eq_lem_1442, h_ideal_hyp_46, h_ne_zero_hyp_1862⟩ := convex_measure_le_lem_3144 (le_max_right _ _) val_fld_1674 hx2
  have h2 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_ideal_hyp_46
  have h_le_hyp_10526 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_ideal_hyp_46
  have hx3 : max ((q' : ℝ) * sc.T ^ 10) 1 ≤ E ^ 15 := by
    refine max_le ?_ (h_exp_eq_hyp_8 _)
    calc (q' : ℝ) * sc.T ^ 10 ≤ E ^ (4 + 1) * E ^ 10 := mul_le_mul h_step_hyp_36168 h_ne_zero_hyp_2010 h_le_hyp_2208 (pow_nonneg h_step_hyp_4904 _)
      _ = E ^ 15 := by ring
  obtain ⟨Q', h_lt_hyp_2238, h_step_hyp_51734, h_step_hyp_24718⟩ := convex_measure_le_lem_3144 (le_max_right _ _) val_fld_1674 hx3
  have h_le_hyp_3092 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h3 : (q' : ℝ) * sc.T ^ 10 ≤ Q' := le_trans (le_max_left _ _) h_step_hyp_51734
  have h_le_hyp_7894 : max (max (max ((q : ℝ) * sc.T ^ 10) ((Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
      (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 29) := by
    refine max_le (max_le (max_le ?_ ?_) (hA.trans (h_eq_hyp_6414 _ _ (by omega)))) (h_exp_eq_hyp_8 _)
    · calc (q : ℝ) * sc.T ^ 10 ≤ E ^ (cF + 18 + 1) * E ^ 10 :=
            mul_le_mul h_ne_zero_hyp_1862 h_ne_zero_hyp_2010 h_le_hyp_2208 (pow_nonneg h_step_hyp_4904 _)
        _ = E ^ (cF + 29) := by ring
    · calc (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = Q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
        _ ≤ E ^ (15 + 1) * E ^ 3 * E ^ 10 := convex_measure_le_lem_3662 h_le_hyp_3092 h_exists_hyp_264 h_le_hyp_2208 h_step_hyp_24718 hD h_ne_zero_hyp_2010
        _ = E ^ 29 := by ring
        _ ≤ E ^ (cF + 29) := h_eq_hyp_6414 _ _ (by omega)
  obtain ⟨Q, h_ne_zero_hyp_604, hQx, h_eq_hyp_134⟩ := convex_measure_le_lem_3144 (le_max_right _ _) val_fld_1674 h_le_hyp_7894
  have h4 : (q : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h5 : (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h_eq_hyp_7572 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQx
  have h_eq_hyp_2324 : max (max ((Q' : ℝ) * sc.T / sc.τ) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (h_eq_hyp_6414 _ _ (by omega)))) (h_exp_eq_hyp_8 _)
    rw [div_eq_mul_inv]
    calc (Q' : ℝ) * sc.T * sc.τ⁻¹ ≤ E ^ (15 + 1) * E * E := convex_measure_le_lem_3662 h_le_hyp_3092 val_fld_2864.le hτi h_step_hyp_24718 h_ne_zero_hyp_1558 h_le_hyp_5570
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := h_eq_hyp_6414 _ _ (by omega)
  obtain ⟨q₀, h_ne_hyp_298, h_le_hyp_11980, h_step_hyp_34612⟩ := convex_measure_le_lem_3144 (le_max_right _ _) val_fld_1674 h_eq_hyp_2324
  have core_arithmetic_eq_lem_23628 : (Q' : ℝ) * sc.T ≤ sc.τ * q₀ := by
    have h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_le_hyp_11980
    rw [div_le_iff₀ h_le_hyp_8702] at h
    linarith
  have h_step_hyp_43824 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_le_hyp_11980
  have val_fld_1682 : Real.log q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_1316 h_step_hyp_46612 h_ne_zero_hyp_1986 (h_step_hyp_36168.trans (h_eq_hyp_6414 _ _ (by omega)))
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_1316 h_step_hyp_46612 polynomial_rings_eq_lem_1442 (h_ne_zero_hyp_1862.trans (h_eq_hyp_6414 _ _ (by omega)))
  have h_log_le_hyp_540 : Real.log Q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_1316 h_step_hyp_46612 h_lt_hyp_2238 (h_step_hyp_24718.trans (h_eq_hyp_6414 _ _ (by omega)))
  have h_lt_hyp_74 : Real.log Q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_1316 h_step_hyp_46612 h_ne_zero_hyp_604 (h_eq_hyp_134.trans (h_eq_hyp_6414 _ _ (by omega)))
  have h_mem_hyp_1610 : Real.log q₀ ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_lem_1316 h_step_hyp_46612 h_ne_hyp_298 (h_step_hyp_34612.trans (h_eq_hyp_6414 _ _ (by omega)))
  have h_abs_le_hyp_20 : ((cF + 30 : ℕ) : ℝ) * Θ ≤ sc.T := by
    have hK : ((cF + 30 : ℕ) : ℝ) ≤ Θ ^ (cF + 30) := by
      have h2p : ((cF + 30 : ℕ) : ℝ) ≤ 2 ^ (cF + 30) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := cF + 30)).le
      exact h2p.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    calc ((cF + 30 : ℕ) : ℝ) * Θ ≤ Θ ^ (cF + 30) * Θ := mul_le_mul_of_nonneg_right hK (by linarith)
      _ = Θ ^ (cF + 31) := by ring
      _ ≤ sc.T := h_eq_hyp_7168
  have h_cont_hyp_88 : ArtinGaloisNs1314 cF sc g sc.T := AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_prop_lem_716 hW (by omega)
  have h_cont_hyp_150 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hB1 (by omega)).trans hG
  have matrix_eq_zero_lem_168 : ∀ (b : ℕ → ℝ → ℝ≥0) (m : ℕ) [NeZero m], ConvexMeasureNs1910 sc.n b → g.CoreArithmeticNs2604 b → (∀ j μ, b j μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ m → Real.log m ≤ ((cF + 30 : ℕ) : ℝ) * Θ →
      Nonempty (w.ConvexMeasureNs1206 sc m b) :=
    fun b m _ hb h_mem_hyp_1824 hle hm hl => hF w sc g h_cont_hyp_88 h_cont_hyp_150 he h_mem_hyp_2884 b m hb h_mem_hyp_1824 hle hm (hl.trans h_abs_le_hyp_20)
  haveI : NeZero q := ⟨polynomial_rings_eq_lem_1442.ne'⟩
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  haveI : NeZero q₀ := ⟨h_ne_hyp_298.ne'⟩
  refine ⟨q', q, Q', Q, q₀, ⟨h_ne_zero_hyp_1986.ne'⟩, inferInstance, ⟨h_lt_hyp_2238.ne'⟩, inferInstance, inferInstance,
    h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170, h_log_le_hyp_540, h_lt_hyp_74, h_mem_hyp_1610,
    matrix_eq_zero_lem_168 _ q (convex_measure_le_lem_1302 g hf) (convex_measure_eq_lem_4578 g f) (prime_ne_zero_lem_22 g f) h_le_hyp_10526 polynomial_rings_mem_of_mvpoly_poly_lem_170, ?_, ?_, ?_⟩
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := convex_measure_le_lem_64 g f hf ((α.2 : ℕ) < k)
    exact matrix_eq_zero_lem_168 (IsConvexMeasureLtPred32 g f r k α) Q hs ho hl h_eq_hyp_7572 h_lt_hyp_74
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := convex_measure_le_lem_64 g f hf (r - k < (α.2 : ℕ))
    exact matrix_eq_zero_lem_168 (IsZmodLtPred12 g f r (r - k) α) Q hs ho hl h_eq_hyp_7572 h_lt_hyp_74
  · exact ⟨fun α => Classical.choice (matrix_eq_zero_lem_168 (IsConvexMeasureLePred42 r k g f α) q₀ (convex_measure_prop_lem_1556 k g hf α)
      (prime_le_lem_42 r k g f α) (convex_measure_le_lem_1416 hr hk g f α) h_step_hyp_43824 h_mem_hyp_1610)⟩

end ArtinDedekindLSeries.Full.ConvexMeasureNs1958
