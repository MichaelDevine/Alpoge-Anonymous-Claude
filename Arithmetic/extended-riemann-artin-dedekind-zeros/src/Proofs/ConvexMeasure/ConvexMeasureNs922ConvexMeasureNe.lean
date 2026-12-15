module
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogExists26
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.CoreArithmetic.ConvexMeasureNs922LogLe1206

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

private theorem convex_measure_ne_zero_of_cont_mono_lem {n m : ℕ} {g : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} {f : ℝ≥0 → ℝ≥0}
    (hf : Continuous f) (hmono : Monotone f) (h0 : f 0 = 0) (hle : ∀ x, f x ≤ x) (hmn : m ≤ n)
    (ha : ConvexMeasureNs1910 m a) (polynomial_rings_lt_lem_106 : ∀ j μ, a j μ ≤ 1) (hon : g.CoreArithmeticNs2604 a) :
    ConvexMeasureNs1910 m (fun j μ => f (a j μ)) ∧ ConvexMeasureNs1910 n (fun j μ => f (a j μ)) ∧ (∀ j μ, f (a j μ) ≤ 1) ∧
      g.CoreArithmeticNs2604 (fun j μ => f (a j μ)) ∧ ∀ j μ, f (a j μ) ≠ 0 → a j μ ≠ 0 := by
  have hs : ConvexMeasureNs1910 m (fun j μ => f (a j μ)) := by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
    refine ⟨fun j => hf.measurable.comp (hm j), ⟨f B, fun j μ => hmono (hB j μ)⟩,
      fun j μ => hmono (hd j μ), fun j hj => ?_⟩
    funext μ
    simp [hz j hj, h0]
  refine ⟨hs, ⟨hs.1, hs.2.1, hs.2.2.1, fun j hj => hs.2.2.2 j (hmn.trans hj)⟩,
    fun j μ => (hle _).trans (polynomial_rings_lt_lem_106 j μ),
    ⟨fun j i hi μ hμ μ' hμ' => congrArg f (hon.1 j i hi μ hμ μ' hμ'),
      fun j μ hμ => by simp only [hon.2 j μ hμ, h0]⟩,
    fun j μ h h' => h (by rw [h', h0])⟩

private theorem convex_measure_exists_lem_230 {x : ℝ} (hx : 1 ≤ x) : ∃ k : ℕ, x ≤ 2 ^ k ∧ (2 : ℝ) ^ k ≤ 2 * x := by
  classical
  have hex : ∃ k : ℕ, x ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases h : Nat.find hex with _ | k
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ k < x := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

private theorem convex_measure_le_lem_3850 {q' : ℕ} (hq' : ∃ e' : ℕ, q' = 2 ^ e') {X A : ℝ} (hX : 1 ≤ X)
    (hA : 1 ≤ A) (h : 2 * X * A ≤ q') :
    ∃ d : ℕ, 0 < d ∧ d ∣ q' ∧ X ≤ d ∧ (d : ℝ) * A ≤ q' := by
  obtain ⟨e', rfl⟩ := hq'
  obtain ⟨k, schemes_curves_mem_lem_272, core_arithmetic_eq_lem_1694⟩ := convex_measure_exists_lem_230 hX
  push_cast at h
  have h_step_hyp_31534 : 2 * X ≤ 2 * X * A := le_mul_of_one_le_right (by linarith) hA
  refine ⟨2 ^ k, by positivity, ?_, by exact_mod_cast schemes_curves_mem_lem_272, ?_⟩
  · apply Nat.pow_dvd_pow
    have hk : (2 : ℝ) ^ k ≤ 2 ^ e' := by linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hk
  · push_cast
    have h_ne_zero_hyp_1368 : 0 ≤ A := by linarith
    calc (2 : ℝ) ^ k * A ≤ 2 * X * A := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_1694 h_ne_zero_hyp_1368
      _ ≤ 2 ^ e' := h

private theorem convex_measure_le_lem_2084 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have val_fld_2864 : 0 ≤ T := le_trans (by positivity) hT
  obtain ⟨x, h_step_hyp_6264⟩ : ∃ x : ℝ, x = T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← h_step_hyp_6264]
  have hx0 : 0 ≤ x := h_step_hyp_6264 ▸ Real.rpow_nonneg val_fld_2864 _
  have hx : T = x ^ (1000 : ℕ) := by
    rw [h_step_hyp_6264, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864]
    norm_num
  have h_le_hyp_7894 : 4 ≤ x := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 : x ^ (1000 : ℕ) < 4 ^ (1000 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : (4 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (5000 : ℕ) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) 1000).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact (h1.trans_le (h2.trans hT)).ne hx.symm
  have h3 : x ^ 2 ≤ x ^ (1000 : ℕ) := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : 4 * x ≤ x ^ 2 := by nlinarith
  linarith

theorem exp_exists_lem_12 (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g → ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
      ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → ConvexMeasureNs1910 m a → (∀ j μ, a j μ ≤ 1) → g.CoreArithmeticNs2604 a →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ 2 * (1 - 1 / sc.T) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i) →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.ConvexMeasureNs1206 sc q' a) (J' : w.ConvexMeasureNs1206 sc q' fun m μ => a m μ - 1 / 2),
      MatrixLinearExpansionNs (card_prop_lem_8 (1 / 2) J.toArtinGaloisNs814.toConvexMeasureNs1988) J'.toArtinGaloisNs814.toConvexMeasureNs1988 (ConvexMeasureNs1482.tendstoDef sc 4) := by
  obtain ⟨cH, hH⟩ := ArtinDedekindLSeries.ConvexMeasureNs1482.log_exists_lem_26
  obtain ⟨cG, hG⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_10 h_step_hyp_10084
  refine ⟨cG, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 h_step_hyp_10084 ce
  obtain ⟨cc, hcF, h_step_hyp_4736, h_step_hyp_48100⟩ : ∃ cc : ℕ, cF ≤ cc ∧ cG + cH + 1 ≤ cc ∧ 10 ≤ cc :=
    ⟨max (max cF (cG + cH + 1)) 10, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have polyCoeffSumDef_2 : cG ≤ cc := by omega
  refine ⟨cc, ?_⟩
  intro w sc g hR hW h_cont_hyp_150 h_step_hyp_56632 he a m hm ha polynomial_rings_lt_lem_106 hon l L h_step_hyp_45838 matrix_linear_eq_lem_5150 h_le_hyp_860 q q' _ _ h_step_hyp_10696 h_card_le_hyp_322 diff_on_diff_exists_lem_8 h_step_hyp_36228 J J'
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 ≤ sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_le_hyp_2972 : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) hW.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_step_hyp_14712 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left val_fld_2864 h_le_hyp_2972
  have h_step_hyp_11512 := log_le_lem_1206 sc
  have h_le_hyp_8340 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_lt_hyp_922 : 0 ≤ sc.Y ^ sc.n := by linarith
  have h_lt_hyp_424 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (by norm_num) (by linarith) m).trans (pow_le_pow_right₀ (by linarith) hm)
  have h_le_hyp_10924 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_hyp_14350 : 0 ≤ Real.log q' := Real.log_nonneg h_le_hyp_10924
  have hlq : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have h_step_hyp_47216 := convex_measure_le_lem_2084 h_step_hyp_56632.1
  have h_log_hyp_70 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_le_hyp_516 : Real.log q' ≤ sc.T / 4 := by linarith
  have h_log_le_hyp_764 : Real.log q ≤ sc.T := by linarith
  have h_log_le_hyp_1090 : Real.log q' ≤ sc.T := by linarith
  have h_le_hyp_11798 : (2 : ℝ) ^ m * sc.T ^ cc ≤ q' :=
    calc (2 : ℝ) ^ m * sc.T ^ cc ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ cc :=
          mul_le_mul h_lt_hyp_424 (pow_le_pow_left₀ val_fld_2864 h_step_hyp_14712 cc) (by positivity) h_lt_hyp_922
      _ ≤ q' := h_step_hyp_36228
  have h_ne_zero_hyp_2010 : sc.T ^ 10 ≤ (q' : ℝ) :=
    calc sc.T ^ 10 ≤ sc.T ^ cc := pow_le_pow_right₀ val_fld_5822 h_step_hyp_48100
      _ ≤ (2 : ℝ) ^ m * sc.T ^ cc := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ q' := h_le_hyp_11798
  have h_step_hyp_25678 : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ q' * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ val_fld_5822)
    linarith
  have h_eq_hyp_6042 : ((q * q' : ℕ) : ℝ) = (q : ℝ) * q' := by push_cast; ring
  have h_le_hyp_2680 : (q' : ℝ) ≤ ((q * q' : ℕ) : ℝ) := by
    rw [h_eq_hyp_6042]; exact le_mul_of_one_le_left (by linarith) polynomial_rings_eq_lem_774
  have hQ₂ : (q : ℝ) * sc.T ^ 10 ≤ ((q * q' : ℕ) : ℝ) := by
    rw [h_eq_hyp_6042]; exact mul_le_mul_of_nonneg_left h_ne_zero_hyp_2010 (by linarith)
  have h_log_hyp_436 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_eq_hyp_6042, Real.log_mul (lt_of_lt_of_le one_pos polynomial_rings_eq_lem_774).ne' (lt_of_lt_of_le one_pos h_le_hyp_10924).ne']
    linarith
  have h_log_hyp_298 : Real.log ((q * q' : ℕ) : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_58720 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], ConvexMeasureNs1910 sc.n b → g.CoreArithmeticNs2604 b →
      (∀ j μ, b j μ ≤ 1) → (q' : ℝ) ≤ Q → Real.log Q ≤ sc.T → Nonempty (w.ConvexMeasureNs1206 sc Q b) := by
    intro b Q _ hb hbt hb1 hQ h_le_hyp_7830
    exact hF w sc g (combinatorics_graph_prop_lem_716 hcF hW) ((pow_le_pow_right₀ h_mem_hyp_3552 hcF).trans h_cont_hyp_150) he hR.1.2 b Q hb hbt hb1
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 hcF) h_lt_hyp_922).trans (h_step_hyp_36228.trans hQ)) h_le_hyp_7830
  have h_step_hyp_7310 : ∀ (b : ℕ → ℝ → ℝ≥0) (Q : ℕ) [NeZero Q], ConvexMeasureNs1910 m b → (∀ j μ, b j μ ≤ 1) →
      g.CoreArithmeticNs2604 b → (∀ j μ, b j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i) →
      (2 : ℝ) ^ m * sc.T ^ cG ≤ Q → Real.log Q ≤ sc.T / 4 →
      ∃ ζ : ArtinDedekindLSeries.ZmodLogZmodStruct w sc Q b, ArtinDedekindLSeries.ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro b Q _ hb hb1 hbt hbw hQ h_le_hyp_7830
    exact hG w sc g hR ((pow_le_pow_right₀ h_mem_hyp_3552 polyCoeffSumDef_2).trans h_cont_hyp_150) 2 Nat.prime_two
      (by exact_mod_cast (show (2 : ℝ) ≤ sc.T by linarith)) l L h_step_hyp_45838 (by exact_mod_cast matrix_linear_eq_lem_5150) b m hm hb hb1
      hbt hbw Q (by exact_mod_cast hQ) h_le_hyp_7830
  have h_step_hyp_11282 : ConvexMeasureNs1910 sc.n a := ⟨ha.1, ha.2.1, ha.2.2.1, fun j hj => ha.2.2.2 j (hm.trans hj)⟩
  obtain ⟨h_step_hyp_29142, h_step_hyp_59218, h_step_hyp_41776, h_step_hyp_12638, h_step_hyp_51138⟩ := convex_measure_ne_zero_of_cont_mono_lem (n := sc.n)
    (f := fun x : ℝ≥0 => min x (1 / 2)) (by fun_prop) (fun x y h => min_le_min_right _ h)
    (min_eq_left zero_le) (fun x => min_le_left _ _) hm ha polynomial_rings_lt_lem_106 hon
  obtain ⟨-, h_step_hyp_35046, h_step_hyp_48852, h_step_hyp_17920, -⟩ := convex_measure_ne_zero_of_cont_mono_lem (n := sc.n)
    (f := fun x : ℝ≥0 => x - 1 / 2) (by fun_prop) (fun x y h => tsub_le_tsub_right h _)
    (zero_tsub _) (fun x => tsub_le_self) hm ha polynomial_rings_lt_lem_106 hon
  have h_step_hyp_24620 : ∀ x : ℝ≥0, (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ x := by
    intro x
    calc (1 / 2 : ℝ≥0) * (x + min x (1 / 2)) ≤ (1 / 2 : ℝ≥0) * (x + x) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_left _ _)) zero_le
      _ = x := by rw [← two_mul, ← mul_assoc]; norm_num
  obtain ⟨h_step_hyp_22978, h_step_hyp_42212, h_step_hyp_32132, h_step_hyp_25190, h_step_hyp_56648⟩ := convex_measure_ne_zero_of_cont_mono_lem (n := sc.n)
    (f := fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x (1 / 2))) (by fun_prop)
    (fun x y h => mul_le_mul_of_nonneg_left (add_le_add h (min_le_min_right _ h)) zero_le)
    (by show (1 / 2 : ℝ≥0) * (0 + min 0 (1 / 2)) = 0; rw [min_eq_left zero_le]; simp) h_step_hyp_24620
    hm ha polynomial_rings_lt_lem_106 hon
  have h_eq_hyp_3780 : ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))) =
      fun j μ => (1 / 2 : ℝ≥0) * (a j μ + min (a j μ) (1 / 2)) := rfl
  have hX1 : (1 : ℝ) ≤ 2 ^ m * sc.T ^ cG :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ val_fld_5822)
  have h_step_hyp_34568 : 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH ≤ q' := by
    have h1 : sc.T ^ (cG + cH + 1) ≤ sc.T ^ cc := pow_le_pow_right₀ val_fld_5822 h_step_hyp_4736
    have h2 : sc.T ^ (cG + cH + 1) = sc.T ^ cG * sc.T ^ cH * sc.T := by rw [pow_succ, pow_add]
    have h3 : 0 ≤ sc.T ^ cG * sc.T ^ cH := by positivity
    have h5 : sc.T ^ cG * sc.T ^ cH * 2 ≤ sc.T ^ cG * sc.T ^ cH * sc.T :=
      mul_le_mul_of_nonneg_left (by linarith) h3
    have core_arithmetic_eq_lem_23628 : 2 * (sc.T ^ cG * sc.T ^ cH) ≤ sc.T ^ cc := by linarith
    calc 2 * ((2 : ℝ) ^ m * sc.T ^ cG) * sc.T ^ cH = 2 ^ m * (2 * (sc.T ^ cG * sc.T ^ cH)) := by ring
      _ ≤ 2 ^ m * sc.T ^ cc := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_23628 (by positivity)
      _ ≤ q' := h_le_hyp_11798
  obtain ⟨d, core_arithmetic_exists_lem_828, h_diff_hyp_96, h_mem_hyp_2866, h_sum_le_hyp_20⟩ := convex_measure_le_lem_3850 h_step_hyp_10696 hX1 (one_le_pow₀ val_fld_5822) h_step_hyp_34568
  have : NeZero d := ⟨core_arithmetic_exists_lem_828.ne'⟩
  have : NeZero (q * q') := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne q')⟩
  have h_le_hyp_5646 : (d : ℝ) ≤ q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)) h_sum_le_hyp_20
  have h_le_hyp_14666 : (2 : ℝ) ^ m * sc.T ^ cG ≤ q' := h_mem_hyp_2866.trans h_le_hyp_5646
  have h_log_le_hyp_836 : Real.log d ≤ sc.T / 4 :=
    (Real.log_le_log (by exact_mod_cast core_arithmetic_exists_lem_828) h_le_hyp_5646).trans h_log_le_hyp_516
  have h_step_hyp_33380 : ∀ j μ, min (a j μ) (1 / 2 : ℝ≥0) ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.absDef_114 i :=
    fun j μ h => h_le_hyp_860 j μ (h_step_hyp_51138 j μ h)
  have h_nonempty_hyp_4 : Nonempty (w.ConvexMeasureNs1206 sc q ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0)))) := by
    rw [h_eq_hyp_3780]
    exact h_step_hyp_58720 _ q h_step_hyp_42212 h_step_hyp_25190 h_step_hyp_32132 h_step_hyp_25678 h_log_le_hyp_764
  have h_exists_hyp_64 : ∃ ζ : ArtinDedekindLSeries.ZmodLogZmodStruct w sc q' ((1 / 2 : ℝ≥0) • (a + fun j μ => min (a j μ) (1 / 2 : ℝ≥0))),
      ArtinDedekindLSeries.ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    rw [h_eq_hyp_3780]
    exact h_step_hyp_7310 _ q' h_step_hyp_22978 h_step_hyp_32132 h_step_hyp_25190 (fun j μ h => h_le_hyp_860 j μ (h_step_hyp_56648 j μ h)) h_le_hyp_14666 h_log_le_hyp_516
  exact hH (w := w) (sc := sc) (q := q') (q' := d) (Q := q) (a := a) (θ := 1 / 2) h_step_hyp_56632 (by norm_num) h_diff_hyp_96 h_sum_le_hyp_20
    h_card_le_hyp_322 h_log_hyp_70 (h_step_hyp_58720 a q h_step_hyp_11282 hon polynomial_rings_lt_lem_106 h_step_hyp_25678 h_log_le_hyp_764) (h_step_hyp_58720 _ q h_step_hyp_59218 h_step_hyp_12638 h_step_hyp_41776 h_step_hyp_25678 h_log_le_hyp_764)
    (h_step_hyp_58720 _ q h_step_hyp_35046 h_step_hyp_17920 h_step_hyp_48852 h_step_hyp_25678 h_log_le_hyp_764) (h_step_hyp_7310 _ d h_step_hyp_29142 h_step_hyp_41776 h_step_hyp_12638 h_step_hyp_33380 h_mem_hyp_2866 h_log_le_hyp_836)
    (Q₂ := q * q') hQ₂ h_log_hyp_436 (h_step_hyp_58720 a (q * q') h_step_hyp_11282 hon polynomial_rings_lt_lem_106 h_le_hyp_2680 h_log_hyp_298)
    (h_step_hyp_58720 _ (q * q') h_step_hyp_59218 h_step_hyp_12638 h_step_hyp_41776 h_le_hyp_2680 h_log_hyp_298) h_nonempty_hyp_4 h_exists_hyp_64
    (h_step_hyp_58720 _ q' h_step_hyp_59218 h_step_hyp_12638 h_step_hyp_41776 le_rfl h_log_le_hyp_1090) J J'

end ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922
