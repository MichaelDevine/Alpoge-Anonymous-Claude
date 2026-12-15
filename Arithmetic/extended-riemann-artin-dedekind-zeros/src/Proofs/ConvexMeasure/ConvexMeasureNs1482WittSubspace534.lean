module
public import Proofs.ConvexMeasure.CoreArithmeticNs3406ConvexMeasureLe
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Proofs.ConvexMeasure.ConvexMeasureNs1482PolynomialRingsMem

@[expose] public section

open MeasureTheory
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1482

def wittSubspaceDef_534 (t lam μ : ℝ) : ℝ := 2 * min 1 (μ / t) - 2 * μ / lam - 1

def core_arithmetic_eq_lem_17920 (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : ℝ := if i < j ∧ μ ∈ Set.Ioo lo hi then 1 else 0

def IsConvexMeasureLePred22 (j : ℕ) (de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL : ℝ) (i : ℕ) (μ : ℝ) : ℝ :=
  max (min (4 * (CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504 μ) e ((4 * j + 2) ^ 3) i - CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j)) 1 +
      min (20 / de * CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106 μ) e ((4 * j + 2) ^ 3) i) 1 +
      min (20 / de * CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 h_step_hyp_60490 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0

theorem convex_measure_le_lem_2684 {t lam μ : ℝ} (val_fld_4140 : 0 < lam) (hμ : 0 ≤ μ) : wittSubspaceDef_534 t lam μ ≤ 1 := by
  unfold wittSubspaceDef_534
  have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ 2 * μ / lam := div_nonneg (by linarith) val_fld_4140.le
  linarith

theorem measurable_le_lem_30 (t lam : ℝ) : Measurable (wittSubspaceDef_534 t lam) := by
  unfold wittSubspaceDef_534
  exact (((measurable_const.min (measurable_id.div_const t)).const_mul 2).sub
    ((measurable_id.const_mul 2).div_const lam)).sub measurable_const

theorem convex_measure_le_lem_2698 {t lam μ : ℝ} (ht : 0 < t) (core_arithmetic_prop_lem_1342 : t ≤ lam) (hμ : μ ≤ 0) : wittSubspaceDef_534 t lam μ ≤ -1 := by
  unfold wittSubspaceDef_534
  have val_fld_4140 : 0 < lam := ht.trans_le core_arithmetic_prop_lem_1342
  have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
  have h2 : μ / t ≤ μ / lam := by
    rw [div_le_div_iff₀ ht val_fld_4140]
    nlinarith
  have h3 : 2 * μ / lam = 2 * (μ / lam) := by ring
  linarith

theorem abs_le_lem_2130 {t lam : ℝ} (ht : 0 < t) (core_arithmetic_prop_lem_1342 : t ≤ lam) (μ : ℝ) : wittSubspaceDef_534 t lam μ ≤ 1 := by
  rcases le_total 0 μ with hμ | hμ
  · exact convex_measure_le_lem_2684 (ht.trans_le core_arithmetic_prop_lem_1342) hμ
  · linarith [convex_measure_le_lem_2698 ht core_arithmetic_prop_lem_1342 hμ]

theorem convex_measure_le_lem_2956 {lo hi t lam : ℝ} {N : ℕ} (hN : 0 < N) (hlo : 0 < lo) (ht : 0 < t) (h_le_hyp_8578 : t ≤ lo)
    (val_fld_4140 : 8 * N * hi ≤ lam) {μ : ℝ} (hμ : μ ∈ Set.Icc lo hi) : 1 - 1 / (4 * N) ≤ wittSubspaceDef_534 t lam μ := by
  obtain ⟨hμ1, h_le_hyp_15306⟩ := hμ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hhi : 0 < hi := by linarith
  have h_le_hyp_11608 : 0 < lam := by nlinarith
  have artin_galois_exists_of_submodule_matrix_lem : min 1 (μ / t) = 1 := by
    apply min_eq_left
    rw [le_div_iff₀ ht]
    linarith
  unfold wittSubspaceDef_534
  rw [artin_galois_exists_of_submodule_matrix_lem]
  have key : 2 * μ / lam ≤ 1 / (4 * N) := by
    rw [div_le_div_iff₀ h_le_hyp_11608 (by positivity)]
    nlinarith
  linarith

theorem convex_measure_le_lem_1012 {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (ht : 0 < t) (h_le_hyp_8578 : t ≤ lo)
    (val_fld_4140 : lam = 2 * hi) :
    (∀ μ, hi ≤ μ → wittSubspaceDef_534 t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc lo (hi * (1 - de)), de ≤ wittSubspaceDef_534 t lam μ := by
  have hhi : 0 < hi := hlo.trans hlh
  have hq : ∀ μ, 2 * μ / lam = μ / hi := by
    intro μ
    rw [val_fld_4140]
    field_simp
  refine ⟨fun μ hμ => ?_, fun μ hμ => ?_⟩
  · unfold wittSubspaceDef_534
    have h1 : min 1 (μ / t) ≤ 1 := min_le_left _ _
    have h2 : 1 ≤ μ / hi := by rw [le_div_iff₀ hhi]; linarith
    rw [hq]
    linarith
  · obtain ⟨hμ1, h_le_hyp_15306⟩ := hμ
    have artin_galois_exists_of_submodule_matrix_lem : min 1 (μ / t) = 1 := by
      apply min_eq_left
      rw [le_div_iff₀ ht]
      linarith
    unfold wittSubspaceDef_534
    rw [artin_galois_exists_of_submodule_matrix_lem, hq]
    have h2 : μ / hi ≤ 1 - de := by rw [div_le_iff₀ hhi]; linarith
    linarith

theorem convex_measure_le_lem_3810 {lo hi de t lam : ℝ} (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_lt_hyp_1444 : de ≤ 1 / 10)
    (ht : 0 < t) (core_arithmetic_prop_lem_1342 : t < lam) (heq : 2 * lo * (1 / t - 1 / lam) = 1) (val_fld_4140 : 8 * hi ≤ lam) :
    (∀ μ, 0 ≤ μ → μ ≤ lo → wittSubspaceDef_534 t lam μ ≤ 0) ∧ ∀ μ ∈ Set.Icc (lo * (1 + de)) hi, de / 6 ≤ wittSubspaceDef_534 t lam μ := by
  have h_le_hyp_11608 : 0 < lam := ht.trans core_arithmetic_prop_lem_1342
  have hhi : 0 < hi := hlo.trans hlh
  have key : ∀ μ, 2 * (μ / t) - 2 * μ / lam = μ / lo := by
    intro μ
    have e1 : 2 * (μ / t) - 2 * μ / lam = μ / lo * (2 * lo * (1 / t - 1 / lam)) := by
      field_simp
    rw [e1, heq, mul_one]
  refine ⟨fun μ hμ0 hμ => ?_, fun μ hμ => ?_⟩
  · unfold wittSubspaceDef_534
    have h1 : min 1 (μ / t) ≤ μ / t := min_le_right _ _
    have h2 := key μ
    have h3 : μ / lo ≤ 1 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  · obtain ⟨hμ1, h_le_hyp_15306⟩ := hμ
    unfold wittSubspaceDef_534
    rcases le_total 1 (μ / t) with h | h
    · rw [min_eq_left h]
      have h2 : 2 * μ / lam ≤ 1 / 4 := by
        rw [div_le_iff₀ h_le_hyp_11608]
        linarith
      linarith
    · rw [min_eq_right h]
      have h2 := key μ
      have h3 : 1 + de ≤ μ / lo := by rw [le_div_iff₀ hlo]; linarith
      linarith

theorem convex_measure_le_lem_3470 {t lam e : ℝ} (ht : 0 < t) (core_arithmetic_prop_lem_1342 : t ≤ lam) (he : 0 ≤ e) (N i : ℕ) (μ : ℝ) :
    CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 t lam μ) e N i ≤ CoreArithmeticNs3406.card_exists_lem_2 1 0 N i := by
  rcases le_total 0 (wittSubspaceDef_534 t lam μ) with hγ | hγ
  · have h1 := (CoreArithmeticNs3406.convex_measure_le_lem_1630 hγ he N i).2
    have h2 := abs_le_lem_2130 ht core_arithmetic_prop_lem_1342 μ
    have h3 := CoreArithmeticNs3406.convex_measure_le_lem_2340 1 0 N i
    nlinarith
  · rw [CoreArithmeticNs3406.measurable_eq_zero_lem_4 hγ he N]
    exact CoreArithmeticNs3406.convex_measure_le_lem_2340 1 0 N i

theorem measurable_eq_zero_lem_14 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N i : ℕ) : CoreArithmeticNs3406.card_exists_lem_2 γ e N i = 0 := by
  rw [CoreArithmeticNs3406.measurable_eq_zero_lem_4 hγ he N]
  rfl

theorem measurable_eq_lem_246 (j : ℕ) (de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL : ℝ) (i : ℕ) :
    Measurable fun μ => IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ := by
  have hH := CoreArithmeticNs3406.measurable_eq_lem_224 (measurable_le_lem_30 coreArithmeticDef_228 coreArithmeticDef_2504) e ((4 * j + 2) ^ 3) i
  have hU := CoreArithmeticNs3406.measurable_eq_lem_224 (measurable_le_lem_30 h_mem_hyp_1832 h_eq_hyp_106) e ((4 * j + 2) ^ 3) i
  have hL := CoreArithmeticNs3406.measurable_eq_lem_224 (measurable_le_lem_30 h_step_hyp_60490 lL) e ((4 * j + 2) ^ 3) i
  simp only [IsConvexMeasureLePred22]
  refine Measurable.max ?_ measurable_const
  refine Measurable.sub ?_ measurable_const
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · exact Measurable.min ((hH.sub measurable_const).const_mul 4) measurable_const
  · exact Measurable.min (hU.const_mul _) measurable_const
  · exact Measurable.min (hL.const_mul _) measurable_const

theorem measurable_le_lem_8 (j : ℕ) (lo hi : ℝ) (i : ℕ) : Measurable fun μ => core_arithmetic_eq_lem_17920 j lo hi i μ := by
  unfold core_arithmetic_eq_lem_17920
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hij : i < j
  · simp only [hij, true_and]
    exact measurableSet_Ioo
  · simp [hij]

theorem convex_measure_le_lem_3132 (j : ℕ) (lo hi : ℝ) (i : ℕ) (μ : ℝ) : 0 ≤ core_arithmetic_eq_lem_17920 j lo hi i μ ∧ core_arithmetic_eq_lem_17920 j lo hi i μ ≤ 1 := by
  unfold core_arithmetic_eq_lem_17920
  split_ifs <;> norm_num

theorem convex_measure_eq_lem_1944 (j : ℕ) (de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL : ℝ) (i : ℕ) (μ : ℝ) :
    IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ = polynomial_rings_mem_lem_2 (4 * (CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504 μ) e ((4 * j + 2) ^ 3) i - CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j))
      (20 / de * CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106 μ) e ((4 * j + 2) ^ 3) i) (20 / de * CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 h_step_hyp_60490 lL μ) e ((4 * j + 2) ^ 3) i) := rfl

theorem convex_measure_le_lem_422 {lo hi de e : ℝ} (j : ℕ) (hlo : 0 < lo) (hlh : lo < hi) (hde : 0 < de) (h_lt_hyp_1444 : de ≤ 1 / 10)
    (he : 0 ≤ e) (matrix_linear_eq_zero_lem_1192 : e ≤ de / (50 * ((4 * j + 2) ^ 3 : ℕ))) {coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL : ℝ}
    (hH : 0 < coreArithmeticDef_228 ∧ coreArithmeticDef_228 ≤ lo ∧ 8 * ((4 * j + 2) ^ 3 : ℕ) * hi ≤ coreArithmeticDef_2504) (hU : 0 < h_mem_hyp_1832 ∧ h_mem_hyp_1832 ≤ lo ∧ h_eq_hyp_106 = 2 * hi)
    (hL : 0 < h_step_hyp_60490 ∧ h_step_hyp_60490 < lL ∧ 2 * lo * (1 / h_step_hyp_60490 - 1 / lL) = 1 ∧ 8 * hi ≤ lL) :
    (∀ i μ, 0 ≤ IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ ∧ IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ ≤ core_arithmetic_eq_lem_17920 j lo hi i μ) ∧
      (∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ = 1) ∧
      (∀ i, IntegrableOn (fun μ => (IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ - core_arithmetic_eq_lem_17920 j lo hi i μ) ^ 2 / μ) (Set.Ioi 0)) ∧
      ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ - core_arithmetic_eq_lem_17920 j lo hi i μ) ^ 2 / μ ≤
        3 * j * de := by
  obtain ⟨h_step_hyp_11214, h_step_hyp_13178, hlH⟩ := hH
  obtain ⟨htU, h_step_hyp_31938, h_le_hyp_14004⟩ := hU
  obtain ⟨h_step_hyp_16722, h_step_hyp_39954, heqL, h_step_hyp_45838⟩ := hL
  have hhi : 0 < hi := hlo.trans hlh
  have h_le_hyp_1950 : (0 : ℝ) < ((4 * j + 2) ^ 3 : ℕ) := by positivity
  have hN1 : (1 : ℝ) ≤ ((4 * j + 2) ^ 3 : ℕ) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have h_log_le_hyp_144 : coreArithmeticDef_228 ≤ coreArithmeticDef_2504 := by nlinarith
  have h_log_le_hyp_854 : h_mem_hyp_1832 ≤ h_eq_hyp_106 := by rw [h_le_hyp_14004]; linarith
  have hw0 : ∀ k, 0 ≤ CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) k := fun k => CoreArithmeticNs3406.convex_measure_le_lem_2340 1 0 _ k
  have hwa : Antitone (CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3)) := CoreArithmeticNs3406.convex_measure_le_lem_1464 le_rfl _
  have hwq : ∀ k, CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) k ≤ ((4 * j + 2) ^ 3 : ℕ) / 4 :=
    fun k => CoreArithmeticNs3406.convex_measure_le_lem_4164 le_rfl le_rfl _ k
  have h_step_hyp_18508 : ∀ i < j, 1 / 2 ≤ CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i - CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
    fun i hi => CoreArithmeticNs3406.core_arithmetic_le_lem_1528 j hi
  have heN : e * ((4 * j + 2) ^ 3 : ℕ) ≤ de / 50 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 50 * ((4 * j + 2) ^ 3 : ℕ))).1 matrix_linear_eq_zero_lem_1192
    nlinarith
  have det_ne_zero_lem_124 : ∀ i μ, 0 ≤ IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ ∧ IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ ≤ core_arithmetic_eq_lem_17920 j lo hi i μ := by
    intro i μ
    rw [convex_measure_eq_lem_1944]
    refine ⟨convex_measure_le_lem_4320 _ _ _, ?_⟩
    unfold core_arithmetic_eq_lem_17920
    split_ifs with hc
    · exact convex_measure_le_lem_4146 _ _ _
    · by_cases hij : i < j
      · have hn : μ ∉ Set.Ioo lo hi := fun h => hc ⟨hij, h⟩
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hn
        rcases hn with h | h
        · rcases le_total 0 μ with h0 | h0
          · have hg := (convex_measure_le_lem_3810 hlo hlh hde h_lt_hyp_1444 h_step_hyp_16722 h_step_hyp_39954 heqL h_step_hyp_45838).1 μ h0 h
            refine convex_measure_le_lem_4354 _ _ ?_
            rw [measurable_eq_zero_lem_14 hg he, mul_zero]
          · have hg := convex_measure_le_lem_2698 h_step_hyp_16722 h_step_hyp_39954.le h0
            refine convex_measure_le_lem_4354 _ _ ?_
            rw [measurable_eq_zero_lem_14 (by linarith) he, mul_zero]
        · have hg := (convex_measure_le_lem_1012 (de := de) hlo hlh htU h_step_hyp_31938 h_le_hyp_14004).1 μ h
          refine convex_measure_le_lem_1020 _ ?_ _
          rw [measurable_eq_zero_lem_14 hg he, mul_zero]
      · have h1 := convex_measure_le_lem_3470 h_step_hyp_11214 h_log_le_hyp_144 he ((4 * j + 2) ^ 3) i μ
        have h2 : CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i ≤ CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j := hwa (not_lt.1 hij)
        refine convex_measure_le_lem_346 ?_ _ _
        linarith
  have h_step_hyp_17444 : ∀ i < j, ∀ μ ∈ Set.Icc (lo * (1 + de)) (hi * (1 - de)), IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ = 1 := by
    intro i hij μ hμ
    obtain ⟨hμ1, h_le_hyp_15306⟩ := hμ
    have h_le_hyp_494 : lo ≤ μ := by nlinarith
    have h_le_hyp_6454 : μ ≤ hi := by nlinarith
    have hwi : 1 / 2 ≤ CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i := by
      have := h_step_hyp_18508 i hij
      have := hw0 (i + 1)
      linarith
    rw [convex_measure_eq_lem_1944]
    apply integrable_measurable_eq_zero_lem
    · have hγ := convex_measure_le_lem_2956 (N := (4 * j + 2) ^ 3) (by positivity) hlo h_step_hyp_11214 h_step_hyp_13178 hlH ⟨h_le_hyp_494, h_le_hyp_6454⟩
      have hq : 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have h_le_hyp_8336 : 0 ≤ wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504 μ := by linarith
      have hr := (CoreArithmeticNs3406.convex_measure_le_lem_1630 h_le_hyp_8336 he ((4 * j + 2) ^ 3) i).1
      have h_eq_hyp_58 : CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j ≤ CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) (i + 1) := hwa (by omega)
      have hh := h_step_hyp_18508 i hij
      have e1 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i ≤
          wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504 μ * CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : (1 - 1 / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ))) * CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i =
          CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i - CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) := by ring
      have matrix_linear_eq_lem_9940 : CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i / (4 * (((4 * j + 2) ^ 3 : ℕ) : ℝ)) ≤ 1 / 16 := by
        rw [div_le_iff₀ (by positivity)]
        have := hwq i
        nlinarith
      linarith
    · have hγ := (convex_measure_le_lem_1012 (de := de) hlo hlh htU h_step_hyp_31938 h_le_hyp_14004).2 μ ⟨h_le_hyp_494, h_le_hyp_15306⟩
      have h_le_hyp_8336 : 0 ≤ wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106 μ := by linarith
      have hr := (CoreArithmeticNs3406.convex_measure_le_lem_1630 h_le_hyp_8336 he ((4 * j + 2) ^ 3) i).1
      have e1 : de * CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i ≤ wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106 μ * CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de * (1 / 2) ≤ de * CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i := mul_le_mul_of_nonneg_left hwi hde.le
      rw [show 20 / de * CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106 μ) e ((4 * j + 2) ^ 3) i = 20 * CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106 μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
    · have hγ := (convex_measure_le_lem_3810 hlo hlh hde h_lt_hyp_1444 h_step_hyp_16722 h_step_hyp_39954 heqL h_step_hyp_45838).2 μ ⟨hμ1, h_le_hyp_6454⟩
      have h_le_hyp_8336 : 0 ≤ wittSubspaceDef_534 h_step_hyp_60490 lL μ := by linarith
      have hr := (CoreArithmeticNs3406.convex_measure_le_lem_1630 h_le_hyp_8336 he ((4 * j + 2) ^ 3) i).1
      have e1 : de / 6 * CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i ≤ wittSubspaceDef_534 h_step_hyp_60490 lL μ * CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_right hγ (hw0 i)
      have e2 : de / 6 * (1 / 2) ≤ de / 6 * CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i :=
        mul_le_mul_of_nonneg_left hwi (by linarith)
      rw [show 20 / de * CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 h_step_hyp_60490 lL μ) e ((4 * j + 2) ^ 3) i = 20 * CoreArithmeticNs3406.card_exists_lem_2 (wittSubspaceDef_534 h_step_hyp_60490 lL μ) e ((4 * j + 2) ^ 3) i / de by ring,
        le_div_iff₀ hde]
      linarith
  have h_integrable_hyp_24 : ∀ i, IntegrableOn (fun μ => (IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ - core_arithmetic_eq_lem_17920 j lo hi i μ) ^ 2 / μ) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ - core_arithmetic_eq_lem_17920 j lo hi i μ) ^ 2 / μ ≤ 3 * de := by
    intro i
    refine integrable_integral_le_of_measurable_lem (f := fun μ => (IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ - core_arithmetic_eq_lem_17920 j lo hi i μ) ^ 2) hlo hlh hde h_lt_hyp_1444
      (((measurable_eq_lem_246 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i).sub (measurable_le_lem_8 j lo hi i)).pow_const 2) ?_ ?_ ?_
    · intro μ _
      obtain ⟨h0, h1⟩ := det_ne_zero_lem_124 i μ
      obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := convex_measure_le_lem_3132 j lo hi i μ
      have core_arithmetic_exists_lem_828 : 0 ≤ core_arithmetic_eq_lem_17920 j lo hi i μ - IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ := by linarith
      have core_arithmetic_eq_lem_3242 : core_arithmetic_eq_lem_17920 j lo hi i μ - IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ ≤ 1 := by linarith
      refine ⟨sq_nonneg _, ?_⟩
      nlinarith
    · intro μ _ hμ
      have polynomial_rings_eq_lem_496 : core_arithmetic_eq_lem_17920 j lo hi i μ = 0 := by
        unfold core_arithmetic_eq_lem_17920
        rw [if_neg fun h => hμ h.2]
      obtain ⟨h0, h1⟩ := det_ne_zero_lem_124 i μ
      rw [polynomial_rings_eq_lem_496] at h1
      show (IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ - core_arithmetic_eq_lem_17920 j lo hi i μ) ^ 2 = 0
      rw [polynomial_rings_eq_lem_496, le_antisymm h1 h0]
      norm_num
    · intro μ hμ
      obtain ⟨hμ1, h_le_hyp_15306⟩ := hμ
      show (IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ - core_arithmetic_eq_lem_17920 j lo hi i μ) ^ 2 = 0
      by_cases hij : i < j
      · have hIoo : μ ∈ Set.Ioo lo hi := ⟨by nlinarith, by nlinarith⟩
        have hb1 : core_arithmetic_eq_lem_17920 j lo hi i μ = 1 := by
          unfold core_arithmetic_eq_lem_17920
          rw [if_pos ⟨hij, hIoo⟩]
        rw [hb1, h_step_hyp_17444 i hij μ ⟨hμ1, h_le_hyp_15306⟩]
        norm_num
      · have polynomial_rings_eq_lem_496 : core_arithmetic_eq_lem_17920 j lo hi i μ = 0 := by
          unfold core_arithmetic_eq_lem_17920
          rw [if_neg fun h => hij h.1]
        obtain ⟨h0, h1⟩ := det_ne_zero_lem_124 i μ
        rw [polynomial_rings_eq_lem_496] at h1
        rw [polynomial_rings_eq_lem_496, le_antisymm h1 h0]
        norm_num
  refine ⟨det_ne_zero_lem_124, h_step_hyp_17444, fun i => (h_integrable_hyp_24 i).1, ?_⟩
  calc ∑ i ∈ Finset.range j, ∫ μ in Set.Ioi (0 : ℝ), (IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ - core_arithmetic_eq_lem_17920 j lo hi i μ) ^ 2 / μ
      ≤ ∑ _i ∈ Finset.range j, 3 * de := Finset.sum_le_sum fun i _ => (h_integrable_hyp_24 i).2
    _ = 3 * j * de := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end AnalyticZeroFree.ConvexMeasureNs1482
