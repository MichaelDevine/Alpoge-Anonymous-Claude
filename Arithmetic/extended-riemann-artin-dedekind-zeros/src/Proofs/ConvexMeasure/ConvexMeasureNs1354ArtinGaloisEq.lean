module

public import Proofs.ArtinGalois.ArtinGaloisNs38CoreArithmeticLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ArtinGalois.ArtinGaloisNs2780ArtinGaloisEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeAdd

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs1354

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem artin_galois_eq_lem_3512 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ConvexMeasureNs188.sumDef_528 (-s) (ConvexMeasureNs188.sumDef_528 s Z) = Z := by
  unfold ConvexMeasureNs188.sumDef_528
  rw [Matrix.mulVec_mulVec, ConvexMeasureNs188.matrix_eq_lem_2174, neg_add_cancel, ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]

theorem artin_galois_eq_lem_3550 {R : Type*} [CommRing R] {r : ℕ} (s : R) (Z : Fin (r + 1) → R) :
    ConvexMeasureNs188.sumDef_528 s (ConvexMeasureNs188.sumDef_528 (-s) Z) = Z := by
  unfold ConvexMeasureNs188.sumDef_528
  rw [Matrix.mulVec_mulVec, ConvexMeasureNs188.matrix_eq_lem_2174, add_neg_cancel, ConvexMeasureNs188.matrix_ne_lem_16, Matrix.one_mulVec]

theorem convex_measure_le_lem_1214 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) : AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ ≤ 1 := by
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, AbelianHeightsNs136.IsCoreArithmeticLtPred22]
  split_ifs <;> simp

theorem convex_measure_lt_of_exp_lem_2 {β₀ η h : ℝ} {n : ℕ} {g : ℤ → ℕ} (hg : IsArtinGaloisNeZeroPred36 β₀ η n g) (hη : 0 < η) (hh : 0 < h)
    (k' : ℕ) {j : ℕ} {μ : ℝ} (coeff_ne_zero_of_val_lem : AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g k - k') h η j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, AbelianHeightsNs136.IsCoreArithmeticLtPred22] at coeff_ne_zero_of_val_lem
  by_cases hμ : 0 < μ
  swap
  · rw [if_neg hμ] at coeff_ne_zero_of_val_lem
    exact absurd rfl coeff_ne_zero_of_val_lem
  rw [if_pos hμ] at coeff_ne_zero_of_val_lem
  set x := Real.log (μ / h) / η with hx
  set k : ℤ := ⌈x⌉ - 1 with hk
  by_cases hj : j < g k - k'
  swap
  · rw [if_neg hj] at coeff_ne_zero_of_val_lem
    exact absurd rfl coeff_ne_zero_of_val_lem
  have hgk : g k ≠ 0 := by omega
  obtain ⟨core_arithmetic_exists_lem_758, h_step_hyp_62428⟩ := hg.2 k hgk
  have hgn := hg.1 k
  have hx0 : 0 < x := Int.one_le_ceil_iff.1 (by omega)
  have hx1 : x ≤ (k : ℝ) + 1 := by
    have h1 := Int.le_ceil x
    have h2 : ((⌈x⌉ : ℤ) : ℝ) = (k : ℝ) + 1 := by rw [hk]; push_cast; ring
    linarith
  have h_step_hyp_31348 : 0 < μ / h := div_pos hμ hh
  have h_step_hyp_15620 : Real.log (μ / h) = x * η := by rw [hx]; field_simp
  have h_ne_zero_hyp_608 : 0 < Real.log (μ / h) := by rw [h_step_hyp_15620]; exact mul_pos hx0 hη
  have val_fld_1682 : Real.log (μ / h) ≤ β₀ := by
    have := mul_le_mul_of_nonneg_right hx1 hη.le
    rw [h_step_hyp_15620]
    linarith
  have he := Real.exp_log h_step_hyp_31348
  refine ⟨by omega, ?_, ?_⟩
  · have h1 : 1 < μ / h := by
      rw [← he, ← Real.exp_zero]
      exact Real.exp_lt_exp.2 h_ne_zero_hyp_608
    exact (one_lt_div hh).1 h1
  · have h1 : μ / h ≤ Real.exp β₀ := by
      rw [← he]
      exact Real.exp_le_exp.2 val_fld_1682
    rw [div_le_iff₀ hh] at h1
    linarith

theorem log_prop_of_exp_lem {β₀ η : ℝ} {n m : ℕ} {g : ℤ → ℕ} (hg : IsArtinGaloisNeZeroPred36 β₀ η n g) (hη : 0 < η) (hnm : n ≤ m)
    (k' : ℕ) : (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => g k - k').ConvexMeasureSitesNs2 m 0 (artinGaloisDef_898 β₀ η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> simp
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    have := hg.1 k
    rw [if_neg (by omega)]
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22] at coeff_ne_zero_of_val_lem
    by_cases hj : j < g k - k'
    · obtain ⟨core_arithmetic_exists_lem_758, h_step_hyp_62428⟩ := hg.2 k (by omega)
      refine ⟨core_arithmetic_exists_lem_758, ?_⟩
      unfold artinGaloisDef_898
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      linarith
    · rw [if_neg hj] at coeff_ne_zero_of_val_lem
      exact absurd rfl coeff_ne_zero_of_val_lem

theorem sum_mem_lem_1166 {m : ℕ} {ι : Type} (t : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i, ConvexMeasureNs1910 m (a i)) :
    ConvexMeasureNs1910 m (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (ha i).add ih

section ConvexMeasureNs1754

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

theorem convex_measure_prop_lem_860 (r : ℕ) (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    CoreArithmeticNs1442 (n := n) f h η r β i j μ =
      ((r - (i : ℕ) : ℕ) : ℝ≥0) * AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - β.2.1) h η j μ +
        ∑ k' : Fin n, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - k') h η j μ := by
  simp only [CoreArithmeticNs1442, coreArithmeticDef_1914, artinGaloisDef_1354, sumDef_150, Finset.sum_apply]

theorem convex_measure_prop_lem_804 {β₀ : ℝ} (hw : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t)) (hη : 0 < η) (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (coeff_ne_zero_of_val_lem : CoreArithmeticNs1442 (n := n) f h η r β i j μ ≠ 0) :
    j < n ∧ h < μ ∧ μ ≤ h * Real.exp β₀ := by
  by_contra hc
  have hz : ∀ k' : ℕ, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - k') h η j μ = 0 := fun k' => by
    by_contra h'
    exact hc (convex_measure_lt_of_exp_lem_2 (hw β.1) hη hh k' h')
  apply coeff_ne_zero_of_val_lem
  rw [convex_measure_prop_lem_860]
  simp only [hz, mul_zero, Finset.sum_const_zero, add_zero]

theorem convex_measure_prop_lem_850 (β : Fin N × Fin n × Fin M) (i : Fin (core_arithmetic_le_lem_14 n + 1)) (j : ℕ) (μ : ℝ) :
    (CoreArithmeticNs1442 (n := n) f h η (core_arithmetic_le_lem_14 n) β i j μ : ℝ) ≤ 51 * n := by
  rw [convex_measure_prop_lem_860]
  have h1 := convex_measure_le_lem_1214 (fun k => f β.1 k - β.2.1) h η j μ
  have h2 : ∑ k' : Fin n, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - k') h η j μ ≤ n := by
    calc _ ≤ ∑ h_step_hyp_47710 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun k' _ => convex_measure_le_lem_1214 _ h η j μ
      _ = n := by simp
  have h3 : ((core_arithmetic_le_lem_14 n - (i : ℕ) : ℕ) : ℝ≥0) ≤ 50 * n := by
    have : core_arithmetic_le_lem_14 n - (i : ℕ) ≤ 50 * n := by unfold core_arithmetic_le_lem_14; omega
    exact_mod_cast this
  have key : ((core_arithmetic_le_lem_14 n - (i : ℕ) : ℕ) : ℝ≥0) * AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - β.2.1) h η j μ +
      ∑ k' : Fin n, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - k') h η j μ ≤ 51 * n := by
    have h5 := add_le_add (mul_le_mul' h3 h1) h2
    have core_arithmetic_eq_lem_23628 : (50 * n : ℝ≥0) * 1 + n = 51 * n := by ring
    rw [core_arithmetic_eq_lem_23628] at h5
    exact h5
  exact_mod_cast key

theorem convex_measure_prop_lem_1322 {β₀ : ℝ} {m : ℕ} (hw : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t)) (hη : 0 < η) (hnm : n ≤ m) (r : ℕ)
    (β : Fin N × Fin n × Fin M) (i : Fin (r + 1)) : ConvexMeasureNs1910 m (CoreArithmeticNs1442 (n := n) f h η r β i) := by
  have e : CoreArithmeticNs1442 (n := n) f h η r β i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • artinGaloisDef_1354 f h η β + sumDef_150 (n := n) f h η β.1 := by
    funext j μ
    rfl
  rw [e]
  refine (ConvexMeasureNs1910.smul (AbelianHeightsNs136.measurable_lt_lem_22 (log_prop_of_exp_lem (hw β.1) hη hnm _) h η) _).add ?_
  unfold sumDef_150
  exact sum_mem_lem_1166 _ fun k' => AbelianHeightsNs136.measurable_lt_lem_22 (log_prop_of_exp_lem (hw β.1) hη hnm _) h η

end ConvexMeasureNs1754

theorem convex_measure_le_of_exp_lem_8 {CombinatoricsGraphNs1088 n : ℕ} {a : ℕ → ℝ → ℝ≥0} {C h β : ℝ} (hh : 0 < h) (hβ : 0 ≤ β)
    (hC : ∀ m μ, (a m μ : ℝ) ≤ C) (hs : ∀ m μ, a m μ ≠ 0 → m < n ∧ h < μ ∧ μ ≤ h * Real.exp β) :
    sumIntegralDef CombinatoricsGraphNs1088 a a ≤ n * (C ^ 2 * β) := by
  set H := h * Real.exp β with hH
  have discrLogAbsDef_4 : h ≤ H := by rw [hH]; exact le_mul_of_one_le_right hh.le (Real.one_le_exp hβ)
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ ≤ if m < n then C ^ 2 * β else 0 := by
    intro m
    by_cases hm : m < n
    · rw [if_pos hm]
      have hg : Integrable ((Set.Ioc h H).indicator fun μ => C ^ 2 * μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
        refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
        exact ((continuousOn_const.mul (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h H) =>
          (ne_of_gt (lt_of_lt_of_le hh hμ.1)))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
      calc ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
          ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ := by
            refine integral_mono_of_nonneg ?_ hg ?_
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              exact div_nonneg (mul_nonneg (a m μ).2 (a m μ).2) (le_of_lt hμ)
            · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
              have hμ0 : (0 : ℝ) < μ := hμ
              by_cases h0 : a m μ = 0
              · simp only [h0, NNReal.coe_zero, zero_mul, zero_div]
                exact Set.indicator_nonneg
                  (fun x hx => mul_nonneg (sq_nonneg C) (inv_nonneg.2 (lt_trans hh hx.1).le)) μ
              · obtain ⟨-, h1, h2⟩ := hs m μ h0
                show (a m μ : ℝ) * a m μ / μ ≤ (Set.Ioc h H).indicator (fun μ => C ^ 2 * μ⁻¹) μ
                rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h H from ⟨h1, h2⟩), div_eq_mul_inv]
                have ha0 : (0 : ℝ) ≤ a m μ := (a m μ).2
                have matrix_linear_eq_lem_13314 := hC m μ
                have hsq : (a m μ : ℝ) * a m μ ≤ C ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.2 hμ0.le)
        _ = C ^ 2 * β := by
            rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
              Set.inter_eq_left.2 (show Set.Ioc h H ⊆ Set.Ioi 0 from fun x hx => lt_trans hh hx.1), ← intervalIntegral.integral_of_le discrLogAbsDef_4,
              intervalIntegral.integral_const_mul, integral_inv_of_pos hh (lt_of_lt_of_le hh discrLogAbsDef_4), hH,
              mul_div_cancel_left₀ _ hh.ne', Real.log_exp]
    · rw [if_neg hm]
      have h0 : ∀ μ, a m μ = 0 := fun μ => by
        by_contra h'
        exact hm (hs m μ h').1
      simp [h0]
  unfold sumIntegralDef
  calc ∑ m ∈ Finset.range CombinatoricsGraphNs1088, ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ
      ≤ ∑ m ∈ Finset.range CombinatoricsGraphNs1088, (if m < n then C ^ 2 * β else 0) := Finset.sum_le_sum fun m _ => key m
    _ ≤ n * (C ^ 2 * β) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg C) hβ)
      have hcard : ((Finset.range CombinatoricsGraphNs1088).filter fun m => m < n).card ≤ n := by
        calc _ ≤ (Finset.range n).card := Finset.card_le_card fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
              exact hm.2
          _ = n := Finset.card_range n
      exact_mod_cast hcard

theorem combinatorics_graph_le_lem_1326 {N n M d : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {β : ℝ} (h_ne_zero_hyp_1696 : 0 ≤ β) (h_le_hyp_2972 : β ≤ 1 / 100) :
    ((N * (n * M) * (core_arithmetic_le_lem_14 n + 1) * d : ℕ) : ℝ) * ((n : ℝ) * (((card_le_lem_296 N n M : ℝ) * (51 * n)) ^ 2 * β)) ≤
      2000 * d * (n : ℝ) ^ 4 := by
  rcases Nat.eq_zero_or_pos n with core_arithmetic_le_lem_1142 | hnpos
  · subst core_arithmetic_le_lem_1142
    simp
  have hX : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hN hnpos) hM
  have h_eq_hyp_4822 : ((card_le_lem_296 N n M : ℝ)) ^ 2 = (((N * n * M : ℕ) : ℝ))⁻¹ := by
    unfold card_le_lem_296
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg hX.le _), ← Real.rpow_natCast, ← Real.rpow_mul hX.le,
      show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hcast : ((N * (n * M) * (core_arithmetic_le_lem_14 n + 1) * d : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d := by
    unfold core_arithmetic_le_lem_14
    push_cast
    ring
  have h_step_hyp_30444 : ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hX.ne'
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  rw [hcast, mul_pow, h_eq_hyp_4822]
  calc ((N * n * M : ℕ) : ℝ) * (50 * n + 1) * d * (n * ((((N * n * M : ℕ) : ℝ))⁻¹ * (51 * n) ^ 2 * β))
      = (((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹) * ((50 * n + 1) * d * n * (51 * n) ^ 2 * β) := by
        ring
    _ = (50 * n + 1) * d * n * (51 * n) ^ 2 * β := by rw [h_step_hyp_30444, one_mul]
    _ ≤ (50 * n + 1) * d * n * (51 * n) ^ 2 * (1 / 100) := by gcongr
    _ ≤ 2000 * d * (n : ℝ) ^ 4 := by
        have key : 0 ≤ (d : ℝ) * (n : ℝ) ^ 3 * (6995 * n - 260.1) :=
          mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 (pow_nonneg (by linarith) 3)) (by linarith)
        nlinarith [key]

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs1354

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem convex_measure_eq_of_prime_zmod_lem_26 (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ)
    (h_le_hyp_860 : ConvexMeasureNs1968 sc.ω sc.n n f β₀ h η) (hN : 1 ≤ N) (hM : 1 ≤ M) (P : Nat.Primes) (hP : P ∈ sc.ω.S)
    (s : ZMod ((P : ℕ) ^ sc.n))
    (E : ((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n))
    (hE : MatrixLinearNs1134 (fun o i => E i o)) :
    norm_integral_eq_of_measurable_lem (primeZmodDef_52 w P sc.n (fun β i => card_le_lem_296 N n M • CoreArithmeticNs1442 (n := n) f h η (core_arithmetic_le_lem_14 n) β i) (fun _ => s) E) ^ 2 ≤
      2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 := by
  obtain ⟨infPlaceFinPlaceDiscrDef, hη, -, hnn, hwf, hβ, h_step_hyp_26740, h_ne_zero_hyp_630⟩ := h_le_hyp_860
  have h7 := sc.ω.prop_fld_2172 P hP
  set A : ((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun ν => card_le_lem_296 N n M • CoreArithmeticNs1442 (n := n) f h η (core_arithmetic_le_lem_14 n) ν.1.1 ν.1.2 with hA
  have hU : MatrixLinearNs1134 fun o (ν : ((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × (L ≃ₐ[ℚ] L)) =>
      ConvexMeasureNs188.sumDef_528 s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2 := by
    let Φ : ((((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) ≃
        ((((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × (L ≃ₐ[ℚ] L)) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x ν => ConvexMeasureNs188.sumDef_528 s (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        invFun := fun x ν => ConvexMeasureNs188.sumDef_528 (-s) (fun i => x ((ν.1.1, i), ν.2)) ν.1.2
        left_inv := fun x => by
          funext ν
          show ConvexMeasureNs188.sumDef_528 (-s) (ConvexMeasureNs188.sumDef_528 s fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [ConvexMeasureNs1354.artin_galois_eq_lem_3512]
        right_inv := fun x => by
          funext ν
          show ConvexMeasureNs188.sumDef_528 s (ConvexMeasureNs188.sumDef_528 (-s) fun i => x ((ν.1.1, i), ν.2)) ν.1.2 = x ν
          rw [ConvexMeasureNs1354.artin_galois_eq_lem_3550] }
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hE Φ
  have hst : ∀ ν, ConvexMeasureNs1910 sc.n (A ν) := fun ν =>
    (ConvexMeasureNs1354.convex_measure_prop_lem_1322 f h η hwf hη hnn (core_arithmetic_le_lem_14 n) ν.1.1 ν.1.2).smul _
  have hip := ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2780.sum_eq_of_prime_zmod_lem w.combinatoricsGraphDef_32 h7 hst hst
    (E := fun ν o => ConvexMeasureNs188.sumDef_528 s (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2) (by convert hU)
  have hsupp : ∀ ν j μ, A ν j μ ≠ 0 → j < n ∧ h < μ ∧ μ ≤ h * Real.exp (max β₀ 0) := by
    intro ν j μ coeff_ne_zero_of_val_lem
    have hne' : CoreArithmeticNs1442 (n := n) f h η (core_arithmetic_le_lem_14 n) ν.1.1 ν.1.2 j μ ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      simp [hA, h0]
    obtain ⟨h1, h2, h3⟩ := ConvexMeasureNs1354.convex_measure_prop_lem_804 f h η hwf hη infPlaceFinPlaceDiscrDef (core_arithmetic_le_lem_14 n) ν.1.1 ν.1.2 hne'
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (le_max_left _ _)) infPlaceFinPlaceDiscrDef.le)⟩
  have matrix_linear_eq_lem_5150 : Real.exp (max β₀ 0) < 2 := by
    calc Real.exp (max β₀ 0) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 (max_le hβ (by norm_num))
      _ < Real.exp (Real.log 2) := Real.exp_lt_exp.2 (by have := Real.log_two_gt_d9; linarith)
      _ = 2 := Real.exp_log two_pos
  have det_eq_lem_132 : ∀ ν j μ, A ν j μ ≠ 0 → 1 < μ ∧ μ < 2 * h := by
    intro ν j μ coeff_ne_zero_of_val_lem
    obtain ⟨-, h2, h3⟩ := hsupp ν j μ coeff_ne_zero_of_val_lem
    have h4 := mul_lt_mul_of_pos_left matrix_linear_eq_lem_5150 infPlaceFinPlaceDiscrDef
    exact ⟨lt_of_le_of_lt h_step_hyp_26740 h2, by linarith⟩
  have zmodDef_48 : ∀ ν j μ, (A ν j μ : ℝ) ≤ (card_le_lem_296 N n M : ℝ) * (51 * n) := by
    intro ν j μ
    have h1 := ConvexMeasureNs1354.convex_measure_prop_lem_850 f h η ν.1.1 ν.1.2 j μ
    simp only [hA, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_left h1 (card_le_lem_296 N n M).2
  have h_step_hyp_9926 : ∀ ν, AnalyticZeroFree.Cone.matrixMatrixDef_4 (P : ℕ) sc.n (A ν) (A ν) ≤
      n * (((card_le_lem_296 N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) := by
    intro ν
    rw [ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2780.artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 (h_ne_zero_hyp_630 P hP) (det_eq_lem_132 ν) (det_eq_lem_132 ν)]
    exact ConvexMeasureNs1354.convex_measure_le_of_exp_lem_8 infPlaceFinPlaceDiscrDef (le_max_right _ _) (zmodDef_48 ν) (hsupp ν)
  rw [← convex_measure_eq_zero_lem_266]
  refine (le_of_eq hip).trans ?_
  calc ∑ ν, AnalyticZeroFree.Cone.matrixMatrixDef_4 (P : ℕ) sc.n (A ν) (A ν)
      ≤ ∑ h_step_hyp_17498 : ((Fin N × Fin n × Fin M) × Fin (core_arithmetic_le_lem_14 n + 1)) × (L ≃ₐ[ℚ] L),
          (n : ℝ) * (((card_le_lem_296 N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0) :=
        Finset.sum_le_sum fun ν _ => h_step_hyp_9926 ν
    _ = ((N * (n * M) * (core_arithmetic_le_lem_14 n + 1) * Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) *
          ((n : ℝ) * (((card_le_lem_296 N n M : ℝ) * (51 * n)) ^ 2 * max β₀ 0)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Fintype.card_prod, Fintype.card_fin]
    _ ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 :=
        ConvexMeasureNs1354.combinatorics_graph_le_lem_1326 hN hM (le_max_right _ _) (max_le hβ (by norm_num))

end ArtinDedekindLSeries.ArtinGaloisNs38
