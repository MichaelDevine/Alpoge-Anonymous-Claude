module

public import Proofs.Measure.MeasurableMeasureIntegral70
public import Proofs.Measure.MeasureIntegralGalois4

@[expose] public section

namespace aux_sym_10207

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

namespace MeasurableMeasureNs104

theorem aux_le_lem_3802 {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ}
    (hbv : BoundedVariationOn g (Set.Icc 0 T)) (hz : ∀ u, u ∉ Set.Icc 0 T → g u = 0) :
    ∃ M : ℝ, ∀ u, |g u| ≤ M := by
  refine ⟨|g 0| + (eVariationOn g (Set.Icc 0 T)).toReal, fun u => ?_⟩
  by_cases hu : u ∈ Set.Icc 0 T
  · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have h2 : dist (g u) (g 0) ≤ (eVariationOn g (Set.Icc 0 T)).toReal := by
      rw [dist_edist]
      exact ENNReal.toReal_mono hbv (eVariationOn.edist_le g hu h0)
    rw [Real.dist_eq] at h2
    have h3 := abs_sub_abs_le_abs_sub (g u) (g 0)
    linarith
  · rw [hz u hu, abs_zero]
    exact add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg

theorem aux_le_lem_10058 {x M : ℝ} (h : |x| ≤ M) : |x ^ 2| ≤ M ^ 2 := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

theorem measure_of_measurable_lem_2 {g : ℝ → ℝ} (hg : Measurable g) (M : ℝ)
    (hM : ∀ u, |g u| ≤ M) (a b : ℝ) : IntervalIntegrable g volume a b :=
  (intervalIntegrable_const (c := M)).mono_fun hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by
      show ‖g u‖ ≤ |M|
      rw [Real.norm_eq_abs]
      exact (hM u).trans (le_abs_self M))

theorem integral_le_of_measurable_lem_2 {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ u, |g u| ≤ M) (hz : ∀ u, u ∉ Set.Icc 0 T → g u = 0) (a : ℝ) :
    ∫ u in (0 : ℝ)..T, g (u - a) ^ 2 ≤ ∫ u in (0 : ℝ)..T, g u ^ 2 := by
  have hI : IntegrableOn (fun u => g u ^ 2) (Set.Icc 0 T) volume :=
    Measure.integrableOn_of_bounded (M := M ^ 2) measure_Icc_lt_top.ne
      (hg.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs]
        exact aux_le_lem_10058 (hM u))
  have h_step_12015 : (fun u => g u ^ 2) = (Set.Icc 0 T).indicator (fun u => g u ^ 2) := by
    funext u
    by_cases hu : u ∈ Set.Icc (0 : ℝ) T
    · rw [Set.indicator_apply, if_pos hu]
    · rw [Set.indicator_apply, if_neg hu, hz u hu]
      ring
  have hG : Integrable (fun u => g u ^ 2) := by
    rw [h_step_12015]
    exact hI.integrable_indicator measurableSet_Icc
  calc ∫ u in (0 : ℝ)..T, g (u - a) ^ 2 = ∫ u in Set.Ioc 0 T, g (u - a) ^ 2 :=
        intervalIntegral.integral_of_le hT
    _ ≤ ∫ u, g (u - a) ^ 2 :=
        setIntegral_le_integral (hG.comp_sub_right a)
          (Filter.Eventually.of_forall fun u => sq_nonneg _)
    _ = ∫ u, g u ^ 2 := integral_sub_right_eq_self (fun u => g u ^ 2) a
    _ = ∫ u in (0 : ℝ)..T, g u ^ 2 := by
        rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc,
          ← integral_indicator measurableSet_Icc, ← h_step_12015]

theorem integral_exp_le_lem_20 {T : ℝ} (hT : 0 ≤ T) {F : G → ℝ → ℝ} (hF : auxDef_8083 T F)
    (τ σ : G) (a : ℝ) :
    ∫ u in (0 : ℝ)..T, expDef_29 F τ (u - a) * expDef_29 F σ u * Real.exp (-u) ≤
      Real.exp (-(a / 2)) / 2 *
        ((∫ u in (0 : ℝ)..T, F τ u ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) := by
  obtain ⟨hm1, h_step_48479, aux_sym_10234⟩ := hF τ
  obtain ⟨aux_sym_3668, h_step_29690, hz2⟩ := hF σ
  obtain ⟨aux_sym_1090, hM1⟩ := aux_le_lem_3802 hT h_step_48479 aux_sym_10234
  obtain ⟨M2, hM2⟩ := aux_le_lem_3802 hT h_step_29690 hz2
  have h_step_16459 : Measurable fun u => F τ (u - a) := hm1.comp (measurable_id.sub_const a)
  have h_step_55675 : (fun u => expDef_29 F τ (u - a) * expDef_29 F σ u * Real.exp (-u)) =
      fun u => Real.exp (-(a / 2)) * (F τ (u - a) * F σ u) := by
    funext u
    have he : Real.exp ((u - a) / 2) * Real.exp (u / 2) * Real.exp (-u) = Real.exp (-(a / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    simp only [expDef_29]
    calc Real.exp ((u - a) / 2) * F τ (u - a) * (Real.exp (u / 2) * F σ u) * Real.exp (-u)
        = (Real.exp ((u - a) / 2) * Real.exp (u / 2) * Real.exp (-u)) * (F τ (u - a) * F σ u) := by
          ring
      _ = Real.exp (-(a / 2)) * (F τ (u - a) * F σ u) := by rw [he]
  rw [h_step_55675, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable (fun u => F τ (u - a) * F σ u) volume 0 T :=
    measure_of_measurable_lem_2 (g := fun u => F τ (u - a) * F σ u) (h_step_16459.mul aux_sym_3668) (aux_sym_1090 * M2)
      (fun u => by
        show |F τ (u - a) * F σ u| ≤ aux_sym_1090 * M2
        rw [abs_mul]
        exact mul_le_mul (hM1 _) (hM2 u) (abs_nonneg _) ((abs_nonneg _).trans (hM1 0))) 0 T
  have hs1 : IntervalIntegrable (fun u => F τ (u - a) ^ 2) volume 0 T :=
    measure_of_measurable_lem_2 (h_step_16459.pow_const 2) (aux_sym_1090 ^ 2) (fun u => aux_le_lem_10058 (hM1 _)) 0 T
  have aux_sym_4074 : IntervalIntegrable (fun u => F σ u ^ 2) volume 0 T :=
    measure_of_measurable_lem_2 (aux_sym_3668.pow_const 2) (M2 ^ 2) (fun u => aux_le_lem_10058 (hM2 u)) 0 T
  have hmono : ∫ u in (0 : ℝ)..T, F τ (u - a) * F σ u ≤
      ∫ u in (0 : ℝ)..T, (F τ (u - a) ^ 2 + F σ u ^ 2) / 2 :=
    intervalIntegral.integral_mono_on hT hi1 ((hs1.add aux_sym_4074).div_const 2)
      (fun u _ => by nlinarith [sq_nonneg (F τ (u - a) - F σ u)])
  have hsplit : ∫ u in (0 : ℝ)..T, (F τ (u - a) ^ 2 + F σ u ^ 2) / 2 =
      ((∫ u in (0 : ℝ)..T, F τ (u - a) ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hs1 aux_sym_4074]
  have hshift := integral_le_of_measurable_lem_2 hT hm1 hM1 aux_sym_10234 a
  calc Real.exp (-(a / 2)) * ∫ u in (0 : ℝ)..T, F τ (u - a) * F σ u
      ≤ Real.exp (-(a / 2)) *
          (((∫ u in (0 : ℝ)..T, F τ (u - a) ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (hmono.trans hsplit.le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(a / 2)) *
          (((∫ u in (0 : ℝ)..T, F τ u ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) / 2) := by
        gcongr
    _ = Real.exp (-(a / 2)) / 2 *
          ((∫ u in (0 : ℝ)..T, F τ u ^ 2) + ∫ u in (0 : ℝ)..T, F σ u ^ 2) := by ring

theorem finset_sum_le_lem_52 {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, r ^ j ≤ r / (1 - r) := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := N + 1) h0 h1

end MeasurableMeasureNs104

open MeasurableMeasureNs104 in
theorem integral_sum_le_lem_6 (h_step_45126 : aux_sym_9833.AuxNs6334 sh) (K0 : ℕ) : ∃ C : ℝ,
    ∀ (T δ : ℝ) (F : G → ℝ → ℝ), 0 < T → 0 ≤ δ → auxDef_8083 T F → (∀ τ u, 0 ≤ F τ u) →
      integralPrimeExpDef sh 0 T δ (expDef_29 F) ≤
        integralPrimeLogDef_2 sh K0 T (expDef_29 F) + C * ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := by
  obtain ⟨h_step_31340, h_step_24277, -⟩ := h_step_45126
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun p : ℕ => Real.exp (-(Real.log (p : ℝ) / 2)) := ⟨_, rfl⟩
  have hr0 : ∀ p, 0 ≤ r p := fun p => by rw [hr]; exact (Real.exp_pos _).le
  have hr1 : ∀ p : ℕ, p.Prime → r p < 1 := fun p hp => by
    rw [hr]
    exact Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos (half_pos (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt))))
  have h_step_36023 : ∀ p : ℕ, p.Prime → 0 ≤ Real.log p * (r p / (1 - r p)) := fun p hp =>
    mul_nonneg (Real.log_natCast_nonneg p) (div_nonneg (hr0 p) (by linarith [hr1 p hp]))
  refine ⟨∑ p ∈ Finset.range (K0 + 1) with p.Prime, Real.log p * (r p / (1 - r p)), ?_⟩
  intro T δ F hT hδ hF hpos
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 := ⟨_, rfl⟩
  rw [← hS]
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg hT.le fun u _ => sq_nonneg _
  have hI0 : ∀ (a : ℝ) (τ σ : G),
      0 ≤ ∫ u in (0 : ℝ)..T, expDef_29 F τ (u - a) * expDef_29 F σ u * Real.exp (-u) :=
    fun a τ σ => intervalIntegral.integral_nonneg hT.le fun u _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hpos _ _))
        (mul_nonneg (Real.exp_pos _).le (hpos _ _))) (Real.exp_pos _).le
  have h_step_54353 : ∀ (p j : ℕ), 0 ≤ ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T,
      expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u * Real.exp (-u) :=
    fun p j => Finset.sum_nonneg fun c _ =>
      mul_nonneg (h_step_31340 c p) (Finset.sum_nonneg fun τ _ => hI0 _ _ _)
  have h_step_53387 : ∀ (p j : ℕ), ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T,
      expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u * Real.exp (-u) ≤
        Real.exp (-((j * Real.log p) / 2)) * S := by
    intro p j
    have hc : ∀ c : G, ∑ τ : G, ∫ u in (0 : ℝ)..T,
        expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u * Real.exp (-u) ≤
          Real.exp (-((j * Real.log p) / 2)) * S := by
      intro c
      have h_step_3546 : ∑ τ : G, ∫ u in (0 : ℝ)..T, F (c ^ j * τ) u ^ 2 = S := by
        rw [hS]
        exact Fintype.sum_equiv (Equiv.mulLeft (c ^ j)) _ _ (fun τ => rfl)
      calc ∑ τ : G, ∫ u in (0 : ℝ)..T,
            expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u * Real.exp (-u)
          ≤ ∑ τ : G, Real.exp (-((j * Real.log p) / 2)) / 2 *
              ((∫ u in (0 : ℝ)..T, F τ u ^ 2) + ∫ u in (0 : ℝ)..T, F (c ^ j * τ) u ^ 2) :=
            Finset.sum_le_sum fun τ _ => integral_exp_le_lem_20 hT.le hF τ (c ^ j * τ) _
        _ = Real.exp (-((j * Real.log p) / 2)) / 2 *
              ((∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2) +
                ∑ τ : G, ∫ u in (0 : ℝ)..T, F (c ^ j * τ) u ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = Real.exp (-((j * Real.log p) / 2)) * S := by
            rw [h_step_3546, ← hS]
            ring
    calc ∑ c : G, sh c p * ∑ τ : G, ∫ u in (0 : ℝ)..T,
          expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u * Real.exp (-u)
        ≤ ∑ c : G, sh c p * (Real.exp (-((j * Real.log p) / 2)) * S) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hc c) (h_step_31340 c p)
      _ = (∑ c : G, sh c p) * (Real.exp (-((j * Real.log p) / 2)) * S) := by
          rw [Finset.sum_mul]
      _ ≤ Real.exp (-((j * Real.log p) / 2)) * S :=
          mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le hS0) (h_step_24277 p)
  have h_step_8166 : ∀ (p j : ℕ),
      Real.log p * Real.exp (-(δ * (j : ℝ) * Real.log p)) ≤ Real.log p := fun p j =>
    mul_le_of_le_one_right (Real.log_natCast_nonneg p) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg j))
        (Real.log_natCast_nonneg p))))
  have h_step_41736 : ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N,
      Real.log p * Real.exp (-(δ * (j : ℝ) * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..T,
          expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u * Real.exp (-u) ≤
        Real.log p * (r p / (1 - r p)) * S := by
    intro p hp N
    have aux_sym_5406 : ∀ j : ℕ, Real.exp (-((j * Real.log p) / 2)) = r p ^ j := fun j => by
      rw [hr]
      dsimp only
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc ∑ j ∈ Finset.Icc 1 N,
          Real.log p * Real.exp (-(δ * (j : ℝ) * Real.log p)) * ∑ c : G, sh c p * ∑ τ : G,
            ∫ u in (0 : ℝ)..T,
              expDef_29 F τ (u - j * Real.log p) * expDef_29 F (c ^ j * τ) u * Real.exp (-u)
        ≤ ∑ j ∈ Finset.Icc 1 N, Real.log p * (Real.exp (-((j * Real.log p) / 2)) * S) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul (h_step_8166 p j) (h_step_53387 p j) (h_step_54353 p j) (Real.log_natCast_nonneg p)
      _ = Real.log p * S * ∑ j ∈ Finset.Icc 1 N, r p ^ j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [aux_sym_5406 j]; ring
      _ ≤ Real.log p * S * (r p / (1 - r p)) :=
          mul_le_mul_of_nonneg_left (finset_sum_le_lem_52 (hr0 p) (hr1 p hp) N)
            (mul_nonneg (Real.log_natCast_nonneg p) hS0)
      _ = Real.log p * (r p / (1 - r p)) * S := by ring
  unfold integralPrimeExpDef integralPrimeLogDef_2
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => K0 < p)]
  have h_step_10179 : ((Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ 0 < p)).filter
      (fun p => K0 < p) = (Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ K0 < p) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2, h2.pos⟩, h3⟩
  rw [h_step_10179]
  apply add_le_add
  · refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun j _ => ?_
    exact mul_le_mul_of_nonneg_right (h_step_8166 p j) (h_step_54353 p j)
  · rw [Finset.sum_mul]
    have hsub : ((Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ 0 < p)).filter
        (fun p => ¬K0 < p) ⊆ (Finset.range (K0 + 1)).filter (fun p => p.Prime) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.1.2.1⟩
    calc _ ≤ ∑ p ∈ ((Finset.Iic ⌊Real.exp T⌋₊).filter (fun p => p.Prime ∧ 0 < p)).filter
            (fun p => ¬K0 < p), Real.log p * (r p / (1 - r p)) * S :=
          Finset.sum_le_sum fun p hp => h_step_41736 p
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1 _
      _ ≤ ∑ p ∈ (Finset.range (K0 + 1)).filter (fun p => p.Prime),
            Real.log p * (r p / (1 - r p)) * S :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
            mul_nonneg (h_step_36023 p (Finset.mem_filter.mp hp).2) hS0

end aux_sym_10207
