module

public import Proofs.Measure.MeasurableMeasureIntegralLe44
public import Proofs.Measure.MeasurableMeasureIntegrable130
public import Proofs.Finset.ExpLogFinsetLe24
public import Proofs.Measure.MeasureIntegralExpLe
public import Proofs.Measure.MeasurableMeasureIntegralEq40

@[expose] public section

namespace aux_sym_10207.AuxNs1330

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem measurable_integral_ne_zero_of_complex_lem {γ : ℝ} {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) {u0 T Δ β : ℝ} {R : ℕ} (τ : G)
    (hu0 : 1 ≤ u0) (h_step_36501 : 0 < Δ) (h_step_16249 : Δ ≤ 1 / 4) (hβ : 0 < β) (hRT : (R : ℝ) * Δ ≤ T)
    (hTR : T ≤ ((R : ℝ) + 2) * Δ) (hM1 : 1 ≤ logDef_16 u0 T)
    (h : ℕ → ℝ → ℝ) (c aux_sym_5807 : ℕ → ℝ) (hc0 : ∀ r : ℕ, 0 ≤ c r)
    (h_step_47644 : ∀ r : ℕ, Measurable (h r)) (aux_sym_8602 : ∀ r u, 0 ≤ h r u ∧ h r u ≤ aux_sym_5807 r)
    (h_step_7629 : ∀ (r : ℕ) (u : ℝ), u ∉ Set.Ico ((r : ℝ) * Δ) ((r : ℝ) * Δ + Δ) → h r u = 0)
    (h_step_29782 : ∀ r : ℕ, eVariationOn (h r) Set.univ ≤ ENNReal.ofReal (4 * aux_sym_5807 r))
    (h_step_14799 : ∀ r : ℕ, aux_sym_5807 r * Δ / 8 ≤ ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u)
    (h_step_398 : ∀ r : ℕ, ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ,
      |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ| ≤
        64 * β / Δ * ∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v)
    (hc : ∀ r : ℕ, r < R → c r * (∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r u) =
      ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) :
    Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) ∧ BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ∧
      (∀ u, u ∉ Set.Icc 0 T → ∑ r ∈ Finset.range R, c r * h r u = 0) ∧
      (∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u ∧ ∑ r ∈ Finset.range R, c r * h r u ≤ 16) ∧
      ∫ u in (0 : ℝ)..T, (∑ r ∈ Finset.range R, c r * h r u) ^ 2 ≤ 512 * u0 ∧
      (∀ t, ‖integralComplexDef_11 T (fun u => ∑ r ∈ Finset.range R, c r * h r u - integralComplexFinsetDef γ ψ u0 T Δ R τ u) t‖ ≤ 128 * (1 / Δ) * logDef_16 u0 T * β) ∧
      (∀ t, t ≠ 0 → ‖integralComplexDef_11 T (fun u => ∑ r ∈ Finset.range R, c r * h r u - integralComplexFinsetDef γ ψ u0 T Δ R τ u) t‖ ≤ 208 * (1 / Δ) * logDef_16 u0 T / |t|) := by
  have h_step_28644 : Δ ≤ 1 := by linarith
  have h_step_35286 : 0 < u0 := by linarith
  have aux_sym_4786 : 0 ≤ T := le_trans (by positivity) hRT
  obtain ⟨htm, aux_sym_8993, hto, h_step_14942⟩ := aux_lem_18248 hψ (γ := γ) h_step_35286 aux_sym_4786 τ
  have h_step_41349 : ∀ r : ℕ, (r : ℝ) * Δ ≤ ((r : ℝ) + 1) * Δ := fun r => by nlinarith
  have h_step_18575 : ∀ r : ℕ, ((r : ℝ) + 1) * Δ = (r : ℝ) * Δ + Δ := fun r => by ring
  have h_step_42957 : ∀ u, |target γ ψ u0 T τ u| ≤ 2 := fun u => by
    rw [abs_of_nonneg (aux_sym_8993 u).1]
    have h1 := (aux_sym_8993 u).2
    have h2 : u0 / (u0 + max u 0) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [le_max_right u 0]
    linarith
  have h_step_16759 : ∀ a b, IntervalIntegrable (target γ ψ u0 T τ) volume a b :=
    measure_of_measurable_lem_6 htm h_step_42957
  have h_step_21868 : ∀ r : ℕ, 0 ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u :=
    fun r => intervalIntegral.integral_nonneg (h_step_41349 r) (fun u _ => (aux_sym_8993 u).1)
  have h_step_32225 : ∀ r : ℕ, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * (u0 / (u0 + r * Δ)) * Δ := by
    intro r
    calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * (u0 / (u0 + r * Δ)) := by
          refine intervalIntegral.integral_mono_on (h_step_41349 r) (h_step_16759 _ _) intervalIntegrable_const ?_
          intro u hu
          refine (aux_sym_8993 u).2.trans ?_
          have h0 : (0 : ℝ) ≤ r * Δ := by positivity
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : u0 / (u0 + max u 0) ≤ u0 / (u0 + r * Δ) :=
            div_le_div_of_nonneg_left h_step_35286.le (by positivity) (by linarith)
          linarith
      _ = 2 * (u0 / (u0 + r * Δ)) * Δ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have h_step_54084 : ∀ r : ℕ, u0 / (u0 + r * Δ) ≤ 1 := fun r => by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ r * Δ := by positivity
    linarith
  have h_step_37485 : ∀ r : ℕ, 0 ≤ u0 / (u0 + r * Δ) := fun r => by positivity
  have h_step_17368 : ∑ r ∈ Finset.range R, (∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) ≤
      2 * logDef_16 u0 T := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := target γ ψ u0 T τ)
      (μ := volume) (a := fun k : ℕ => (k : ℝ) * Δ) (n := R) (fun k _ => h_step_16759 _ _)
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul] at hsum
    rw [hsum]
    refine le_trans ?_ h_step_14942
    exact intervalIntegral.integral_mono_interval le_rfl (by positivity) hRT
      (Filter.Eventually.of_forall fun u => (aux_sym_8993 u).1) (h_step_16759 _ _)
  have aux_sym_446 : ∀ r : ℕ, r < R → c r * aux_sym_5807 r ≤ 16 * (u0 / (u0 + r * Δ)) := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (h_step_14799 r) (hc0 r)
    rw [hc r hr] at h1
    have h2 := h_step_32225 r
    have h3 : c r * aux_sym_5807 r * Δ ≤ 16 * (u0 / (u0 + r * Δ)) * Δ := by nlinarith
    exact le_of_mul_le_mul_right h3 h_step_36501
  have h_step_42591 : ∀ r : ℕ, r < R → c r * aux_sym_5807 r * Δ ≤
      8 * ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
    intro r hr
    have h1 := mul_le_mul_of_nonneg_left (h_step_14799 r) (hc0 r)
    rw [hc r hr] at h1
    nlinarith
  have hch : ∀ r : ℕ, r < R → ∀ u, 0 ≤ c r * h r u ∧ c r * h r u ≤ 16 * (u0 / (u0 + r * Δ)) :=
    fun r hr u => ⟨mul_nonneg (hc0 r) (aux_sym_8602 r u).1,
      (mul_le_mul_of_nonneg_left (aux_sym_8602 r u).2 (hc0 r)).trans (aux_sym_446 r hr)⟩
  have h_step_52744 : ∀ u, 0 ≤ ∑ r ∈ Finset.range R, c r * h r u := fun u =>
    Finset.sum_nonneg fun r _ => mul_nonneg (hc0 r) (aux_sym_8602 r u).1
  have h_step_10323 : ∀ u, 0 ≤ u → u < (R : ℝ) * Δ →
      ∃ r, r < R ∧ (r : ℝ) * Δ ≤ u ∧ u < (r : ℝ) * Δ + Δ := by
    intro u hu0 h_step_1129
    refine ⟨⌊u / Δ⌋₊, ?_, ?_, ?_⟩
    · exact (Nat.floor_lt (by positivity)).2 ((div_lt_iff₀ h_step_36501).2 h_step_1129)
    · exact (le_div_iff₀ h_step_36501).1 (Nat.floor_le (by positivity))
    · have := Nat.lt_floor_add_one (u / Δ)
      rw [div_lt_iff₀ h_step_36501] at this
      linarith
  have h_step_41131 : ∀ u, ∑ r ∈ Finset.range R, c r * h r u ≤ 16 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := h_step_10323 u hu.1 hu.2
      rw [finset_sum_eq_lem_45 h_step_36501 hr h c h_step_7629 h1 h2]
      linarith [(hch r hr u).2, h_step_54084 r]
    · rw [finset_sum_eq_zero_lem h_step_36501 h c h_step_7629 (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have h_step_41008 : ∀ u, (R : ℝ) * Δ ≤ u → ∑ r ∈ Finset.range R, c r * h r u = 0 := fun u hu =>
    finset_sum_eq_zero_lem h_step_36501 h c h_step_7629 (Or.inr hu)
  have h_step_6425 : Measurable (fun u => ∑ r ∈ Finset.range R, c r * h r u) :=
    Finset.measurable_sum _ fun r _ => measurable_const.mul (h_step_47644 r)
  have h_step_44313 : ∀ u, |∑ r ∈ Finset.range R, c r * h r u| ≤ 16 := fun u => by
    rw [abs_of_nonneg (h_step_52744 u)]
    exact h_step_41131 u
  have h_step_14746 : ∀ u, |integralComplexFinsetDef γ ψ u0 T Δ R τ u| ≤ 2 := by
    intro u
    by_cases hu : 0 ≤ u ∧ u < (R : ℝ) * Δ
    · obtain ⟨r, hr, h1, h2⟩ := h_step_10323 u hu.1 hu.2
      rw [integral_eq_of_complex_lem_2 h_step_36501 hr τ h1 (by rw [h_step_18575]; exact h2)]
      rw [abs_of_nonneg (div_nonneg (h_step_21868 r) h_step_36501.le), div_le_iff₀ h_step_36501]
      nlinarith [h_step_32225 r, h_step_54084 r]
    · rw [eq_zero_of_complex_lem_67 h_step_36501 τ (by by_contra hh; push_neg at hh; exact hu ⟨hh.1, hh.2⟩)]
      norm_num
  have h_step_50624 : Measurable (integralComplexFinsetDef γ ψ u0 T Δ R τ) := by
    unfold integralComplexFinsetDef
    refine Finset.measurable_sum _ fun r _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_Ici.inter measurableSet_Iio)
  have h_step_33782 : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) ≤
      ENNReal.ofReal (64 * (1 / Δ) * logDef_16 u0 T) := by
    refine (sum_le_of_finset_lem_126 _ _ _).trans ?_
    calc ∑ r ∈ Finset.range R, eVariationOn (fun u => c r * h r u) (Set.Icc 0 T)
        ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (32 / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          refine Finset.sum_le_sum fun r hrR => ?_
          refine (ennreal_le_lem_8 _ _ _).trans ?_
          refine le_trans (b := ENNReal.ofReal |c r| * ENNReal.ofReal (4 * aux_sym_5807 r)) (by
            gcongr
            exact (eVariationOn.mono _ (Set.subset_univ _)).trans (h_step_29782 r)) ?_
          rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_nonneg (hc0 r)]
          apply ENNReal.ofReal_le_ofReal
          rw [div_mul_eq_mul_div, le_div_iff₀ h_step_36501]
          nlinarith [h_step_42591 r (Finset.mem_range.1 hrR)]
      _ = ENNReal.ofReal (32 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by positivity) (h_step_21868 r)),
            Finset.mul_sum]
      _ ≤ ENNReal.ofReal (64 * (1 / Δ) * logDef_16 u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 32 / Δ * (2 * logDef_16 u0 T) ≤ 64 * (1 / Δ) * logDef_16 u0 T :=
            le_of_eq (by ring)
          exact le_trans (mul_le_mul_of_nonneg_left h_step_17368 (by positivity)) this
  have h_step_54617 : eVariationOn (integralComplexFinsetDef γ ψ u0 T Δ R τ) (Set.Icc 0 T) ≤
      ENNReal.ofReal (4 * (1 / Δ) * logDef_16 u0 T) := by
    unfold integralComplexFinsetDef
    refine (sum_le_of_finset_lem_126 _ _ _).trans ?_
    calc _ ≤ ∑ r ∈ Finset.range R, ENNReal.ofReal (2 *
            ((∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) / Δ)) :=
          Finset.sum_le_sum fun r _ => ennreal_le_lem (div_nonneg (h_step_21868 r) h_step_36501.le) (h_step_41349 r)
      _ = ENNReal.ofReal (2 / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg (by norm_num)
            (div_nonneg (h_step_21868 r) h_step_36501.le)), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ ≤ ENNReal.ofReal (4 * (1 / Δ) * logDef_16 u0 T) := by
          apply ENNReal.ofReal_le_ofReal
          have : 2 / Δ * (2 * logDef_16 u0 T) = 4 * (1 / Δ) * logDef_16 u0 T := by ring
          rw [← this]
          exact mul_le_mul_of_nonneg_left h_step_17368 (by positivity)
  have h_step_33733 : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_step_33782
  refine ⟨h_step_6425, h_step_33733, ?_, fun u => ⟨h_step_52744 u, h_step_41131 u⟩, ?_, ?_, ?_⟩
  · intro u hu
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · exact finset_sum_eq_zero_lem h_step_36501 h c h_step_7629 (Or.inl hu)
    · exact h_step_41008 u (by linarith)
  ·
    have hsq : ∀ a b, IntervalIntegrable (fun u => (∑ r ∈ Finset.range R, c r * h r u) ^ 2) volume a b :=
      measure_of_measurable_lem_6 (h_step_6425.pow_const 2) (K := 256) fun u => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [h_step_52744 u, h_step_41131 u]
    rw [integral_finset_eq_of_measure_lem_2 h_step_36501 hRT hsq (fun u hu _ => by rw [h_step_41008 u hu]; norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          (∑ r ∈ Finset.range R, c r * h r u) ^ 2
        ≤ ∑ r ∈ Finset.range R, 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [integral_eq_lem_74 (h_step_41349 r) (g' := fun u => (c r * h r u) ^ 2) (fun u hu => by
            simp only
            rw [finset_sum_eq_lem_45 h_step_36501 (Finset.mem_range.1 hr) h c h_step_7629 hu.1.le (by rw [← h_step_18575]; exact hu.2)])]
          calc _ ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, (16 * (u0 / (u0 + r * Δ))) ^ 2 := by
                refine intervalIntegral.integral_mono_on (h_step_41349 r) ?_ intervalIntegrable_const ?_
                · exact measure_of_measurable_lem_6 ((measurable_const.mul (h_step_47644 r)).pow_const 2)
                    (K := (16 * (u0 / (u0 + r * Δ))) ^ 2) (fun u => by
                      rw [abs_of_nonneg (sq_nonneg _)]
                      exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                        (hch r (Finset.mem_range.1 hr) u).2 2) _ _
                · intro u _
                  exact pow_le_pow_left₀ (hch r (Finset.mem_range.1 hr) u).1
                    (hch r (Finset.mem_range.1 hr) u).2 2
            _ = 256 * (Δ * (u0 / (u0 + r * Δ)) ^ 2) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
                ring
      _ = 256 * ∑ r ∈ Finset.range R, Δ * (u0 / (u0 + r * Δ)) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ 256 * (Δ + u0) := by
          gcongr
          exact finset_sum_le_lem_2 h_step_35286 h_step_36501 R
      _ ≤ 512 * u0 := by linarith
  ·
    intro t
    have h_step_9294 : ∀ a b, IntervalIntegrable (fun u => ∑ r ∈ Finset.range R, c r * h r u - integralComplexFinsetDef γ ψ u0 T Δ R τ u) volume a b :=
      measure_of_measurable_lem_6 (h_step_6425.sub h_step_50624) (K := 18) fun u => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (integralComplexFinsetDef γ ψ u0 T Δ R τ u)
        linarith [h_step_44313 u, h_step_14746 u]
    refine (integral_norm_le_of_measure_lem_2 aux_sym_4786 (h_step_9294 0 T) t).trans ?_
    have h_step_1066 : ∀ a b, IntervalIntegrable (fun u => |∑ r ∈ Finset.range R, c r * h r u -
        integralComplexFinsetDef γ ψ u0 T Δ R τ u|) volume a b := fun a b => (h_step_9294 a b).abs
    rw [integral_finset_eq_of_measure_lem_2 h_step_36501 hRT h_step_1066 (fun u hu _ => by
      rw [h_step_41008 u hu, eq_zero_of_complex_lem_67 h_step_36501 τ (Or.inr hu)]
      norm_num)]
    calc ∑ r ∈ Finset.range R, ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ,
          |∑ r ∈ Finset.range R, c r * h r u - integralComplexFinsetDef γ ψ u0 T Δ R τ u|
        ≤ ∑ r ∈ Finset.range R, 64 * β / Δ *
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := Finset.mem_range.1 hr
          rw [integral_eq_lem_74 (h_step_41349 r) (g' := fun u => c r *
              |h r u - (∫ v in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, h r v) / Δ|) (fun u hu => by
            simp only
            rw [finset_sum_eq_lem_45 h_step_36501 hr' h c h_step_7629 hu.1.le (by rw [← h_step_18575]; exact hu.2),
              integral_eq_of_complex_lem_2 h_step_36501 hr' τ hu.1.le hu.2, ← hc r hr', ← abs_of_nonneg (hc0 r), ← abs_mul,
              abs_of_nonneg (hc0 r)]
            congr 1
            ring)]
          rw [intervalIntegral.integral_const_mul, ← hc r hr', h_step_18575]
          have := mul_le_mul_of_nonneg_left (h_step_398 r) (hc0 r)
          linarith
      _ = 64 * β / Δ * ∑ r ∈ Finset.range R,
            ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ u0 T τ u := (Finset.mul_sum _ _ _).symm
      _ ≤ 64 * β / Δ * (2 * logDef_16 u0 T) := by gcongr
      _ = 128 * (1 / Δ) * logDef_16 u0 T * β := by ring
  ·
    intro t ht
    have h_step_8812 : eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - integralComplexFinsetDef γ ψ u0 T Δ R τ u) (Set.Icc 0 T) ≤ ENNReal.ofReal (68 * (1 / Δ) * logDef_16 u0 T) := by
      refine (aux_le_lem_9180 _ _ _).trans ?_
      refine (add_le_add h_step_33782 h_step_54617).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    have hbv : BoundedVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - integralComplexFinsetDef γ ψ u0 T Δ R τ u) (Set.Icc 0 T) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_step_8812
    have h_step_24862 : ∀ u ∈ Set.Icc 0 T, |∑ r ∈ Finset.range R, c r * h r u - integralComplexFinsetDef γ ψ u0 T Δ R τ u| ≤ 18 :=
      fun u _ => by
        have := abs_sub (∑ r ∈ Finset.range R, c r * h r u) (integralComplexFinsetDef γ ψ u0 T Δ R τ u)
        linarith [h_step_44313 u, h_step_14746 u]
    refine (norm_le_of_measurable_lem_2 aux_sym_4786 (h_step_6425.sub h_step_50624) hbv h_step_24862 ht).trans ?_
    have h_step_714 : (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - integralComplexFinsetDef γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal ≤ 68 * (1 / Δ) * logDef_16 u0 T :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) h_step_8812
    have hmM : 1 ≤ (1 / Δ) * logDef_16 u0 T := by
      have : 1 ≤ 1 / Δ := by rw [le_div_iff₀ h_step_36501]; linarith
      nlinarith
    rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
    have e1 : 208 * (1 / Δ) * logDef_16 u0 T = 208 * ((1 / Δ) * logDef_16 u0 T) := by ring
    have e2 : 68 * (1 / Δ) * logDef_16 u0 T = 68 * ((1 / Δ) * logDef_16 u0 T) := by ring
    rw [e1]
    rw [e2] at h_step_714
    show 2 * (2 * 18 + (eVariationOn (fun u => ∑ r ∈ Finset.range R, c r * h r u - integralComplexFinsetDef γ ψ u0 T Δ R τ u) (Set.Icc 0 T)).toReal) ≤ 208 * ((1 / Δ) * logDef_16 u0 T)
    linarith

end aux_sym_10207.AuxNs1330
