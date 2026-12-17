module

public import Proofs.Measure.MeasureIntegralComplex21
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace aux_sym_10207.AuxNs1330.MeasurableMeasureNs40

open MeasureTheory

variable {G : Type*}

theorem measurable_lem_16 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (aux_sym_7892 η ψ s) := by
  unfold aux_sym_7892
  exact Measurable.ite measurableSet_Ici
    (measurable_from_nat.comp (Measurable.nat_floor ((measurable_id.sub_const _).div_const _)))
    measurable_const

theorem aux_le_lem_5552 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (B : ℝ) {u : ℝ} (hu : u ≤ B) :
    |aux_sym_7892 η ψ s u| ≤ ∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |ψ k| := by
  unfold aux_sym_7892
  split_ifs with h
  · refine Finset.single_le_sum (f := fun k => |ψ k|) (fun k _ => abs_nonneg _) ?_
    rw [Finset.mem_range, Nat.lt_add_one_iff]
    refine Nat.floor_le_floor ?_
    rcases lt_trichotomy η 0 with hη | hη | hη
    · have h1 : (u - s * η) / η ≤ 0 := div_nonpos_iff.mpr (Or.inl ⟨by linarith, hη.le⟩)
      exact h1.trans (by positivity)
    · simp [hη]
    · rw [abs_of_pos hη]
      exact (div_le_div_of_nonneg_right (by linarith) hη.le).trans
        (div_le_div_of_nonneg_right (le_abs_self _) hη.le)
  · rw [abs_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem aux_le_lem_3623 {η : ℝ} {ψ : ℕ → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (s : ℕ) (u : ℝ) :
    0 ≤ aux_sym_7892 η ψ s u := by
  unfold aux_sym_7892
  split_ifs
  · exact hψ _
  · exact le_rfl

theorem measurable_lem_142 (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_step_23458 : G) (n s : ℕ) (τ : G) :
    Measurable (auxDef_12545 η φ h_step_23458 n s τ) := by
  by_cases h : h_step_23458 = τ
  · have e : auxDef_12545 η φ h_step_23458 n s τ = aux_sym_7892 η (φ τ ⌊(s : ℝ) * η⌋₊ n) s := by
      funext u; simp [auxDef_12545, h]
    rw [e]; exact measurable_lem_16 _ _ _
  · have e : auxDef_12545 η φ h_step_23458 n s τ = fun _ => 0 := by
      funext u; simp [auxDef_12545, h]
    rw [e]; exact measurable_const

theorem aux_le_lem_4124 (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_step_23458 : G) (n s : ℕ) (τ : G) (B : ℝ) :
    ∃ C : ℝ, ∀ u ≤ B, |auxDef_12545 η φ h_step_23458 n s τ u| ≤ C := by
  refine ⟨∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |φ τ ⌊(s : ℝ) * η⌋₊ n k|, fun u hu => ?_⟩
  by_cases h : h_step_23458 = τ
  · simp only [auxDef_12545, h, ite_true]
    exact aux_le_lem_5552 _ _ _ _ hu
  · simp only [auxDef_12545, h, ite_false, abs_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem sum_of_finset_lem {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℝ) (B : ℝ)
    (hb : ∀ i ∈ s, ∃ C : ℝ, ∀ u ≤ B, |h i u| ≤ C) : ∃ C : ℝ, ∀ u ≤ B, |∑ i ∈ s, h i u| ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun u _ => by simp⟩
  | @insert a s ha ih =>
    obtain ⟨C1, aux_sym_9197⟩ := hb a (Finset.mem_insert_self a s)
    obtain ⟨aux_sym_2246, aux_sym_2752⟩ := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    refine ⟨C1 + aux_sym_2246, fun u hu => ?_⟩
    rw [Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add (aux_sym_9197 u hu) (aux_sym_2752 u hu))

theorem measure_of_measurable_lem_6 {f : ℝ → ℝ} (hf : Measurable f) {T C : ℝ}
    (hC : ∀ u ∈ Set.uIcc 0 T, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  refine IntegrableOn.intervalIntegrable ?_
  refine Measure.integrableOn_of_bounded (M := C) isCompact_uIcc.measure_lt_top.ne
    hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIcc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs]
  exact hC u hu

theorem aux_le_lem_1119 {T u : ℝ} (hu : u ∈ Set.uIcc 0 T) : u ≤ |T| ∧ -u ≤ |T| := by
  rcases Set.mem_uIcc.mp hu with h | h
  · exact ⟨h.2.trans (le_abs_self T), by linarith [abs_nonneg T]⟩
  · exact ⟨h.2.trans (abs_nonneg T), by linarith [neg_abs_le T]⟩

theorem measure_exp_of_measurable_lem {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {T C D d : ℝ} (hd : 0 ≤ d) (hC : ∀ u ≤ |T|, |f u| ≤ C) (hD : ∀ u ≤ |T|, |g u| ≤ D) :
    IntervalIntegrable (fun u => f (u - d) * g u * Real.exp (-u)) volume 0 T := by
  refine measure_of_measurable_lem_6 (C := C * D * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := aux_le_lem_1119 hu
  rw [abs_mul, abs_mul, Real.abs_exp]
  have h1 := hC (u - d) (by linarith [hu'.1])
  have h2 := hD u hu'.1
  have h3 : Real.exp (-u) ≤ Real.exp |T| := Real.exp_le_exp.mpr hu'.2
  have aux_sym_9176 : 0 ≤ C := (abs_nonneg _).trans h1
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h2
  exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) aux_sym_9176) h3 (Real.exp_pos _).le (mul_nonneg aux_sym_9176 hD0)

theorem measure_exp_of_measurable_lem_2 {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) :
    IntervalIntegrable (fun u => f u * Real.exp (-u)) volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  refine measure_of_measurable_lem_6 (C := C * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := aux_le_lem_1119 hu
  rw [abs_mul, Real.abs_exp]
  have h1 := hC u hu'.1
  exact mul_le_mul h1 (Real.exp_le_exp.mpr hu'.2) (Real.exp_pos _).le ((abs_nonneg _).trans h1)

theorem measure_of_measurable_lem_4 {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  exact measure_of_measurable_lem_6 hf fun u hu => hC u (aux_le_lem_1119 hu).1

variable [Fintype G]

theorem sum_eq_of_finset_lem_129 {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    integralSumDef_3 T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, integralSumDef_3 T (Y i) := by
  unfold integralSumDef_3
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum fun i hi => measure_exp_of_measurable_lem_2 (hm i hi τ) (hb i hi τ)

theorem sum_lem_234 {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    aux_sym_127 T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, aux_sym_127 T (Y i) := by
  unfold aux_sym_127
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_finsetSum fun i hi => measure_of_measurable_lem_4 (hm i hi τ) (hb i hi τ)

theorem aux_eq_lem_4385 (T c : ℝ) (Y : G → ℝ → ℝ) :
    integralSumDef_3 T (fun τ u => c * Y τ u) = c * integralSumDef_3 T Y := by
  unfold integralSumDef_3
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  ring

theorem aux_eq_lem_3022 (T c : ℝ) (Y : G → ℝ → ℝ) :
    aux_sym_127 T (fun τ u => c * Y τ u) = c * aux_sym_127 T Y := by
  unfold aux_sym_127
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_const_mul _ _

theorem aux_le_lem_9792 (T : ℝ) (Y : G → ℝ → ℝ) (hY : ∀ τ u, 0 ≤ Y τ u) :
    0 ≤ integralSumDef_3 T Y * aux_sym_127 T Y ∧ (0 ≤ T → 0 ≤ integralSumDef_3 T Y ∧ 0 ≤ aux_sym_127 T Y) ∧
      (T ≤ 0 → integralSumDef_3 T Y ≤ 0 ∧ aux_sym_127 T Y ≤ 0) := by
  have hpos : 0 ≤ T → 0 ≤ integralSumDef_3 T Y ∧ 0 ≤ aux_sym_127 T Y := fun hT =>
    ⟨Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
        mul_nonneg (hY τ u) (Real.exp_pos _).le,
      Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ => hY τ u⟩
  have hneg : T ≤ 0 → integralSumDef_3 T Y ≤ 0 ∧ aux_sym_127 T Y ≤ 0 := fun hT => by
    refine ⟨Finset.sum_nonpos fun τ _ => ?_, Finset.sum_nonpos fun τ _ => ?_⟩
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => mul_nonneg (hY τ u) (Real.exp_pos _).le
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => hY τ u
  refine ⟨?_, hpos, hneg⟩
  rcases le_total 0 T with hT | hT
  · exact mul_nonneg (hpos hT).1 (hpos hT).2
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg hT).1 (hneg hT).2

end aux_sym_10207.AuxNs1330.MeasurableMeasureNs40
