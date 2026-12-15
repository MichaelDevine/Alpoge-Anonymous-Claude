module

public import Proofs.ConvexMeasure.ConvexMeasureNs374ConvexMeasureLePart2
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs758

open MeasureTheory

variable {G : Type*}

theorem measurable_abs_sum_le_lem (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (coreArithmeticDef_2130 η ψ s) := by
  unfold coreArithmeticDef_2130
  exact Measurable.ite measurableSet_Ici
    (measurable_from_nat.comp (Measurable.nat_floor ((measurable_id.sub_const _).div_const _)))
    measurable_const

theorem abs_sum_le_lem_120 (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) (B : ℝ) {u : ℝ} (hu : u ≤ B) :
    |coreArithmeticDef_2130 η ψ s u| ≤ ∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |ψ k| := by
  unfold coreArithmeticDef_2130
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

theorem convex_measure_le_lem_1462 {η : ℝ} {ψ : ℕ → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (s : ℕ) (u : ℝ) :
    0 ≤ coreArithmeticDef_2130 η ψ s u := by
  unfold coreArithmeticDef_2130
  split_ifs
  · exact hψ _
  · exact le_rfl

theorem measurable_prop_lem_68 (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_lt_hyp_930 : G) (n s : ℕ) (τ : G) :
    Measurable (convexMeasureDef_786 η φ h_lt_hyp_930 n s τ) := by
  by_cases h : h_lt_hyp_930 = τ
  · have e : convexMeasureDef_786 η φ h_lt_hyp_930 n s τ = coreArithmeticDef_2130 η (φ τ ⌊(s : ℝ) * η⌋₊ n) s := by
      funext u; simp [convexMeasureDef_786, h]
    rw [e]; exact measurable_abs_sum_le_lem _ _ _
  · have e : convexMeasureDef_786 η φ h_lt_hyp_930 n s τ = fun _ => 0 := by
      funext u; simp [convexMeasureDef_786, h]
    rw [e]; exact measurable_const

theorem abs_le_lem_924 (η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (h_lt_hyp_930 : G) (n s : ℕ) (τ : G) (B : ℝ) :
    ∃ C : ℝ, ∀ u ≤ B, |convexMeasureDef_786 η φ h_lt_hyp_930 n s τ u| ≤ C := by
  refine ⟨∑ k ∈ Finset.range (⌊|B - s * η| / |η|⌋₊ + 1), |φ τ ⌊(s : ℝ) * η⌋₊ n k|, fun u hu => ?_⟩
  by_cases h : h_lt_hyp_930 = τ
  · simp only [convexMeasureDef_786, h, ite_true]
    exact abs_sum_le_lem_120 _ _ _ _ hu
  · simp only [convexMeasureDef_786, h, ite_false, abs_zero]
    exact Finset.sum_nonneg fun k _ => abs_nonneg _

theorem card_sum_mem_of_mvpoly_poly_lem {ι : Type*} (s : Finset ι) (h : ι → ℝ → ℝ) (B : ℝ)
    (hb : ∀ i ∈ s, ∃ C : ℝ, ∀ u ≤ B, |h i u| ≤ C) : ∃ C : ℝ, ∀ u ≤ B, |∑ i ∈ s, h i u| ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun u _ => by simp⟩
  | @insert a s ha ih =>
    obtain ⟨C1, val_fld_5610⟩ := hb a (Finset.mem_insert_self a s)
    obtain ⟨ArtinGaloisNs674, val_fld_1540⟩ := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    refine ⟨C1 + ArtinGaloisNs674, fun u hu => ?_⟩
    rw [Finset.sum_insert ha]
    exact (abs_add_le _ _).trans (add_le_add (val_fld_5610 u hu) (val_fld_1540 u hu))

theorem integrable_prop_of_measurable_abs_lem_18 {f : ℝ → ℝ} (hf : Measurable f) {T C : ℝ}
    (hC : ∀ u ∈ Set.uIcc 0 T, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  refine IntegrableOn.intervalIntegrable ?_
  refine Measure.integrableOn_of_bounded (M := C) isCompact_uIcc.measure_lt_top.ne
    hf.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIcc).mpr (Filter.Eventually.of_forall fun u hu => ?_)
  rw [Real.norm_eq_abs]
  exact hC u hu

theorem integrable_measurable_exp_le_lem {T u : ℝ} (hu : u ∈ Set.uIcc 0 T) : u ≤ |T| ∧ -u ≤ |T| := by
  rcases Set.mem_uIcc.mp hu with h | h
  · exact ⟨h.2.trans (le_abs_self T), by linarith [abs_nonneg T]⟩
  · exact ⟨h.2.trans (abs_nonneg T), by linarith [neg_abs_le T]⟩

theorem integrable_exp_eq_of_measurable_abs_lem {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {T C D d : ℝ} (hd : 0 ≤ d) (hC : ∀ u ≤ |T|, |f u| ≤ C) (hD : ∀ u ≤ |T|, |g u| ≤ D) :
    IntervalIntegrable (fun u => f (u - d) * g u * Real.exp (-u)) volume 0 T := by
  refine integrable_prop_of_measurable_abs_lem_18 (C := C * D * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := integrable_measurable_exp_le_lem hu
  rw [abs_mul, abs_mul, Real.abs_exp]
  have h1 := hC (u - d) (by linarith [hu'.1])
  have h2 := hD u hu'.1
  have h3 : Real.exp (-u) ≤ Real.exp |T| := Real.exp_le_exp.mpr hu'.2
  have val_fld_5594 : 0 ≤ C := (abs_nonneg _).trans h1
  have hD0 : 0 ≤ D := (abs_nonneg _).trans h2
  exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) val_fld_5594) h3 (Real.exp_pos _).le (mul_nonneg val_fld_5594 hD0)

theorem integrable_exp_eq_of_measurable_abs_lem_2 {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) :
    IntervalIntegrable (fun u => f u * Real.exp (-u)) volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  refine integrable_prop_of_measurable_abs_lem_18 (C := C * Real.exp |T|) (by fun_prop) fun u hu => ?_
  have hu' := integrable_measurable_exp_le_lem hu
  rw [abs_mul, Real.abs_exp]
  have h1 := hC u hu'.1
  exact mul_le_mul h1 (Real.exp_le_exp.mpr hu'.2) (Real.exp_pos _).le ((abs_nonneg _).trans h1)

theorem integrable_prop_of_measurable_abs_lem_8 {f : ℝ → ℝ} (hf : Measurable f) {T : ℝ}
    (hb : ∃ C : ℝ, ∀ u ≤ |T|, |f u| ≤ C) : IntervalIntegrable f volume 0 T := by
  obtain ⟨C, hC⟩ := hb
  exact integrable_prop_of_measurable_abs_lem_18 hf fun u hu => hC u (integrable_measurable_exp_le_lem hu).1

variable [Fintype G]

theorem sum_mem_of_measurable_abs_lem {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    sumIntegralDef_10 T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, sumIntegralDef_10 T (Y i) := by
  unfold sumIntegralDef_10
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum fun i hi => integrable_exp_eq_of_measurable_abs_lem_2 (hm i hi τ) (hb i hi τ)

theorem sum_eq_of_cont_measurable_lem {ι : Type*} (s : Finset ι) (T : ℝ) (Y : ι → G → ℝ → ℝ)
    (hm : ∀ i ∈ s, ∀ τ, Measurable (Y i τ))
    (hb : ∀ i ∈ s, ∀ τ, ∃ C : ℝ, ∀ u ≤ |T|, |Y i τ u| ≤ C) :
    mass_2 T (fun τ u => ∑ i ∈ s, Y i τ u) = ∑ i ∈ s, mass_2 T (Y i) := by
  unfold mass_2
  beta_reduce
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_finsetSum fun i hi => integrable_prop_of_measurable_abs_lem_8 (hm i hi τ) (hb i hi τ)

theorem convex_measure_eq_lem_2006 (T c : ℝ) (Y : G → ℝ → ℝ) :
    sumIntegralDef_10 T (fun τ u => c * Y τ u) = c * sumIntegralDef_10 T Y := by
  unfold sumIntegralDef_10
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext u
  ring

theorem matrix_linear_eq_lem_2422 (T c : ℝ) (Y : G → ℝ → ℝ) :
    mass_2 T (fun τ u => c * Y τ u) = c * mass_2 T Y := by
  unfold mass_2
  beta_reduce
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact intervalIntegral.integral_const_mul _ _

theorem convex_measure_le_lem_3990 (T : ℝ) (Y : G → ℝ → ℝ) (hY : ∀ τ u, 0 ≤ Y τ u) :
    0 ≤ sumIntegralDef_10 T Y * mass_2 T Y ∧ (0 ≤ T → 0 ≤ sumIntegralDef_10 T Y ∧ 0 ≤ mass_2 T Y) ∧
      (T ≤ 0 → sumIntegralDef_10 T Y ≤ 0 ∧ mass_2 T Y ≤ 0) := by
  have hpos : 0 ≤ T → 0 ≤ sumIntegralDef_10 T Y ∧ 0 ≤ mass_2 T Y := fun hT =>
    ⟨Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ =>
        mul_nonneg (hY τ u) (Real.exp_pos _).le,
      Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT fun u _ => hY τ u⟩
  have hneg : T ≤ 0 → sumIntegralDef_10 T Y ≤ 0 ∧ mass_2 T Y ≤ 0 := fun hT => by
    refine ⟨Finset.sum_nonpos fun τ _ => ?_, Finset.sum_nonpos fun τ _ => ?_⟩
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => mul_nonneg (hY τ u) (Real.exp_pos _).le
    · rw [intervalIntegral.integral_symm, neg_nonpos]
      exact intervalIntegral.integral_nonneg hT fun u _ => hY τ u
  refine ⟨?_, hpos, hneg⟩
  rcases le_total 0 T with hT | hT
  · exact mul_nonneg (hpos hT).1 (hpos hT).2
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg hT).1 (hneg hT).2

end ArtinDedekindLSeries.ConvexMeasureNs374.ConvexMeasureNs758
