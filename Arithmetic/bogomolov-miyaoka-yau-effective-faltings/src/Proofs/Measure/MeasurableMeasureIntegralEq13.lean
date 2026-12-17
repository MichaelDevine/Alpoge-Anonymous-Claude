module

public import Proofs.Measure.MeasurableMeasureIntegrable11

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs6342

theorem measure_eq_of_ennreal_lem {L : ℝ} [Fact (0 < L)] {θ : AddCircle L} (hθ : DenseRange fun n : ℤ => n • θ)
    (ν : Measure (AddCircle L)) [IsFiniteMeasure ν] (h : ν.map (θ + ·) = ν) (h1 : ν Set.univ = ENNReal.ofReal L) :
    ν = volume := by
  have comp : ∀ s t : AddCircle L, ν.map (s + ·) = ν → ν.map (t + ·) = ν → ν.map (s + t + ·) = ν :=
    fun s t hs ht => by
      conv_rhs => rw [← hs, ← ht, Measure.map_map (by fun_prop) (by fun_prop)]
      exact congrArg ν.map (funext fun x => add_assoc s t x)
  have neg : ν.map (-θ + ·) = ν := by
    conv_lhs => rw [← h, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have orbit : ∀ n : ℤ, ν.map (n • θ + ·) = ν := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => simpa only [add_smul, one_smul] using comp _ _ ih h
    | pred n ih => simpa only [sub_eq_add_neg, add_smul, neg_smul, one_smul] using comp _ _ ih neg
  have : ν.IsAddLeftInvariant := ⟨fun t => ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => by
    have cont : Continuous fun s : AddCircle L => ∫ x, f (s + x) ∂ν := by
      simpa using continuous_parametric_integral_of_continuous (μ := ν)
        (f := fun s x : AddCircle L => f (s + x)) (by fun_prop) isCompact_univ
    have int : ∀ s : AddCircle L, ∫ x, f x ∂ν.map (s + ·) = ∫ x, f (s + x) ∂ν := fun s =>
      integral_map (by fun_prop) f.continuous.aestronglyMeasurable
    rw [int]
    exact hθ.induction_on t (isClosed_eq cont continuous_const) fun n => by rw [← int, orbit]⟩
  have e := Measure.isAddInvariant_eq_smul_of_compactSpace ν volume
  rw [e, Measure.smul_apply, AddCircle.measure_univ, ENNReal.smul_def, smul_eq_mul] at h1
  rw [e, ENNReal.coe_eq_one.1 ((ENNReal.mul_eq_right (by simpa using Fact.out) ENNReal.ofReal_ne_top).1 h1),
    one_smul]

variable {p : ℕ} [hp : Fact p.Prime]
instance h_step_53103 : Fact (0 < Real.log p) := ⟨Real.log_pos aux_lt_lem_633⟩

def logDef_117 (p : ℕ) (μ : ℝ) : AddCircle (Real.log p) := (Real.log μ : ℝ)
def primeExpLogDef (p : ℕ) [Fact p.Prime] (x : AddCircle (Real.log p)) : ℝ :=
  Real.exp (AddCircle.measurableEquivIco (Real.log p) 0 x)

omit hp in
theorem measurable_lem_46 : Measurable (logDef_117 p) := AddCircle.measurable_mk'.comp Real.measurable_log
theorem measurable_lem_53 : Measurable (primeExpLogDef p) :=
  Real.measurable_exp.comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIco _ 0).measurable)
omit hp in
theorem aux_sym_5507 {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : Real.log μ ∈ Set.Ico 0 (0 + Real.log p) :=
  ⟨Real.log_nonneg h.1, by rw [zero_add]; exact Real.log_lt_log (one_pos.trans_le h.1) h.2⟩
theorem aux_eq_lem_12832 {μ : ℝ} (h : μ ∈ Set.Ico (1 : ℝ) p) : primeExpLogDef p (logDef_117 p μ) = μ :=
  (congrArg Real.exp (AddCircle.equivIco_coe_of_mem (aux_sym_5507 h))).trans (Real.exp_log (one_pos.trans_le h.1))
theorem eq_of_measure_lem_6 {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : (m.map (logDef_117 p)).map (primeExpLogDef p) = m := by
  rw [Measure.map_map measurable_lem_53 measurable_lem_46]
  exact (Measure.map_congr (Filter.mem_of_superset h fun _ => aux_eq_lem_12832)).trans Measure.map_id
theorem aux_eq_lem_6478 {c μ : ℝ} (hc : 0 < c) (h : 0 < μ) : logDef_117 p (aux_sym_7321 p c μ) = logDef_117 p c + logDef_117 p μ := by
  rw [logDef_117, logDef_117, logDef_117, log_eq_lem_17 (mul_pos hc h), Real.log_mul hc.ne' h.ne', AddCircle.coe_sub, AddCircle.coe_add,
    ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

theorem measure_log_eq_lem : (measureEnnrealDef p).map Real.log = volume.restrict (Set.Ico 0 (0 + Real.log p)) := by
  ext A hA
  have hB : MeasurableSet (Real.log ⁻¹' A ∩ Set.Ico (1 : ℝ) p) :=
    (Real.measurable_log hA).inter measurableSet_Ico
  have pos : ∀ μ ∈ Real.log ⁻¹' A ∩ Set.Ico (1 : ℝ) p, 0 < μ := fun μ h => one_pos.trans_le h.2.1
  have aux_sym_4418 : Real.log '' (Real.log ⁻¹' A ∩ Set.Ico (1 : ℝ) p) = A ∩ Set.Ico 0 (0 + Real.log p) := by
    refine Set.Subset.antisymm (by rintro _ ⟨μ, h, rfl⟩; exact ⟨h.1, aux_sym_5507 h.2⟩) fun t ht => ?_
    refine ⟨Real.exp t, ⟨by simpa using ht.1, Real.one_le_exp ht.2.1, ?_⟩, Real.log_exp t⟩
    rw [← Real.lt_log_iff_exp_lt (one_pos.trans aux_lt_lem_633), ← zero_add (Real.log p)]
    exact ht.2.2
  have := lintegral_image_eq_lintegral_abs_deriv_mul hB
    (fun μ h => (Real.hasDerivAt_log (pos μ h).ne').hasDerivWithinAt) (Real.log_injOn_pos.mono pos) 1
  rw [aux_sym_4418] at this
  rw [Measure.map_apply Real.measurable_log hA, measureEnnrealDef, withDensity_apply _ (Real.measurable_log hA),
    Measure.restrict_restrict (Real.measurable_log hA), Measure.restrict_apply hA, ← setLIntegral_one, ← Pi.one_def,
    this]
  refine setLIntegral_congr_fun hB fun μ h => ?_
  simp [abs_of_pos (pos μ h)]

theorem measure_eq_lem_2 : (measureEnnrealDef p).map (logDef_117 p) = volume := by
  rw [← (AddCircle.measurePreserving_mk (Real.log p) 0).map_eq, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← measure_log_eq_lem, Measure.map_map AddCircle.measurable_mk' Real.measurable_log]
  rfl

omit hp in
theorem aux_eq_zero_lem_885 : measureEnnrealDef p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (by rw [Measure.restrict_apply measurableSet_Ico.compl]; simp)

theorem aux_lem_6101 (h3 : 3 ≤ p) : DenseRange fun n : ℤ => n • logDef_117 p √2 := by
  rw [AddCircle.denseRange_zsmul_iff, addOrderOf_eq_zero_iff']
  intro n hn h
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff _).1 ((AddCircle.coe_nsmul ..).trans h)
  have aux_sym_5854 : 0 < Real.log p := Fact.out
  have aux_sym_5382 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.log_sqrt zero_le_two, zsmul_eq_mul, nsmul_eq_mul] at hk
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (a := k) (by
    have : (0 : ℝ) ≤ k * Real.log p := hk ▸ by positivity
    exact_mod_cast nonneg_of_mul_nonneg_left this aux_sym_5854)
  have e : ((p ^ (2 * k) : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    refine Real.log_injOn_pos (by simp [hp.out.pos]) (by simp) ?_
    push_cast at hk ⊢
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have dvd : 2 ∣ p ^ (2 * k) := Nat.cast_injective e ▸ dvd_pow_self 2 hn.ne'
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).1 (Nat.prime_two.dvd_of_dvd_pow dvd)
  omega

theorem eq_of_measure_log_lem (h3 : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (aux_sym_7321 p √2) = m) : m = measureEnnrealDef p := by
  rw [← eq_of_measure_lem_6 h0, ← eq_of_measure_lem_6 (aux_eq_zero_lem_885 (p := p)), measure_eq_lem_2]
  refine congrArg _ (measure_eq_of_ennreal_lem (aux_lem_6101 h3) _ ?_ ?_)
  · conv_rhs => rw [← h]
    rw [Measure.map_map (by fun_prop) measurable_lem_46, Measure.map_map measurable_lem_46 (measurable_lem_28 _)]
    refine Measure.map_congr (Filter.mem_of_superset h0 fun μ hμ => ?_)
    exact (aux_eq_lem_6478 (by positivity) (one_pos.trans_le hμ.1)).symm
  · rw [Measure.map_apply measurable_lem_46 .univ, Set.preimage_univ, ← h1, ofReal_measureReal]

end aux_sym_4249.aux_sym_1256.AuxNs6342
