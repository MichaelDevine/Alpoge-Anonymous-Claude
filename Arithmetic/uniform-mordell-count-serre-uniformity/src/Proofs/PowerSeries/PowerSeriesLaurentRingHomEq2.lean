module
public import Proofs.MvPolynomial.MvpolyPowerSeriesPrime

@[expose] public section

namespace AuxNs3019

namespace PowerSeriesLaurentNs9

open PowerSeries Filter Topology

theorem coeff_eq_lem_140 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (aux_sym_2409 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [aux_sym_2409, coeff_mk]

theorem eq_of_complex_lem_431 (f : ℂ → ℂ) :
    constantCoeff (aux_sym_2409 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_140]
  simp

theorem eq_of_complex_nhds_lem_7 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    aux_sym_2409 f = aux_sym_2409 g := by
  ext n
  rw [coeff_eq_lem_140, coeff_eq_lem_140, h.iteratedDeriv_eq n]

theorem aux_eq_lem_3241 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    aux_sym_2409 (fun s ↦ f s + g s) = aux_sym_2409 f + aux_sym_2409 g := by
  ext n
  rw [map_add, coeff_eq_lem_140, coeff_eq_lem_140, coeff_eq_lem_140,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem eq_of_complex_analytic_lem_12 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    aux_sym_2409 (fun s ↦ f s - g s) = aux_sym_2409 f - aux_sym_2409 g := by
  ext n
  rw [map_sub, coeff_eq_lem_140, coeff_eq_lem_140, coeff_eq_lem_140,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem aux_lem_16942 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    aux_sym_2409 (fun s ↦ f s * g s) = aux_sym_2409 f * aux_sym_2409 g := by
  ext n
  rw [coeff_eq_lem_140, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_eq_lem_140, coeff_eq_lem_140]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

theorem aux_sym_4931 (c : ℂ) : aux_sym_2409 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_eq_lem_140, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem aux_eq_lem_5920 : aux_sym_2409 (fun s ↦ s) = X := by
  ext n
  rw [coeff_eq_lem_140, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

theorem nhds_of_complex_analytic_lem_7 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : aux_sym_2409 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_eq_lem_140, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

def subringComplexAnalyticDef_2 : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' ha hb := AnalyticAt.mul ha hb
  one_mem' := analyticAt_const
  add_mem' ha hb := AnalyticAt.add ha hb
  zero_mem' := analyticAt_const
  neg_mem' ha := AnalyticAt.neg ha

theorem aux_sym_4460 (f : subringComplexAnalyticDef_2) : AnalyticAt ℂ (f : ℂ → ℂ) 0 := f.2

noncomputable def laurentRingHomComplexDef : subringComplexAnalyticDef_2 →+* LaurentSeries ℂ where
  toFun f := HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 f)
  map_one' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 fun _ ↦ (1 : ℂ)) = 1
    rw [aux_sym_4931, map_one, map_one]
  map_mul' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 fun s ↦ f.1 s * g.1 s) = _
    rw [aux_lem_16942 f.2 g.2, map_mul]
  map_zero' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 fun _ ↦ (0 : ℂ)) = 0
    rw [aux_sym_4931, map_zero, map_zero]
  map_add' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 fun s ↦ f.1 s + g.1 s) = _
    rw [aux_eq_lem_3241 f.2 g.2, map_add]

def ringHomComplexDef_29 (t : ℂ) : subringComplexAnalyticDef_2 →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) t).comp subringComplexAnalyticDef_2.subtype

theorem complex_eq_lem_513 (t : ℂ) (f : subringComplexAnalyticDef_2) : ringHomComplexDef_29 t f = (f : ℂ → ℂ) t := rfl

theorem eq_of_complex_eventually_lem_3 {f g : subringComplexAnalyticDef_2}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), ringHomComplexDef_29 t f = ringHomComplexDef_29 t g) :
    laurentRingHomComplexDef f = laurentRingHomComplexDef g :=
  congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (eq_of_complex_nhds_lem_7 h)

theorem aux_sym_984 {f : subringComplexAnalyticDef_2} (h : laurentRingHomComplexDef f = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ringHomComplexDef_29 t f = 0 := by
  have h' : aux_sym_2409 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h
  exact nhds_of_complex_analytic_lem_7 f.2 h'

theorem aux_ne_zero_lem_468 {f : subringComplexAnalyticDef_2} (h : ringHomComplexDef_29 0 f ≠ 0) : laurentRingHomComplexDef f ≠ 0 := by
  intro h0
  have h' : aux_sym_2409 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h0
  apply h
  rw [complex_eq_lem_513, ← eq_of_complex_lem_431 (f : ℂ → ℂ), h', map_zero]

noncomputable def complexAnalyticDef_6 (f : subringComplexAnalyticDef_2) (h : ringHomComplexDef_29 0 f ≠ 0) : subringComplexAnalyticDef_2 :=
  ⟨fun t ↦ ((f : ℂ → ℂ) t)⁻¹, AnalyticAt.inv f.2 h⟩

theorem eq_of_complex_lem_260 (f : subringComplexAnalyticDef_2) (h : ringHomComplexDef_29 0 f ≠ 0) (t : ℂ) :
    ringHomComplexDef_29 t (complexAnalyticDef_6 f h) = (ringHomComplexDef_29 t f)⁻¹ := rfl

theorem aux_eq_lem_8182 (f : subringComplexAnalyticDef_2) (h : ringHomComplexDef_29 0 f ≠ 0) :
    laurentRingHomComplexDef (complexAnalyticDef_6 f h) = (laurentRingHomComplexDef f)⁻¹ := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℂ), ringHomComplexDef_29 t f ≠ 0 :=
    (aux_sym_4460 f).continuousAt.eventually_ne h
  have h1 : laurentRingHomComplexDef (complexAnalyticDef_6 f h * f) = laurentRingHomComplexDef 1 := eq_of_complex_eventually_lem_3 (by
    filter_upwards [hc] with t ht
    rw [map_mul, eq_of_complex_lem_260, map_one, inv_mul_cancel₀ ht])
  rw [map_mul, map_one] at h1
  exact eq_inv_of_mul_eq_one_left h1

def auxDef_1655 : subringComplexAnalyticDef_2 := ⟨fun t ↦ t, analyticAt_id⟩

theorem laurent_eq_lem_15 : laurentRingHomComplexDef auxDef_1655 = HahnSeries.single 1 1 := by
  change HahnSeries.ofPowerSeries ℤ ℂ (aux_sym_2409 fun t ↦ t) = _
  rw [aux_eq_lem_5920, HahnSeries.ofPowerSeries_X]

end PowerSeriesLaurentNs9

end AuxNs3019
