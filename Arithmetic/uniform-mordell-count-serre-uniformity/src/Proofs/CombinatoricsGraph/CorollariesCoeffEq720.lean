module
public import Proofs.PolynomialRings.CorollariesPolynomialRings838

@[expose] public section

namespace Corollaries

namespace CombinatoricsGraphNs892

open PowerSeries Filter Topology

theorem coeff_eq_lem_720 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (coeffDef_24 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [coeffDef_24, coeff_mk]

theorem abelian_heights_eq_lem_1276 (f : ℂ → ℂ) :
    constantCoeff (coeffDef_24 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eq_lem_720]
  simp

theorem combinatorics_graph_eq_lem_5036 {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    coeffDef_24 f = coeffDef_24 g := by
  ext n
  rw [coeff_eq_lem_720, coeff_eq_lem_720, h.iteratedDeriv_eq n]

theorem core_arithmetic_eq_lem_4804 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    coeffDef_24 (fun s ↦ f s + g s) = coeffDef_24 f + coeffDef_24 g := by
  ext n
  rw [map_add, coeff_eq_lem_720, coeff_eq_lem_720, coeff_eq_lem_720,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem polynomial_rings_eq_lem_6098 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    coeffDef_24 (fun s ↦ f s - g s) = coeffDef_24 f - coeffDef_24 g := by
  ext n
  rw [map_sub, coeff_eq_lem_720, coeff_eq_lem_720, coeff_eq_lem_720,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem coeff_abs_ne_zero_lem_2 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    coeffDef_24 (fun s ↦ f s * g s) = coeffDef_24 f * coeffDef_24 g := by
  ext n
  rw [coeff_eq_lem_720, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_eq_lem_720, coeff_eq_lem_720]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

theorem coeff_eq_lem_452 (c : ℂ) : coeffDef_24 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_eq_lem_720, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem coeff_eq_lem_382 : coeffDef_24 (fun s ↦ s) = X := by
  ext n
  rw [coeff_eq_lem_720, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

theorem polynomial_rings_eq_lem_6530 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : coeffDef_24 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_eq_lem_720, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

def combinatoricsGraphDef_596 : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' ha hb := AnalyticAt.mul ha hb
  one_mem' := analyticAt_const
  add_mem' ha hb := AnalyticAt.add ha hb
  zero_mem' := analyticAt_const
  neg_mem' ha := AnalyticAt.neg ha

theorem combinatorics_graph_eq_lem_2366 (f : combinatoricsGraphDef_596) : AnalyticAt ℂ (f : ℂ → ℂ) 0 := f.2

noncomputable def combinatoricsGraphDef_268 : combinatoricsGraphDef_596 →+* LaurentSeries ℂ where
  toFun f := HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 f)
  map_one' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 fun _ ↦ (1 : ℂ)) = 1
    rw [coeff_eq_lem_452, map_one, map_one]
  map_mul' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 fun s ↦ f.1 s * g.1 s) = _
    rw [coeff_abs_ne_zero_lem_2 f.2 g.2, map_mul]
  map_zero' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 fun _ ↦ (0 : ℂ)) = 0
    rw [coeff_eq_lem_452, map_zero, map_zero]
  map_add' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 fun s ↦ f.1 s + g.1 s) = _
    rw [core_arithmetic_eq_lem_4804 f.2 g.2, map_add]

def combinatoricsGraphDef_296 (t : ℂ) : combinatoricsGraphDef_596 →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) t).comp combinatoricsGraphDef_596.subtype

theorem combinatorics_graph_eventually_lem_30 (t : ℂ) (f : combinatoricsGraphDef_596) : combinatoricsGraphDef_296 t f = (f : ℂ → ℂ) t := rfl

theorem combinatorics_graph_eq_lem_2028 {f g : combinatoricsGraphDef_596}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), combinatoricsGraphDef_296 t f = combinatoricsGraphDef_296 t g) :
    combinatoricsGraphDef_268 f = combinatoricsGraphDef_268 g :=
  congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (combinatorics_graph_eq_lem_5036 h)

theorem combinatorics_graph_eventually_lem_4 {f : combinatoricsGraphDef_596} (h : combinatoricsGraphDef_268 f = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), combinatoricsGraphDef_296 t f = 0 := by
  have h' : coeffDef_24 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h
  exact polynomial_rings_eq_lem_6530 f.2 h'

theorem combinatorics_graph_ne_zero_lem_214 {f : combinatoricsGraphDef_596} (h : combinatoricsGraphDef_296 0 f ≠ 0) : combinatoricsGraphDef_268 f ≠ 0 := by
  intro h0
  have h' : coeffDef_24 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h0
  apply h
  rw [combinatorics_graph_eventually_lem_30, ← abelian_heights_eq_lem_1276 (f : ℂ → ℂ), h', map_zero]

noncomputable def combinatoricsGraphDef_444 (f : combinatoricsGraphDef_596) (h : combinatoricsGraphDef_296 0 f ≠ 0) : combinatoricsGraphDef_596 :=
  ⟨fun t ↦ ((f : ℂ → ℂ) t)⁻¹, AnalyticAt.inv f.2 h⟩

theorem combinatorics_graph_eq_lem_1462 (f : combinatoricsGraphDef_596) (h : combinatoricsGraphDef_296 0 f ≠ 0) (t : ℂ) :
    combinatoricsGraphDef_296 t (combinatoricsGraphDef_444 f h) = (combinatoricsGraphDef_296 t f)⁻¹ := rfl

theorem combinatorics_graph_eq_lem_3030 (f : combinatoricsGraphDef_596) (h : combinatoricsGraphDef_296 0 f ≠ 0) :
    combinatoricsGraphDef_268 (combinatoricsGraphDef_444 f h) = (combinatoricsGraphDef_268 f)⁻¹ := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℂ), combinatoricsGraphDef_296 t f ≠ 0 :=
    (combinatorics_graph_eq_lem_2366 f).continuousAt.eventually_ne h
  have h1 : combinatoricsGraphDef_268 (combinatoricsGraphDef_444 f h * f) = combinatoricsGraphDef_268 1 := combinatorics_graph_eq_lem_2028 (by
    filter_upwards [hc] with t ht
    rw [map_mul, combinatorics_graph_eq_lem_1462, map_one, inv_mul_cancel₀ ht])
  rw [map_mul, map_one] at h1
  exact eq_inv_of_mul_eq_one_left h1

def combinatoricsGraphDef_122 : combinatoricsGraphDef_596 := ⟨fun t ↦ t, analyticAt_id⟩

theorem combinatorics_graph_eq_lem_4542 : combinatoricsGraphDef_268 combinatoricsGraphDef_122 = HahnSeries.single 1 1 := by
  change HahnSeries.ofPowerSeries ℤ ℂ (coeffDef_24 fun t ↦ t) = _
  rw [coeff_eq_lem_382, HahnSeries.ofPowerSeries_X]

end CombinatoricsGraphNs892

end Corollaries
