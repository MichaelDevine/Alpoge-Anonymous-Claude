module

public import Proofs.ConvexMeasure.HeightsNormIff
public import Proofs.ConvexMeasure.HeightsMeasurableEq70

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

theorem CoreArithmeticNs226.ConvexMeasureSitesNs2.tendsto_log_eq_lem_6 {R : ConvexMeasureNs2052} {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := h.2.1.tendsto_log_le_lem_10.1

theorem CoreArithmeticNs226.ConvexMeasureSitesNs2.tendsto_log_eventually_lem {R : ConvexMeasureNs2052} {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun _ hi => Real.log_pos (by exact_mod_cast hi)

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

theorem tendsto_eventually_lem_24 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.tendsto_eventually_lem_44).mono_left R.hU

theorem tendsto_log_eventually_lem_8 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendsto_eventually_lem_24.eventually_ge_atTop 1).and (R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1)

theorem tendsto_eq_of_log_lem_2 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine (h.tendsto_log_eq_lem_6.mul hf).congr' ?_
  filter_upwards [h.tendsto_log_eventually_lem, S.tendsto_log_eventually_lem_8] with i hu ⟨h₁, h₂⟩
  field_simp

theorem tendsto_log_eq_lem_22 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div h.tendsto_log_eq_lem_6 hd.ne').congr' ?_
  filter_upwards [h.tendsto_log_eventually_lem, S.tendsto_log_eventually_lem_8] with i hu ⟨h₁, h₂⟩
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem CoreArithmeticNs42.tendsto_eq_lem_494 {x : S.X} {y} (h : S.CoreArithmeticNs42 y x.1) :
    Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (norm_integral_eq_of_measurable_lem x)) := (CoreArithmeticNs42.tendsto_eq_lem_524 h).1

theorem CoreArithmeticNs42.tendsto_eq_lem_296 {x z : S.X} {y y'} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := CoreArithmeticNs42.tendsto_eq_lem_554 h h'

theorem core_arithmetic_exists_lem_296 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.core_arithmetic_eq_lem_244 a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.CoreArithmeticNs42 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (c * S.lam i) := by
  obtain ⟨y, hy, ht, int⟩ := S.convex_measure_exists_lem_448 (a := c) (x := x) (ConvexMeasureCalculusNs.mono hx hc)
  refine ⟨y, hy, ht, fun i => ?_⟩
  have := int i
  rwa [NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast] at this

theorem core_arithmetic_eq_zero_lem_720 (a : ℝ≥0) (x : S.X) : S.convex_measure_le_lem_8 a x ∈ S.core_arithmetic_eq_lem_244 (2 * a) := S.convex_measure_mem_lem_234 a x.1 x.2

namespace ConvexMeasureNs1254.CoreArithmeticNs134
variable {v : S.ConvexMeasureNs1254} (h : v.CoreArithmeticNs134)
include h

theorem convex_measure_eq_zero_lem_246 (p : v.B) : v.convexMeasureDef_398 0 p = 0 := by
  simpa [ConvexMeasureNs1358.zero_smul'] using h.convex_measure_eq_lem_1024 0 0 p

theorem core_arithmetic_le_lem_5390 (x y : S.X) (p q : v.B) :
    v.convexMeasureDef_398 x p - v.convexMeasureDef_398 y q ≤ dist x y * dist p (v.ν 0) + norm_integral_eq_of_measurable_lem y * dist p q := by
  have h₁ := h.core_arithmetic_le_lem_1526 x y p (v.ν 0)
  have h₂ := h.core_arithmetic_le_lem_1526 y 0 p q
  rw [h.core_arithmetic_eq_zero_lem_512, h.core_arithmetic_eq_zero_lem_512] at h₁
  rw [h.convex_measure_eq_zero_lem_246, h.convex_measure_eq_zero_lem_246] at h₂
  rw [norm_integral_eq_of_measurable_lem]
  linarith

theorem tendsto_eq_lem_414 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.convexMeasureDef_398 (x a) (p a)) l (𝓝 (v.convexMeasureDef_398 x₀ p₀)) := by
  have derivDef_58 := tendsto_iff_dist_tendsto_zero.1 hx
  have dp := tendsto_iff_dist_tendsto_zero.1 hp
  have up := (derivDef_58.mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add (dp.const_mul (norm_integral_eq_of_measurable_lem x₀))
  have low := (derivDef_58.mul_const (dist p₀ (v.ν 0))).add ((hx.dist (tendsto_const_nhds (x := 0))).mul dp)
  simp only [zero_mul, mul_zero, add_zero] at up low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using low.const_sub (v.convexMeasureDef_398 x₀ p₀))
    (by simpa using up.const_add (v.convexMeasureDef_398 x₀ p₀)) (fun a => ?_) fun a => ?_
  · have := h.core_arithmetic_le_lem_5390 x₀ (x a) p₀ (p a)
    rw [dist_comm x₀, dist_comm p₀ (p a), norm_integral_eq_of_measurable_lem] at this
    linarith
  · linarith [h.core_arithmetic_le_lem_5390 (x a) x₀ (p a) p₀]

theorem cont_tendsto_eq_lem : Continuous v.ν :=
  (LipschitzWith.mk_one h.prop_fld_1490).continuous

theorem tendsto_eq_lem_62 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.convexMeasureDef_398 (S.convex_measure_le_lem_8 a y) (v.ν (ξ • S.convex_measure_le_lem_8 a z))) atTop (𝓝 (v.convexMeasureDef_398 y (v.ν (ξ • z)))) :=
  h.tendsto_eq_lem_414 (S.tendsto_eq_lem_298 y) ((h.cont_tendsto_eq_lem.tendsto _).comp
    ((ConvexMeasureNs1358.cont_abs_eq_lem_16.tendsto (ξ, z)).comp (tendsto_const_nhds.prodMk_nhds (S.tendsto_eq_lem_298 z))))
end ConvexMeasureNs1254.CoreArithmeticNs134
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
