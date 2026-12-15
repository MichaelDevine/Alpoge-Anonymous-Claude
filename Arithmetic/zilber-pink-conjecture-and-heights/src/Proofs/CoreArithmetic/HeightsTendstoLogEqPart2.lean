module
public import Proofs.ConvexMeasure.HeightsNormIffPart2
public import Proofs.ConvexMeasure.HeightsMeasurableEq70Part2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

theorem CoreArithmeticNs226.ConvexMeasureSitesNs2.tendsto_log_eq_lem_6 {R : ConvexMeasureNs2052} {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) :
    Tendsto (fun i => Real.log (𝔭.u i) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) :=
  (ConvexMeasureNs2052.ConvexMeasureNs88.tendsto_log_le_lem_10 h.2.1).1

theorem CoreArithmeticNs226.ConvexMeasureSitesNs2.tendsto_log_eventually_lem {R : ConvexMeasureNs2052} {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) : ∀ᶠ i in (R.U : Filter ℕ), 0 < Real.log (𝔭.u i) :=
  h.1.mono fun i hi => Real.log_pos (by exact_mod_cast hi)

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

theorem tendsto_eventually_lem_24 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.tendsto_eventually_lem_44.mono_left R.hU)

theorem tendsto_log_eventually_lem_8 : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ S.lam i ∧ 1 ≤ R.J i :=
  (S.tendsto_eventually_lem_24.eventually_ge_atTop 1).and (R.tendsto_abs_eventually_lem_2.eventually_ge_atTop 1)

theorem tendsto_eq_of_log_lem_2 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / (Real.log (𝔭.u i) * (S.lam i : ℝ) ^ 2)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (𝔭.depth R * b)) := by
  refine ((CoreArithmeticNs226.ConvexMeasureSitesNs2.tendsto_log_eq_lem_6 h).mul hf).congr' ?_
  filter_upwards [CoreArithmeticNs226.ConvexMeasureSitesNs2.tendsto_log_eventually_lem h, S.tendsto_log_eventually_lem_8] with i hu ⟨hl, matrix_eq_zero_lem_168⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  field_simp

theorem tendsto_log_eq_lem_22 {𝔭 : CoreArithmeticNs226} (h : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) {f : ℕ → ℝ} {b : ℝ}
    (hf : Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 b)) :
    Tendsto (fun i => f i / ((S.lam i : ℝ) ^ 2 * Real.log (𝔭.u i))) (R.U : Filter ℕ) (𝓝 (b / 𝔭.depth R)) := by
  refine (hf.div (CoreArithmeticNs226.ConvexMeasureSitesNs2.tendsto_log_eq_lem_6 h) hd.ne').congr' ?_
  filter_upwards [CoreArithmeticNs226.ConvexMeasureSitesNs2.tendsto_log_eventually_lem h, S.tendsto_log_eventually_lem_8] with i hu ⟨hl, matrix_eq_zero_lem_168⟩
  have : (S.lam i : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

variable {S}
theorem CoreArithmeticNs42.tendsto_eq_lem_494 {x : S.X} {y} (h : S.CoreArithmeticNs42 y x.1) :
    Tendsto (fun i => CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (norm_integral_eq_of_measurable_lem x)) :=
  (ConvexMeasureNs30.CoreArithmeticNs42.tendsto_eq_lem_524 h).1

theorem CoreArithmeticNs42.tendsto_eq_lem_296 {x z : S.X} {y y'} (h : S.CoreArithmeticNs42 y x.1) (h' : S.CoreArithmeticNs42 y' z.1) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) :=
  ConvexMeasureNs30.CoreArithmeticNs42.tendsto_eq_lem_554 h h'

theorem core_arithmetic_exists_lem_296 {a : ℝ≥0} {x : S.X} (hx : x ∈ S.core_arithmetic_eq_lem_244 a) {c : ℕ} (hc : a ≤ c) :
    ∃ y, S.CoreArithmeticNs42 y x.1 ∧ S.ht y = S.D x ∧ ∀ i, ConvexMeasureNs2026.ConvexMeasureNs836 (y i) (c * S.lam i) := by
  obtain ⟨y, hy, hD, hl⟩ := S.convex_measure_exists_lem_448 hx
  refine ⟨y, hy, hD, fun i => ?_⟩
  have hle : ⌈(a : ℝ) * S.lam i⌉₊ ≤ c * S.lam i := Nat.ceil_le.2 (by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _))
  obtain ⟨h₁, h₂, h₃⟩ := hl i
  refine ⟨h₁, top_le_iff.1 (h₂.ge.trans ((y i).anti ?_)),
    le_bot_iff.1 (((y i).anti ?_).trans h₃.le)⟩
  · exact neg_le_neg (by exact_mod_cast hle)
  · exact_mod_cast Nat.add_le_add_right hle 1

theorem core_arithmetic_eq_zero_lem_720 (a : ℝ≥0) (x : S.X) : S.convex_measure_le_lem_8 a x ∈ S.core_arithmetic_eq_lem_244 (2 * a) :=
  S.convex_measure_mem_lem_234 a x.1 x.2

namespace ConvexMeasureNs1254.CoreArithmeticNs134
variable {v : S.ConvexMeasureNs1254} (h : v.CoreArithmeticNs134)
include h

theorem convex_measure_eq_zero_lem_246 (p : v.B) : v.convexMeasureDef_398 0 p = 0 := by
  have h₀ := h.convex_measure_eq_lem_1024 0 0 p
  rwa [ConvexMeasureNs1358.zero_smul', NNReal.coe_zero, zero_mul] at h₀

theorem core_arithmetic_le_lem_5390 (x y : S.X) (p q : v.B) :
    v.convexMeasureDef_398 x p - v.convexMeasureDef_398 y q ≤ dist x y * dist p (v.ν 0) + norm_integral_eq_of_measurable_lem y * dist p q := by
  have h₁ := h.core_arithmetic_le_lem_1526 x y p (v.ν 0)
  have h₂ := h.core_arithmetic_le_lem_1526 y 0 p q
  rw [h.core_arithmetic_eq_zero_lem_512, h.core_arithmetic_eq_zero_lem_512] at h₁
  rw [convex_measure_eq_zero_lem_246 h, convex_measure_eq_zero_lem_246 h] at h₂
  linarith

theorem tendsto_eq_lem_414 {α : Type*} {l : Filter α} {x : α → S.X} {p : α → v.B} {x₀ p₀} (hx : Tendsto x l (𝓝 x₀))
    (hp : Tendsto p l (𝓝 p₀)) : Tendsto (fun a => v.convexMeasureDef_398 (x a) (p a)) l (𝓝 (v.convexMeasureDef_398 x₀ p₀)) := by
  have hlo : Tendsto (fun a => v.convexMeasureDef_398 x₀ p₀ -
      (dist x₀ (x a) * dist p₀ (v.ν 0) + norm_integral_eq_of_measurable_lem (x a) * dist p₀ (p a))) l (𝓝 (v.convexMeasureDef_398 x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.convexMeasureDef_398 x₀ p₀)).sub
      ((((tendsto_const_nhds (x := x₀)).dist hx).mul tendsto_const_nhds).add
        ((hx.dist (tendsto_const_nhds (x := (0 : S.X)))).mul ((tendsto_const_nhds (x := p₀)).dist hp)))
  have mvpoly_poly_ideal_exists_lem_42 : Tendsto (fun a => v.convexMeasureDef_398 x₀ p₀ +
      (dist (x a) x₀ * dist (p a) (v.ν 0) + norm_integral_eq_of_measurable_lem x₀ * dist (p a) p₀)) l (𝓝 (v.convexMeasureDef_398 x₀ p₀)) := by
    simpa using (tendsto_const_nhds (x := v.convexMeasureDef_398 x₀ p₀)).add
      (((hx.dist (tendsto_const_nhds (x := x₀))).mul (hp.dist (tendsto_const_nhds (x := v.ν 0)))).add
        (tendsto_const_nhds.mul (hp.dist (tendsto_const_nhds (x := p₀)))))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo mvpoly_poly_ideal_exists_lem_42 (fun a => ?_) (fun a => ?_)
  · have := core_arithmetic_le_lem_5390 h x₀ (x a) p₀ (p a)
    dsimp only
    linarith
  · have := core_arithmetic_le_lem_5390 h (x a) x₀ (p a) p₀
    dsimp only
    linarith

theorem cont_tendsto_eq_lem : Continuous v.ν :=
  (LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact h.prop_fld_1490 x y).continuous

theorem tendsto_eq_lem_62 (ξ : ℝ≥0) (y z : S.X) :
    Tendsto (fun a => v.convexMeasureDef_398 (S.convex_measure_le_lem_8 a y) (v.ν (ξ • S.convex_measure_le_lem_8 a z))) atTop (𝓝 (v.convexMeasureDef_398 y (v.ν (ξ • z)))) := by
  have hs : Continuous fun w : S.X => ξ • w :=
    (LipschitzWith.of_dist_le_mul fun a b => (ConvexMeasureNs1358.convex_measure_eq_zero_lem ξ a b).le).continuous
  exact tendsto_eq_lem_414 h (S.tendsto_eq_lem_298 y)
    (((cont_tendsto_eq_lem h).comp hs).tendsto z |>.comp (S.tendsto_eq_lem_298 z))
end ConvexMeasureNs1254.CoreArithmeticNs134
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
