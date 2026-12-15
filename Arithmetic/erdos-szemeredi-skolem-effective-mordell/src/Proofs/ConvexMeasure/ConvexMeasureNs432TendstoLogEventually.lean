module

public import Proofs.ConvexMeasure.ConvexMeasureNs432ConvexMeasureLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs432
open ConvexMeasureNs2052 ConvexMeasureIndexNs

variable {R : ConvexMeasureNs2052} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendsto_log_eventually_lem_6 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_abs_eventually_lem_2

theorem log_exp_eventually_lem : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendsto_abs_eventually_lem_2).eventually_ge_atTop 1

theorem log_exp_eventually_lem_4 {z : ℕ → ℝ} (hz : R.ConvexMeasureNs764 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, log_exp_eventually_lem, exp_eventually_lem_2] with i h₁ h₂ matrix_eq_zero_lem_168
  rw [← Real.log_le_iff_le_exp matrix_eq_zero_lem_168]
  rw [logDef_22] at h₁
  nlinarith

theorem convex_measure_eq_lem_2340 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.ConvexMeasureNs764 x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.ConvexMeasureNs178 fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine ConvexMeasureNs178.add (ConvexMeasureNs178.add ?_ (exp_eq_lem_38 (h.mono fun _ h => h.2.1))) (exp_eq_lem_38 ?_)
  · refine convex_measure_eq_lem_7324 (convex_measure_eventually_lem_90 4) (fun i => by positivity) ?_
    filter_upwards [h, log_exp_eventually_lem_4 hx, exp_eventually_lem_2] with i h hx matrix_eq_zero_lem_168
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) matrix_eq_zero_lem_168]
    linarith
  · filter_upwards [h, log_exp_eventually_lem_4 hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr

theorem convex_measure_eq_lem_2494 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun coeff_ne_zero_of_val_lem
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem log_eq_of_exp_lem_2 {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} (h : R.ConvexMeasureNs52 Z z) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.ConvexMeasureNs764 fun i => z α i + Real.log (c i)) :
    R.ConvexMeasureNs40 (IsAbelianHeightsLePred24 c • Z α + IsAbelianHeightsLePred24 a • Z γ) fun i => z α i + Real.log (c i) := by
  refine convex_measure_prop_lem_1602 (fun i => ((h.1 α i).mvpoly_poly_eq_lem_28 (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.convex_measure_eq_of_measurable_lem_90 fun i v => (c i : ℤ) * v α + a i * v γ).add (convex_measure_eq_lem_2340 (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => convex_measure_le_lem_3812 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (convex_measure_le_lem_2026 _ _ _).trans (add_le_add le_rfl ?_)
  have := log_exp_le_of_coprime_lem_2 (z α i) (z γ i) hc.1 hac
  rwa [← convex_measure_eq_lem_2494 (fun α => expDef_50 (z α i)) coeff_ne_zero_of_val_lem, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this

theorem convex_measure_eq_of_tendsto_log_lem_4 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 Q)) (hQ : Q = 1 ∨ R.matrix_linear_le_lem_4 (fun i => Real.log (Q i)) < t) :
    R.ConvexMeasureNs178 fun i => absMeasurableDef ((expDef_50 (z i)).map fun x => x % (Q i : ℤ)) (IsConvexMeasureLePred120 (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, convex_measure_eq_lem_286, abs_eq_zero_lem_432]
    exact convex_measure_eq_lem_7270
  refine (exp_eq_lem_38 ?_).mono (fun _ => convex_measure_le_lem_3812 _ _) fun i => exp_le_lem_552 _ (h1 i)
  have h₁ := tendsto_log_eventually_lem_6.add hE.tendsto_log_le_lem_10.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right matrix_eq_zero_lem_168, ← Real.log_mul matrix_eq_zero_lem_168.ne' h_ne_zero_hyp_604.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos matrix_eq_zero_lem_168 h_ne_zero_hyp_604)).1 hi).le

theorem convex_measure_prop_of_tendsto_log_lem_4 {X Y : κ → convexMeasureDef_416} {W : τ → convexMeasureDef_416} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.ConvexMeasureNs52 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.CoreArithmeticNs1252 (Sum.elim (fun k => IsAbelianHeightsLePred24 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.matrix_linear_le_lem_4 (w β))) := by
  intro Q h1 hE hQ
  have h_eq_hyp_8490 : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have h_step_hyp_18170 : ∀ k, R.ConvexMeasureNs178 fun i => absMeasurableDef (((expDef_50 (x i)).prod (expDef_50 (y i))).map (φ i k))
      ((IsConvexMeasureLePred120 (Q (.inl k) i)).prod (IsConvexMeasureLePred120 (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.ConvexMeasureNs764 x := h.2.1 (.inl k)
    refine ((convex_measure_eq_lem_2340 (a := fun _ => 1) hx hu).add ((convex_measure_eq_of_tendsto_log_lem_4 ht (h1 (.inl k)) (hE _) (hQ _)).add
      (convex_measure_eq_of_tendsto_log_lem_4 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => convex_measure_le_lem_3812 _ _) ?_
    filter_upwards [hu] with i hu using log_exp_le_lem_32 _ _ hu.1 (h_eq_hyp_8490 _ _) (h_eq_hyp_8490 _ _)
  have hW : ∀ β, R.ConvexMeasureNs178 fun i => absMeasurableDef ((expDef_50 (w β i)).map (ψ i β)) (IsConvexMeasureLePred120 (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.ConvexMeasureNs764 (w β) := h.2.1 (.inr (.inr β))
    convex_measure_eq_of_tendsto_log_lem_4 hw.tendsto_prop_of_matrix_lem (h1 _) (hE _) (hQ (.inr (.inr β)))
  have mvpoly_poly_coeff_eq_lem_106 := h.convex_measure_eq_of_measurable_lem_90 fun i v =>
    core_arithmetic_exists_of_log_surj_lem (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (mvpoly_poly_coeff_eq_lem_106.add ((ConvexMeasureNs178.core_arithmetic_prop_lem_8 h_step_hyp_18170).add (ConvexMeasureNs178.core_arithmetic_prop_lem_8 hW))).mono (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
  have := fun s => exp_le_lem_536 (h_eq_hyp_8490 s i)
  have h_step_hyp_4224 := sum_le_lem_624 (fun s => expDef_50 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => IsConvexMeasureLePred120 (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at h_step_hyp_4224
  refine (convex_measure_le_lem_2026 _ _ _).trans (add_le_add (le_of_eq ?_) h_step_hyp_4224)
  refine congrArg (fun F => absMeasurableDef (CoreArithmeticInjNs2.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl

end PlacedTensorLiouville.Heights.ConvexMeasureNs432
