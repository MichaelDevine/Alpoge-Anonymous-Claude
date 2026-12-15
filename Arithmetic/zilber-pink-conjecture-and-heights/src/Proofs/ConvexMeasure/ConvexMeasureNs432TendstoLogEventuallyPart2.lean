module
public import Proofs.ConvexMeasure.ConvexMeasureNs432ConvexMeasure780

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs432
open ConvexMeasureNs2052 ConvexMeasureIndexNs

variable {R : ConvexMeasureNs2052} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendsto_log_eventually_lem_6 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_abs_eventually_lem_2

theorem log_exp_eventually_lem : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) := by
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop (Real.exp 1)] with i hi
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hi)).2 hi

theorem log_exp_eventually_lem_4 {z : ℕ → ℝ} (hz : R.ConvexMeasureNs764 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, log_exp_eventually_lem, exp_eventually_lem_2] with i hz hl matrix_eq_zero_lem_168
  rw [← Real.log_le_iff_le_exp matrix_eq_zero_lem_168]
  unfold ConvexMeasureNs2052.logDef_22 at hz
  nlinarith

theorem convex_measure_eq_lem_2340 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.ConvexMeasureNs764 x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.ConvexMeasureNs178 fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine convex_measure_eq_lem_7324 (convex_measure_eventually_lem_90 8) (fun i => by positivity) ?_
  filter_upwards [h, log_exp_eventually_lem_4 hx, exp_eventually_lem_2] with i ⟨hc, h1, h2⟩ hxJ matrix_eq_zero_lem_168
  have hc0 : (0 : ℝ) < c i := Nat.cast_pos.2 (by omega)
  have hA : a i * Real.exp (y i) / c i * R.J i ≤ Real.exp (x i) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
    linarith
  have t1 : 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) ≤ 4 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) matrix_eq_zero_lem_168]
    nlinarith
  have t2 : 2 * (c i : ℝ) / Real.exp (y i) ≤ 2 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) matrix_eq_zero_lem_168]
    nlinarith
  have matrix_linear_le_lem_2088 : 2 * (c i : ℝ) / Real.exp (x i + Real.log (c i)) ≤ 2 / R.J i := by
    rw [Real.exp_add, Real.exp_log hc0, div_le_div_iff₀ (by positivity) matrix_eq_zero_lem_168]
    nlinarith
  have : (8 : ℝ) / R.J i = 4 / R.J i + 2 / R.J i + 2 / R.J i := by ring
  linarith

theorem convex_measure_eq_lem_2494 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun coeff_ne_zero_of_val_lem
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable] at h
  rw [h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem log_eq_of_exp_lem_2 {Z : σ → convexMeasureDef_416} {z : σ → ℕ → ℝ} (h : R.ConvexMeasureNs52 Z z) {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.ConvexMeasureNs764 fun i => z α i + Real.log (c i)) :
    R.ConvexMeasureNs40 (IsAbelianHeightsLePred24 c • Z α + IsAbelianHeightsLePred24 a • Z γ) fun i => z α i + Real.log (c i) := by
  have hm := h.convex_measure_eq_of_measurable_lem_90 fun i v => (c i : ℤ) * v α + a i * v γ
  have hL : ∀ i, (IsAbelianHeightsLePred24 c • Z α + IsAbelianHeightsLePred24 a • Z γ) i = fun ω => (c i : ℤ) * Z α i ω + a i * Z γ i ω := fun i => by
    funext ω
    simp only [Pi.add_apply, convex_measure_eq_lem_7034]
  refine convex_measure_prop_lem_1602 (fun i => ?_) hs ?_
  · rw [hL i]
    exact ((h.1 α i).mvpoly_poly_eq_lem_28 (h.1 γ i)).comp fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2
  refine convex_measure_eq_lem_7324 (hm.add (convex_measure_eq_lem_2340 (h.2.1 α) hc)) (fun _ => convex_measure_le_lem_3812 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  have mvpoly_poly_coeff_eq_lem_106 : (Measure.pi fun β => expDef_50 (z β i)).map (fun v => (c i : ℤ) * v α + a i * v γ) =
      ((expDef_50 (z α i)).prod (expDef_50 (z γ i))).map fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2 := by
    rw [← convex_measure_eq_lem_2494 (fun β => expDef_50 (z β i)) coeff_ne_zero_of_val_lem, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  refine (convex_measure_le_lem_2026 _ ((Measure.pi fun β => expDef_50 (z β i)).map fun v => (c i : ℤ) * v α + a i * v γ) _).trans
    (add_le_add (le_of_eq (by rw [hL i])) ?_)
  rw [mvpoly_poly_coeff_eq_lem_106]
  exact log_exp_le_of_coprime_lem_2 _ _ hc.1 hac

theorem convex_measure_eq_of_tendsto_log_lem_4 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 Q)) (hQ : Q = 1 ∨ R.matrix_linear_le_lem_4 (fun i => Real.log (Q i)) < t) :
    R.ConvexMeasureNs178 fun i => absMeasurableDef ((expDef_50 (z i)).map fun x => x % (Q i : ℤ)) (IsConvexMeasureLePred120 (Q i)) := by
  rcases hQ with rfl | hQ
  · simp only [Pi.one_apply, Nat.cast_one, convex_measure_eq_lem_286, abs_eq_zero_lem_432]
    exact convex_measure_eq_lem_7270
  have diff_on_diff_exists_lem_8 := (tendsto_log_eventually_lem_6 (R := R)).add hE.tendsto_log_le_lem_10.1
  rw [zero_add] at diff_on_diff_exists_lem_8
  refine convex_measure_eq_lem_7324 (exp_eq_lem_38 (z := z) (u := Q) ?_) (fun _ => convex_measure_le_lem_3812 _ _)
    (Eventually.of_forall fun i => exp_le_lem_552 _ (h1 i))
  filter_upwards [diff_on_diff_exists_lem_8.eventually_lt hz hQ, exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q i := Nat.cast_pos.2 (h1 i)
  rw [← add_div, div_lt_div_iff_of_pos_right matrix_eq_zero_lem_168] at hi
  calc R.J i * Q i = Real.exp (Real.log (R.J i) + Real.log (Q i)) := by
        rw [Real.exp_add, Real.exp_log matrix_eq_zero_lem_168, Real.exp_log h_ne_zero_hyp_604]
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hi.le

theorem convex_measure_prop_of_tendsto_log_lem_4 {X Y : κ → convexMeasureDef_416} {W : τ → convexMeasureDef_416} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.ConvexMeasureNs52 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.CoreArithmeticNs1252 (Sum.elim (fun k => IsAbelianHeightsLePred24 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.matrix_linear_le_lem_4 (w β))) := by
  intro Q h1 hE hQ
  have hk := fun k : κ => (convex_measure_eq_lem_2340 (a := fun _ => 1) (h.2.1 (.inl k)) hu).add
    ((convex_measure_eq_of_tendsto_log_lem_4 ht (h1 (.inl k)) (hE _) (hQ _)).add (convex_measure_eq_of_tendsto_log_lem_4 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))
  have hw := fun β : τ => convex_measure_eq_of_tendsto_log_lem_4 (h.2.1 (.inr (.inr β))).tendsto_prop_of_matrix_lem (h1 (.inr (.inr β))) (hE _) (hQ _)
  unfold ConvexMeasureNs2052.IsConvexMeasureEqPred190
  refine convex_measure_eq_lem_7324 (h.2.2.add ((ConvexMeasureNs178.core_arithmetic_prop_lem_8 hk).add (ConvexMeasureNs178.core_arithmetic_prop_lem_8 hw))) (fun _ => convex_measure_le_lem_3812 _ _) ?_
  filter_upwards [hu] with i hu
  have := fun s => exp_le_lem_536 (u := (Q s i : ℤ)) (by exact_mod_cast h1 s i)
  let φ : κ → ℤ × ℤ → ℤ × ℤ := fun k p =>
    ((u i * p.1 + p.2) % (Q (.inl k) i : ℤ), p.1 % (Q (.inr (.inl k)) i : ℤ))
  let ψ : τ → ℤ → ℤ := fun β v => v % (Q (.inr (.inr β)) i : ℤ)
  let F : (κ ⊕ κ ⊕ τ → ℤ) → κ ⊕ κ ⊕ τ → ℤ := fun v =>
    core_arithmetic_exists_of_log_surj_lem (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))
  have hF : (fun ω α => (Sum.elim (fun k => IsAbelianHeightsLePred24 u • X k + Y k) (Sum.elim X W)) α i ω % (Q α i : ℤ)) =
      fun ω => F fun α => Sum.elim X (Sum.elim Y W) α i ω := by
    funext ω α
    rcases α with k | k | β <;> simp [F, φ, ψ, core_arithmetic_exists_of_log_surj_lem]
  rw [hF]
  refine (convex_measure_le_lem_2026 _ ((Measure.pi fun α => expDef_50
      (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) α i)).map F) _).trans
    (add_le_add (convex_measure_le_of_measurable_lem_20 (MatrixLinearNs370.Loc.coreArithmeticDef_34 fun α => h.1 α i) F _) ?_)
  refine (sum_le_lem_624 _ (fun α => IsConvexMeasureLePred120 (Q α i)) φ ψ).trans
    (add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl)
  exact log_exp_le_lem_32 (x i) (y i) hu.1 (by exact_mod_cast h1 _ i) (by exact_mod_cast h1 _ i)

end PlacedTensorLiouville.Heights.ConvexMeasureNs432
