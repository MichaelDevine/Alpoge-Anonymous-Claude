module

public import Proofs.ConvexMeasure.ConvexMeasureNs676CoreArithmeticLePart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs676
open ConvexMeasureNs662
variable {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ]

theorem convex_measure_exists_lem_392 (W : ConvexMeasureNs1562 R) {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) →
      dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨1 + ∑ α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, ((min (j : ℕ) j' + 1) * W.κ : ℝ),
    fun a a' ha => ?_⟩
  nlinarith [sq_nonneg (dist (W.K Z a) (W.K Z a') - 1), (W.convex_measure_prop_of_sum_lem_40 h a a').trans_le
    (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ =>
      mul_le_of_le_one_left (mul_nonneg (by positivity) W.val_fld_4552.le)
        (by nlinarith [abs_le.1 (ha (α, j)), abs_le.1 (ha (α, j'))]))]

omit [Fintype σ] in
theorem abs_le_lem_2146 (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(convexMeasureDef_292 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • convexMeasureDef_292 o t) p| ≤ 1 := by
  simp only [convexMeasureDef_292, artinGaloisDef_1548, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t p.1)
    rw [abs_le]; constructor <;> linarith
  · simp

theorem convex_measure_le_lem_2056 (W : ConvexMeasureNs1562 R) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      CoreArithmeticNs50 W Z z k (convexMeasureDef_292 o fun α => k α) (e * r) ∧
      dist (W.K Z (convexMeasureDef_292 o fun α => k α)) ((r : ℝ≥0) • W.K Z (convexMeasureDef_292 o t)) ≤ e * r := by
  have hF := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  obtain ⟨C, hC⟩ := convex_measure_exists_lem_392 W hF
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev : ∀ᶠ r : ℕ in atTop, (∀ α, 1 ≤ (r : ℝ) * t α) ∧ C ≤ e * r ∧ 0 < r := by
    refine (eventually_all.2 fun α => (hN.eventually_ge_atTop (1 / t α)).mono fun r hr => ?_).and
      (((hN.eventually_ge_atTop (C / e)).mono fun r hr => ?_).and (eventually_gt_atTop 0))
    · rwa [div_le_iff₀ (NNReal.coe_pos.2 (ht α))] at hr
    · rw [div_le_iff₀ he] at hr; linarith
  obtain ⟨r, hr, hr1, norm_le_lem_480, hr0⟩ := ((W.convex_measure_eventually_lem_8 (σ := σ) _ he).and ev).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr0, fun α => ⟨Nat.floor_pos.2 (hr1 α), hk α⟩,
    fun P Z₂ hP hG hc => hr o _ (fun α => (hk α).trans (by
      gcongr; exact Finset.single_le_sum (fun β _ => (t β).2) (Finset.mem_univ α))) hP hG
      (convex_measure_eq_lem_1002 z) h hc, ?_⟩
  rw [← W.convex_measure_eq_lem_2714 hF]
  exact (hC _ _ (abs_le_lem_2146 o t r)).trans norm_le_lem_480

theorem polynomial_rings_exists_of_coprime_lem_6 {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.matrix_linear_le_lem_4 (z α)) {e v : ℝ} (he : 0 < e)
    (core_arithmetic_eq_lem_15176 : 0 < v) :
    ∃ τ : W.toConvexMeasureNs1562.ConvexMeasureNs, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (norm_integral_eq_of_measurable_lem (W.K Z (convexMeasureDef_292 o t)) + 2 * e) ∧
      ∀ x, tensorLiouvilleDef_126 x (W.K Z (convexMeasureDef_292 o t)) - (v * norm_integral_eq_of_measurable_lem (W.K Z (convexMeasureDef_292 o t)) + 2 * e) * norm_integral_eq_of_measurable_lem x ≤ τ.wittSubspaceDef_534 x := by
  set ω := W.K Z (convexMeasureDef_292 o t)
  obtain ⟨r, k, hr0, hk, st, hd⟩ := convex_measure_le_lem_2056 W.toConvexMeasureNs1562 h o (fun α => (ht α).1) he
  set m := ⌈1 / v - 1⌉₊
  have h1 : 1 - v ≤ m * v := by
    have := Nat.le_ceil (1 / v - 1); rw [sub_le_iff_le_add, div_le_iff₀ core_arithmetic_eq_lem_15176] at this; nlinarith
  have h2 : (m : ℝ) * v < 1 := by
    rcases le_or_gt (1 / v - 1) 0 with h0 | h0
    · simp [m, Nat.ceil_eq_zero.2 h0]
    · have := Nat.ceil_lt_add_one h0.le; rwa [sub_add_cancel, lt_div_iff₀ core_arithmetic_eq_lem_15176] at this
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set w := v / r
  have hw : 0 < w := div_pos core_arithmetic_eq_lem_15176 hr
  have hwr : w * r = v := div_mul_cancel₀ _ hr.ne'
  obtain ⟨u, pt, matrix_linear_eq_lem_8968, hcop, hsq, hfix, h_step_hyp_47996⟩ :=
    coprime_exists_of_sum_lem W h st (fun α => (hk α).1) m hw fun α =>
    calc (m : ℝ) * (k α * w) ≤ m * (r * t α * w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hk α).2 hw.le) m.cast_nonneg
      _ = t α * (m * v) := by linear_combination (m * t α : ℝ) * hwr
      _ < t α * 1 := mul_lt_mul_of_pos_left h2 (NNReal.coe_pos.2 (ht α).1)
      _ ≤ _ := by rw [mul_one]; exact (ht α).2
  have sum_ne_zero_of_abs_lem : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ e * r + e * r := fun β =>
    (dist_triangle _ _ _).trans (add_le_add (h_step_hyp_47996 β) ((W.prop_fld_1490 _ _ _ (matrix_linear_eq_lem_8968 β).1).trans hd))
  refine ⟨⟨m, u, pt, fun β => (matrix_linear_eq_lem_8968 β).1, fun β β' coeff_ne_zero_of_val_lem => ?_, hsq, hfix, v * (norm_integral_eq_of_measurable_lem ω + 2 * e),
    fun β => ?_⟩, h2.le, rfl, fun x => ?_⟩
  · simp only [CoreArithmeticNs226.ArtinGaloisNs2326]; exact Eventually.of_forall fun i => hcop i coeff_ne_zero_of_val_lem
  · rw [(matrix_linear_eq_lem_8968 β).2]
    have hb := convex_measure_le_lem_2262 W.toConvexMeasureNs1562 (matrix_linear_eq_lem_8968 β).1 ω (r : ℝ≥0) (sum_ne_zero_of_abs_lem β)
    push_cast at hb
    linear_combination mul_le_mul_of_nonneg_left hb hw.le + (norm_integral_eq_of_measurable_lem ω + 2 * e) * hwr
  have hb : ∀ β, w * (r * tensorLiouvilleDef_126 x ω - norm_integral_eq_of_measurable_lem x * (e * r + e * r)) ≤
      (CoreArithmeticNs226.fin (u β)).depth R * W.convexMeasureDef_398 _ x (pt β) := fun β => by
    rw [(matrix_linear_eq_lem_8968 β).2]
    have := convex_measure_le_lem_4004 W.toConvexMeasureNs1562 (matrix_linear_eq_lem_8968 β).1 x ω (r : ℝ≥0) (sum_ne_zero_of_abs_lem β)
    push_cast at this
    exact mul_le_mul_of_nonneg_left this hw.le
  refine le_trans ?_ (Finset.sum_le_sum fun β _ => hb β)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hI := (le_abs_self _).trans (ConvexMeasureNs1358.abs_le_lem_606 x ω)
  have h0 : 0 ≤ norm_integral_eq_of_measurable_lem x := dist_nonneg
  have h3 : (0 : ℝ) ≤ 1 - m * v := by linarith
  linear_combination mul_le_mul_of_nonneg_left hI h3 + mul_le_mul_of_nonneg_right
    (by linarith : 1 - m * v ≤ v) (mul_nonneg h0 (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem ω)) +
    mul_nonneg h3 (mul_nonneg (mul_nonneg zero_le_two he.le) h0) -
    (m * (tensorLiouvilleDef_126 x ω - 2 * e * norm_integral_eq_of_measurable_lem x)) * hwr

theorem convex_measure_le_lem_2122 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h := (((continuous_id.mul continuous_const : Continuous fun v : ℝ => v * M).tendsto' 0 0
    (zero_mul M)).eventually (ge_mem_nhds hε)).and
    (((continuous_const.mul (Real.continuous_rpow_const (by norm_num)) :
      Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by norm_num)).eventually
        (ge_mem_nhds hε))
  obtain ⟨v, ⟨h1, h2⟩, core_arithmetic_eq_lem_15176⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨v, core_arithmetic_eq_lem_15176, h1, h2⟩

theorem convex_measure_le_lem_1762 {m v : ℝ} (hm : 0 ≤ m) (core_arithmetic_eq_lem_15176 : 0 < v) (h : m * v ≤ 1) :
    m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  calc m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hm core_arithmetic_eq_lem_15176.le, mul_assoc, ← Real.rpow_add core_arithmetic_eq_lem_15176]; norm_num
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one (by positivity) h (by norm_num))

end PlacedTensorLiouville.Heights.ConvexMeasureNs676
