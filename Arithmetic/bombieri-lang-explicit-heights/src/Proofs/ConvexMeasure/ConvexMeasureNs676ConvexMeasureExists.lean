module

public import Proofs.ConvexMeasure.ConvexMeasureNs676CoreArithmeticLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs676
open ConvexMeasureNs662
variable {R : ConvexMeasureNs2052} {σ : Type} [Fintype σ]

theorem convex_measure_exists_lem_392 (W : ConvexMeasureNs1562 R) {Z : σ → convexMeasureDef_416} (h : ConvexMeasureNs1562.ConvexMeasureNs1988 R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.convex_measure_prop_of_sum_lem_40 h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.val_fld_4552.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

omit [Fintype σ] in
theorem abs_le_lem_2146 (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(convexMeasureDef_292 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • convexMeasureDef_292 o t) p| ≤ 1 := by
  simp only [convexMeasureDef_292, artinGaloisDef_1548, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp

theorem convex_measure_le_lem_2056 (W : ConvexMeasureNs1562 R) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      CoreArithmeticNs50 W Z z k (convexMeasureDef_292 o fun α => k α) (e * r) ∧
      dist (W.K Z (convexMeasureDef_292 o fun α => k α)) ((r : ℝ≥0) • W.K Z (convexMeasureDef_292 o t)) ≤ e * r := by
  have lin_indep_exists_lem := ConvexMeasureNs1562.ConvexMeasureNs1988.convex_measure_eq_lem_6540 h
  obtain ⟨C, hC⟩ := convex_measure_exists_lem_392 W lin_indep_exists_lem
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∀ᶠ r : ℕ in atTop, c ≤ r * s := fun hs c =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop c
  obtain ⟨r, hr, one, log_eventually_lem_8, step⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun α =>
    matrix_linear_mem_of_mvpoly_poly_lem_134 (NNReal.coe_pos.2 (ht α)) 1).and ((matrix_linear_mem_of_mvpoly_poly_lem_134 he C).and (W.convex_measure_eventually_lem_8 (σ := σ) (∑ α, t α) he)))).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr, fun α => ⟨Nat.floor_pos.2 (one α), hk α⟩,
    fun P Z₂ hP hg h₂ hc => step o _ (fun α => (hk α).trans ?_) hP hg (convex_measure_eq_lem_1002 z) h h₂ hc, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun α => (t α : ℝ)) (fun α _ => (t α).coe_nonneg) (Finset.mem_univ α))
      r.cast_nonneg
  · rw [← W.convex_measure_eq_lem_2714 lin_indep_exists_lem, mul_comm e]
    exact (hC _ _ (abs_le_lem_2146 o t r)).trans log_eventually_lem_8

theorem polynomial_rings_exists_of_coprime_lem_6 {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c) {Z : σ → convexMeasureDef_416} {z} (h : R.ConvexMeasureNs52 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.matrix_linear_le_lem_4 (z α)) {e v : ℝ} (he : 0 < e) (core_arithmetic_eq_lem_15176 : 0 < v) :
    ∃ τ : W.toConvexMeasureNs1562.ConvexMeasureNs, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (norm_integral_eq_of_measurable_lem (W.K Z (convexMeasureDef_292 o t)) + 2 * e) ∧
      ∀ x, tensorLiouvilleDef_126 x (W.K Z (convexMeasureDef_292 o t)) - (v * norm_integral_eq_of_measurable_lem (W.K Z (convexMeasureDef_292 o t)) + 2 * e) * norm_integral_eq_of_measurable_lem x ≤ τ.wittSubspaceDef_534 x := by
  set ω := W.K Z (convexMeasureDef_292 o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := convex_measure_le_lem_2056 W.toConvexMeasureNs1562 h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := convex_measure_le_lem_1102 one_pos core_arithmetic_eq_lem_15176
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have IsCoreArithmeticLePred472 : ∀ α, m * (k α * (v / r)) < R.matrix_linear_le_lem_4 (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.matrix_linear_le_lem_4 (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, core_arithmetic_eq_of_prime_lem_4, polynomial_rings_prop_of_prime_lem_38, fixed, sum_ne_zero_of_abs_lem⟩ := coprime_exists_of_sum_lem W h st (fun α => (hk α).1) m (div_pos core_arithmetic_eq_lem_15176 hr') IsCoreArithmeticLePred472
  have mvpoly_poly_val_iff_lem_2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (sum_ne_zero_of_abs_lem β) ((W.prop_fld_1490 _ _ _ (ok β).1).trans close))
    linarith
  have prop_fld_466 : ∀ β, (CoreArithmeticNs226.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (norm_integral_eq_of_measurable_lem ω + 2 * e) := fun β => by
    have h₁ := convex_measure_le_lem_2262 W.toConvexMeasureNs1562 (ok β).1 _ _ (mvpoly_poly_val_iff_lem_2 β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) core_arithmetic_eq_lem_15176.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => core_arithmetic_eq_of_prime_lem_4 i h, polynomial_rings_prop_of_prime_lem_38, fixed, _, prop_fld_466⟩,
    hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (tensorLiouvilleDef_126 x ω - 2 * e * norm_integral_eq_of_measurable_lem x) ≤ (CoreArithmeticNs226.fin (u β)).depth R * W.convexMeasureDef_398 _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (convex_measure_le_lem_4004 W.toConvexMeasureNs1562 (ok β).1 x _ _ (mvpoly_poly_val_iff_lem_2 β)) (div_pos core_arithmetic_eq_lem_15176 hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * tensorLiouvilleDef_126 x ω ≤ v * (norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (ConvexMeasureNs1358.abs_le_lem_606 x ω) (abs_nonneg _) core_arithmetic_eq_lem_15176.le
  have tail : m * v * (2 * e * norm_integral_eq_of_measurable_lem x) ≤ 2 * e * norm_integral_eq_of_measurable_lem x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith

theorem convex_measure_le_lem_2122 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

theorem convex_measure_le_lem_1762 {m v : ℝ} (hm : 0 ≤ m) (core_arithmetic_eq_lem_15176 : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add core_arithmetic_eq_lem_15176]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm core_arithmetic_eq_lem_15176.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))

end PlacedTensorLiouville.Heights.ConvexMeasureNs676
