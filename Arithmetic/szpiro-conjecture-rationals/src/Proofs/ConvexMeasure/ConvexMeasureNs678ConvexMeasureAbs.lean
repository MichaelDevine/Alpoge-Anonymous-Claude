module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs678
open ConvexMeasureNs2052

variable {R : ConvexMeasureNs2052} {τ : Type} [Fintype τ]

theorem convex_measure_prop_of_abs_lem_28 {Y : convexMeasureDef_416} {N N' : ℕ → ℝ} (h : R.Below Y N) {u : convexMeasureDef_58}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.Below (u • Y) N' := by
  refine ConvexMeasureNs178.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω hω => ?_
  by_contra hle
  have hY : |(Y i ω : ℝ)| ≤ N i := not_lt.1 hle
  have hlt : N' i < |((u i * Y i ω : ℤ) : ℝ)| := hω
  rw [Int.cast_mul, abs_mul] at hlt
  exact absurd ((mul_le_mul_of_nonneg_left hY (abs_nonneg _)).trans hi) (not_le.2 hlt)

theorem convex_measure_eq_lem_2340 {Z : convexMeasureDef_416} {V : τ → convexMeasureDef_416} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i)) (h : R.ConvexMeasureNs492 Z V)
    (β : τ) : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, V β i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (V β i))) := by
  refine ConvexMeasureNs178.mono h (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
  have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun α => V α i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map fun ω α => V α i ω))
    (Prod.map id fun x => x β)
  rwa [Measure.map_map Measurable.of_discrete ((measurable_eq_lem_70 (l i)).prodMk (measurable_abs_sum_ne_lem (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_abs_sum_ne_lem (l' · i))] at this

theorem convex_measure_prop_of_exp_lem_12 {Z : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (h : R.ConvexMeasureNs40 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ConvexMeasureNs492 Z V) (u : convexMeasureDef_58) (β : τ) (hb : R.Below (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.ConvexMeasureNs40 (Z + u • V β) z ∧ R.ConvexMeasureNs492 (Z + u • V β) V :=
  convex_measure_eq_of_exp_lem_10 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem convex_measure_prop_lem_876 {Z Z' : convexMeasureDef_416} {z} (h : R.ConvexMeasureNs40 Z z) (l : ∀ i, Loc (Z' i)) (e : R.ConvexMeasureNs834 Z Z') :
    R.ConvexMeasureNs40 Z' z :=
  ConvexMeasureNs52.convex_measure_prop_lem_990 h (fun _ => l) (convex_measure_prop_lem_1696 h.1 (fun _ => l) fun _ => e)

theorem convex_measure_eq_lem_4074 (V : convexMeasureDef_416) {Z Z' : convexMeasureDef_416} (e : R.ConvexMeasureNs834 Z Z') : R.ConvexMeasureNs834 (V + Z) (V + Z') :=
  ConvexMeasureNs178.mono e (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (V i ω + ·) hc)

theorem convex_measure_eq_lem_4558 {X Y : convexMeasureDef_416} {x y} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y]) : R.ConvexMeasureNs52 ![Y, X] ![y, x] := by
  have := h.comp ⟨![1, 0], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem convex_measure_prop_lem_512 {Z : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (h : R.ConvexMeasureNs40 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ConvexMeasureNs492 Z V) (β : τ) {v} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs40 (V β) v) : R.ConvexMeasureNs52 ![Z, V β] ![z, v] :=
  ConvexMeasureIndexNs.convex_measure_prop_lem_888 h core_arithmetic_eq_lem_15176 (hi.comp (h.1 ()) l fun _ _ x => x β)

theorem exp_le_lem_118 {u : convexMeasureDef_58} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    filter_upwards [ih fun α hα => h α (by omega), h r r.lt_succ_self, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1]
      with i h₁ h₂ matrix_eq_zero_lem_168
    have h0 : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
    have h₃ : u i * Real.exp (z (r + 1) i) ≤ Real.exp (z r i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) matrix_eq_zero_lem_168
    rw [Pi.pow_apply, Int.cast_pow, abs_of_nonneg (by positivity)] at h₁ ⊢
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

theorem abs_eventually_lem_34 (𝔭 : CoreArithmeticNs226) (i : ℕ) : 0 ≤ 𝔭.sumDef_10 i := by
  cases 𝔭 <;> simp [CoreArithmeticNs226.sumDef_10]

noncomputable abbrev IsConvexMeasureEqZeroPred14 (R : ConvexMeasureNs2052) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem convex_measure_le_lem_246 {i : ℕ} (matrix_eq_zero_lem_168 : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i := (one_le_pow₀ matrix_eq_zero_lem_168).trans (Nat.le_ceil _)

theorem exp_le_lem_310 {i : ℕ} (matrix_eq_zero_lem_168 : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i :=
  one_le_mul_of_one_le_of_one_le (by nlinarith) (convex_measure_le_lem_246 matrix_eq_zero_lem_168)

theorem tendsto_exp_eq_lem {i : ℕ} (matrix_eq_zero_lem_168 : 1 ≤ R.J i) : Real.exp (IsConvexMeasureEqZeroPred14 R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (zero_lt_one.trans_le (exp_le_lem_310 matrix_eq_zero_lem_168))

theorem tendsto_eq_lem_120 : Tendsto (fun i => IsConvexMeasureEqZeroPred14 R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have diff_on_diff_exists_lem_8 : Tendsto (fun i => 14 * (Real.log (R.J i) / R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_abs_eventually_lem_2 (R := R))).const_mul 14
  refine squeeze_zero' ?_ ?_ diff_on_diff_exists_lem_8
  · filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i matrix_eq_zero_lem_168
    exact div_nonneg (Real.log_nonneg (exp_le_lem_310 matrix_eq_zero_lem_168)) (zero_le_one.trans matrix_eq_zero_lem_168)
  · filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 2] with i matrix_eq_zero_lem_168
    have hJ1 : 1 ≤ R.J i := one_le_two.trans matrix_eq_zero_lem_168
    have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
      have := Nat.ceil_lt_add_one (zero_le_one.trans (one_le_pow₀ (n := 10) hJ1))
      have h1 := one_le_pow₀ (n := 10) hJ1
      rw [P₀]
      linarith
    have hle : 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i ^ 14 :=
      calc 2 * R.J i ^ 2 * R.P₀ i ≤ R.J i * R.J i ^ 2 * (R.J i * R.J i ^ 10) := by
            gcongr
            exact hP.trans (by gcongr)
        _ = R.J i ^ 14 := by ring
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (zero_le_one.trans hJ1)
    refine (Real.log_le_log (zero_lt_one.trans_le (exp_le_lem_310 hJ1)) hle).trans_eq ?_
    rw [Real.log_pow]
    norm_num

theorem log_eventually_lem {z : ℕ → ℝ} (h : R.ConvexMeasureNs764 z) (k : ℕ) : R.ConvexMeasureNs764 fun i => z i + k * IsConvexMeasureEqZeroPred14 R i := by
  refine (convex_measure_eq_of_tendsto_lem_8 ?_ h.tendsto_eventually_lem_36.2 ?_).1
  · filter_upwards [h.1, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
    exact hi.trans (le_add_of_nonneg_right (mul_nonneg k.cast_nonneg (Real.log_nonneg (exp_le_lem_310 matrix_eq_zero_lem_168))))
  · simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using h.tendsto_prop_of_matrix_lem.add (tendsto_eq_lem_120.const_mul (k : ℝ))

variable {P : ℕ → ℕ}

theorem core_arithmetic_eq_lem_7640 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) : (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R := by
  refine ⟨?_, ⟨11, ?_⟩, fun u hu => by cases hu⟩
  · filter_upwards [hP, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168 using (R.matrix_linear_mem_lem_464 hi matrix_eq_zero_lem_168).1.two_le
  · filter_upwards [hP, tendsto_abs_eventually_lem_2.eventually_ge_atTop 2] with i hi matrix_eq_zero_lem_168
    have matrix_linear_eq_lem_5150 : R.J i ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
    calc |((IsAbelianHeightsLePred24 (CoreArithmeticNs226.fin P).u i : ℤ) : ℝ)| = P i := by simp [CoreArithmeticNs226.u]
      _ ≤ 2 * R.J i ^ 10 := (R.matrix_linear_mem_lem_464 hi (one_le_two.trans     matrix_eq_zero_lem_168)).2.2.1
      _ ≤ Real.exp (R.J i) * Real.exp (R.J i) ^ 10 := by        gcongr; exact matrix_eq_zero_lem_168.trans matrix_linear_eq_lem_5150
      _ = Real.exp (11 * R.J i) := by rw [← pow_succ',          ← Real.exp_nat_mul]; norm_num

theorem exp_eventually_lem_22 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) {z : ℕ → ℝ} (hz : R.ConvexMeasureNs764 z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendsto_abs_eventually_lem_2.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_abs_eventually_lem_2).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)] with i hi hz matrix_eq_zero_lem_168 diff_on_diff_exists_lem_8
  obtain ⟨hprime, -, mvpoly_poly_ideal_exists_lem_42, -⟩ := R.matrix_linear_mem_lem_464 hi (one_le_two.trans matrix_eq_zero_lem_168)
  have hpos : 0 < R.J i := two_pos.trans_le matrix_eq_zero_lem_168
  refine ⟨Nat.one_le_pow _ _ hprime.pos, ?_⟩
  calc R.J i * (P i ^ r : ℕ) = R.J i * (P i : ℝ) ^ r := by rw [Nat.cast_pow]
    _ ≤ R.J i * (R.J i * R.J i ^ 10) ^ r := by gcongr; exact mvpoly_poly_ideal_exists_lem_42.trans (by gcongr)
    _ = R.J i ^ (11 * r + 1) := by ring
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by rw [Real.exp_nat_mul, Real.exp_log hpos]
    _ ≤ Real.exp (Real.log (R.J i) ^ 2) := by
      rw [sq]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right diff_on_diff_exists_lem_8 (Real.log_nonneg (one_le_two.trans matrix_eq_zero_lem_168)))
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hz

def coreArithmeticDef_68 (Q : ℕ → ℕ) (X X₂ : convexMeasureDef_416) : convexMeasureDef_416 := fun i ω => (X₂ i ω - X i ω) / Q i

theorem convex_measure_prop_lem_1372 (Q : ℕ → ℕ) {X X₂ : convexMeasureDef_416} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (coreArithmeticDef_68 Q X X₂ i) :=
  ((l i).mvpoly_poly_eq_lem_28 (l₂ i)).comp fun c => (c.2 - c.1) / (Q i : ℤ)

theorem exp_eventually_lem_6 {Q : ℕ → ℕ} {X X₂ : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X X₂) : R.ConvexMeasureNs834 X₂ (X + IsAbelianHeightsLePred24 Q • coreArithmeticDef_68 Q X X₂) := by
  refine ConvexMeasureNs178.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω hc => hω ?_
  change X₂ i ω = X i ω + Q i * ((X₂ i ω - X i ω) / Q i)
  rw [Int.mul_ediv_cancel' hc.dvd, add_sub_cancel]

theorem convex_measure_prop_of_exp_lem_14 (Q : ℕ → ℕ) {X X₂ : convexMeasureDef_416} {z} (h : R.ConvexMeasureNs40 X z) (h₂ : R.ConvexMeasureNs40 X₂ z) {N : ℕ → ℝ}
    (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) : R.Below (coreArithmeticDef_68 Q X X₂) N := by
  refine ConvexMeasureNs178.mono' (ConvexMeasureNs178.add h.IsPolynomialRingsLePred h₂.IsPolynomialRingsLePred) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => ?_)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc
  have hq : |(coreArithmeticDef_68 Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ) - X i ω| := by
    exact_mod_cast Int.abs_ediv_le_abs (X₂ i ω - X i ω) (Q i)
  have hlt : N i < |(coreArithmeticDef_68 Q X X₂ i ω : ℝ)| := hω
  linarith [abs_sub (X₂ i ω : ℝ) (X i ω), hc.1, hc.2]

end PlacedTensorLiouville.Heights.ConvexMeasureNs678
