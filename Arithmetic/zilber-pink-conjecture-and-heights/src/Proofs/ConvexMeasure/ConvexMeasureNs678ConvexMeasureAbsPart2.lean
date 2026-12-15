module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart6

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs678
open ConvexMeasureNs2052

variable {R : ConvexMeasureNs2052} {τ : Type} [Fintype τ]

theorem convex_measure_prop_of_abs_lem_28 {Y : convexMeasureDef_416} {N N' : ℕ → ℝ} (h : R.Below Y N) {u : convexMeasureDef_58}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.Below (u • Y) N' := by
  refine ConvexMeasureNs178.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω (hω : N' i < _) => ?_
  simp only [convex_measure_eq_lem_7034, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

theorem convex_measure_eq_lem_2340 {Z : convexMeasureDef_416} {V : τ → convexMeasureDef_416} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i))
    (h : R.ConvexMeasureNs492 Z V) (β : τ) :
    R.ConvexMeasureNs178 fun i =>
      absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, V β i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (V β i))) := by
  refine ConvexMeasureNs178.mono h (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
  have hV := measurable_abs_sum_ne_lem (l' · i)
  have key := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, fun α => V α i ω))
    ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map fun ω α => V α i ω)) (Prod.map id fun x : τ → ℤ => x β)
  rw [Measure.map_map Measurable.of_discrete ((measurable_eq_lem_70 (l i)).prodMk hV),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete hV] at key
  exact key

theorem convex_measure_prop_of_exp_lem_12 {Z : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (h : R.ConvexMeasureNs40 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ConvexMeasureNs492 Z V) (u : convexMeasureDef_58) (β : τ)
    (hb : R.Below (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.ConvexMeasureNs40 (Z + u • V β) z ∧ R.ConvexMeasureNs492 (Z + u • V β) V :=
  convex_measure_eq_of_exp_lem_10 h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem convex_measure_prop_lem_876 {Z Z' : convexMeasureDef_416} {z} (h : R.ConvexMeasureNs40 Z z) (l : ∀ i, Loc (Z' i))
    (e : R.ConvexMeasureNs834 Z Z') : R.ConvexMeasureNs40 Z' z :=
  ConvexMeasureNs52.convex_measure_prop_lem_990 h (fun _ => l) (convex_measure_prop_lem_1696 h.1 (fun _ => l) fun _ => e)

theorem convex_measure_eq_lem_4074 (V : convexMeasureDef_416) {Z Z' : convexMeasureDef_416} (e : R.ConvexMeasureNs834 Z Z') : R.ConvexMeasureNs834 (V + Z) (V + Z') := by
  simpa only [ConvexMeasureNs834, Pi.add_apply, ne_eq, add_right_inj] using e

theorem convex_measure_eq_lem_4558 {X Y : convexMeasureDef_416} {x y} (h : R.ConvexMeasureNs52 ![X, Y] ![x, y]) :
    R.ConvexMeasureNs52 ![Y, X] ![y, x] := by
  convert h.comp (Equiv.swap (0 : Fin 2) 1).toEmbedding using 1 <;>
    funext j <;> fin_cases j <;> rfl

theorem convex_measure_prop_lem_512 {Z : convexMeasureDef_416} {z} {V : τ → convexMeasureDef_416} (h : R.ConvexMeasureNs40 Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ConvexMeasureNs492 Z V) (β : τ) {v} (core_arithmetic_eq_lem_15176 : R.ConvexMeasureNs40 (V β) v) : R.ConvexMeasureNs52 ![Z, V β] ![z, v] := by
  have ho := ConvexMeasureNs52.option core_arithmetic_eq_lem_15176 h (hi.comp (h.1 ()) l fun (_ : Unit) _ x => x β)
  let e : Fin 2 ↪ Option Unit :=
    ⟨![none, some ()], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert ho.comp e using 1 <;> funext j <;> fin_cases j <;> rfl

theorem exp_le_lem_118 {u : convexMeasureDef_58} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  have step : ∀ k ≤ r, ∀ᶠ i in (R.U : Filter ℕ),
      (u i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
    intro k
    induction k with
    | zero => exact fun _ => Eventually.of_forall fun _ => by simp
    | succ k ih =>
      intro hk
      filter_upwards [ih (by omega), h k (by omega), tendsto_abs_eventually_lem_2.eventually_ge_atTop 1]
        with i a b matrix_eq_zero_lem_168
      have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
      have hx : (u i : ℝ) * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) :=
        (le_mul_of_one_le_left (by positivity) matrix_eq_zero_lem_168).trans (by simpa only [mul_assoc] using b)
      calc (u i : ℝ) ^ (k + 1) * Real.exp (z (k + 1) i)
          = (u i : ℝ) ^ k * ((u i : ℝ) * Real.exp (z (k + 1) i)) := by ring
        _ ≤ (u i : ℝ) ^ k * Real.exp (z k i) := by gcongr
        _ ≤ _ := a
  filter_upwards [step r le_rfl] with i hi
  have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
  simpa [Pi.pow_apply, abs_pow, abs_of_nonneg hu'] using hi

theorem abs_eventually_lem_34 (𝔭 : CoreArithmeticNs226) (i : ℕ) : 0 ≤ 𝔭.sumDef_10 i := by
  cases 𝔭 <;> simp [CoreArithmeticNs226.sumDef_10, IsAbelianHeightsLePred24]

noncomputable abbrev IsConvexMeasureEqZeroPred14 (R : ConvexMeasureNs2052) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem convex_measure_le_lem_246 {i : ℕ} (matrix_eq_zero_lem_168 : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i :=
  (one_le_pow₀ matrix_eq_zero_lem_168).trans (Nat.le_ceil _)

theorem exp_le_lem_310 {i : ℕ} (matrix_eq_zero_lem_168 : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i := by
  have h₁ := convex_measure_le_lem_246 matrix_eq_zero_lem_168
  have h₂ : 1 ≤ R.J i ^ 2 := one_le_pow₀ matrix_eq_zero_lem_168
  nlinarith

theorem tendsto_exp_eq_lem {i : ℕ} (matrix_eq_zero_lem_168 : 1 ≤ R.J i) : Real.exp (IsConvexMeasureEqZeroPred14 R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (by linarith [exp_le_lem_310 matrix_eq_zero_lem_168])

theorem tendsto_eq_lem_120 : Tendsto (fun i => IsConvexMeasureEqZeroPred14 R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have diff_on_diff_exists_lem_8 := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_abs_eventually_lem_2 (R := R))).const_mul 13
  rw [mul_zero] at diff_on_diff_exists_lem_8
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds diff_on_diff_exists_lem_8 ?_ ?_ <;>
    filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 4] with i matrix_eq_zero_lem_168
  · exact div_nonneg (Real.log_nonneg (exp_le_lem_310 (by linarith))) (by linarith)
  have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R.J i ^ 10 by positivity)
    have := one_le_pow₀ (n := 10) (show 1 ≤ R.J i by linarith)
    unfold ConvexMeasureNs2052.P₀
    linarith
  have hle : IsConvexMeasureEqZeroPred14 R i ≤ Real.log (R.J i ^ 13) := Real.log_le_log
    (by linarith [exp_le_lem_310 (R := R) (i := i) (by linarith)])
    (by nlinarith [pow_pos (show 0 < R.J i by linarith) 12])
  rw [Real.log_pow] at hle
  simp only [Function.comp_apply, id, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by linarith)

theorem log_eventually_lem {z : ℕ → ℝ} (h : R.ConvexMeasureNs764 z) (k : ℕ) :
    R.ConvexMeasureNs764 fun i => z i + k * IsConvexMeasureEqZeroPred14 R i := by
  obtain ⟨h0, c, hc, h1⟩ := h
  have ht := (tendsto_eq_lem_120 (R := R)).const_mul (k : ℝ)
  rw [mul_zero] at ht
  refine ⟨?_, (c + 2) / 2, by linarith, ?_⟩ <;>
    filter_upwards [h0, h1, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1,
      ht.eventually (gt_mem_nhds (show (0 : ℝ) < (2 - c) / 2 by linarith))] with i a b matrix_eq_zero_lem_168 d
  · have := Real.log_nonneg (exp_le_lem_310 matrix_eq_zero_lem_168)
    nlinarith
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)] at d
  nlinarith

variable {P : ℕ → ℕ}

private theorem convex_measure_le_lem_4166 {i p : ℕ} (hp : p ∈ R.coreArithmeticDef_804 i) (matrix_eq_zero_lem_168 : 2 ≤ R.J i) :
    (p : ℝ) ≤ R.J i ^ 11 := by
  nlinarith [(R.matrix_linear_mem_lem_464 hp (by linarith)).2.2.1, pow_pos (show 0 < R.J i by linarith) 10]

theorem core_arithmetic_eq_lem_7640 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) : (CoreArithmeticNs226.fin P).ConvexMeasureSitesNs2 R := by
  refine ⟨hP.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h => by cases h⟩
  filter_upwards [hP, tendsto_abs_eventually_lem_2.eventually_ge_atTop 2] with i hi matrix_eq_zero_lem_168
  rw [show (11 : ℝ) * R.J i = ((11 : ℕ) : ℝ) * R.J i by norm_num, Real.exp_nat_mul]
  simp only [IsAbelianHeightsLePred24, CoreArithmeticNs226.u, Int.cast_natCast, Nat.abs_cast]
  exact (convex_measure_le_lem_4166 hi matrix_eq_zero_lem_168).trans (pow_le_pow_left₀ (by linarith)
    (by linarith [Real.add_one_le_exp (R.J i)]) 11)

theorem exp_eventually_lem_22 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.coreArithmeticDef_804 i) {z : ℕ → ℝ}
    (hz : R.ConvexMeasureNs764 z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendsto_abs_eventually_lem_2.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_abs_eventually_lem_2).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)]
    with i hi artin_galois_exists_of_submodule_matrix_lem matrix_eq_zero_lem_168 (hL : _ ≤ Real.log (R.J i))
  refine ⟨Nat.one_le_pow _ _ (Finset.mem_filter.1 hi).2.pos, ?_⟩
  calc R.J i * ((P i ^ r : ℕ) : ℝ) ≤ R.J i * (R.J i ^ 11) ^ r := by
        push_cast; gcongr; exact convex_measure_le_lem_4166 hi matrix_eq_zero_lem_168
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 (by
        nlinarith [show R.logDef_22 i = Real.log (R.J i) ^ 2 from rfl,
          Real.log_nonneg (by linarith : (1 : ℝ) ≤ R.J i)])

def coreArithmeticDef_68 (Q : ℕ → ℕ) (X X₂ : convexMeasureDef_416) : convexMeasureDef_416 := fun i ω => (X₂ i ω - X i ω) / Q i

theorem convex_measure_prop_lem_1372 (Q : ℕ → ℕ) {X X₂ : convexMeasureDef_416} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (coreArithmeticDef_68 Q X X₂ i) :=
  ((l₂ i).mvpoly_poly_eq_lem_28 (l i)).comp fun p => (p.1 - p.2) / (Q i : ℤ)

theorem exp_eventually_lem_6 {Q : ℕ → ℕ} {X X₂ : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q X X₂) :
    R.ConvexMeasureNs834 X₂ (X + IsAbelianHeightsLePred24 Q • coreArithmeticDef_68 Q X X₂) := by
  refine ConvexMeasureNs178.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hc
  apply hω
  simp only [Pi.add_apply, convex_measure_eq_lem_7034, coreArithmeticDef_68, IsAbelianHeightsLePred24, Int.mul_ediv_cancel' hc.dvd]
  ring

theorem convex_measure_prop_of_exp_lem_14 (Q : ℕ → ℕ) {X X₂ : convexMeasureDef_416} {z} (h : R.ConvexMeasureNs40 X z) (h₂ : R.ConvexMeasureNs40 X₂ z)
    {N : ℕ → ℝ} (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) :
    R.Below (coreArithmeticDef_68 Q X X₂) N := by
  refine ConvexMeasureNs178.mono' (h.IsPolynomialRingsLePred.add h₂.IsPolynomialRingsLePred) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _))
  have hq : |coreArithmeticDef_68 Q X X₂ i ω| ≤ |X₂ i ω| + |X i ω| :=
    (Int.abs_ediv_le_abs _ _).trans (abs_sub _ _)
  have hq' : |(coreArithmeticDef_68 Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ)| + |(X i ω : ℝ)| := by exact_mod_cast hq
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  simp only [not_or, not_lt] at hc
  linarith [hc.1, hc.2]

end PlacedTensorLiouville.Heights.ConvexMeasureNs678
