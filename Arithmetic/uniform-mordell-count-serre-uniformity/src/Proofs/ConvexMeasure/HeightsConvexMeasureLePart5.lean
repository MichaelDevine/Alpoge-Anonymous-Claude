module

public import Proofs.ConvexMeasure.HeightsCoeffAbsEq
public import Proofs.ConvexMeasure.HeightsMatrixLinear1552
public import Proofs.ConvexMeasure.HeightsConvexMeasureEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

theorem convex_measure_le_lem_2184 (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem disjoint_exists_lem_48 (q : ℕ) (I : Finset CombinatoricsGraphNs16) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (convexMeasureDef_668 q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega

namespace ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052}
theorem log_eventually_lem_2 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendsto_abs_eventually_lem_2.eventually_ge_atTop 4] with i h IsComplexAnalyticMemPred12
  have ConvexMeasureNs1344 : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [convex_measure_le_lem_2408 IsComplexAnalyticMemPred12 ConvexMeasureNs1344 (by norm_num : 10 < 11), one_le_pow₀ (n := 10) ConvexMeasureNs1344]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [convex_measure_le_lem_2408 IsComplexAnalyticMemPred12 ConvexMeasureNs1344 (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) ConvexMeasureNs1344]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg ConvexMeasureNs1344)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le

theorem ConvexMeasureNs1482.disjoint_exists_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) :
    ∃ I : ℕ → Finset CombinatoricsGraphNs16, ∀ᶠ p in R.primeDef_32, DependsOn (fun ω α => E p α ω) (I p.1 : Set CombinatoricsGraphNs16) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.coreArithmeticDef_804 i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.prime_eventually_lem_12] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)

variable {Z : Fin 2 → convexMeasureDef_416} {z : Fin 2 → ℕ → ℝ}
theorem ConvexMeasureNs52.convex_measure_prop_of_log_lem_56 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.ConvexMeasureNs40 (Z 0 + Z 1) (z 0) := by
  have below : R.Below (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 1).IsPolynomialRingsLePred
    filter_upwards [hz, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hz ConvexMeasureNs1344
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg ConvexMeasureNs1344])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (CoreArithmeticInjNs2.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top CoreArithmeticInjNs2 _)
  exact (convex_measure_eq_of_exp_lem_6 IsConvexMeasureExistsPred82 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.core_arithmetic_prop_lem_3572 0

def forms (Z : Fin 2 → convexMeasureDef_416) : Fin 3 → convexMeasureDef_416 := ![Z 0, Z 0 + Z 1, Z 1]
theorem ConvexMeasureNs52.convex_measure_exists_of_log_lem_2 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.ConvexMeasureNs40 (forms Z v) y := by
  fin_cases v
  exacts [⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 0⟩, ⟨_, IsConvexMeasureExistsPred82.convex_measure_prop_of_log_lem_56 hz⟩, ⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 1⟩]
theorem ConvexMeasureNs1482.forms {E} (h : R.ConvexMeasureNs1482 Z E) (v : Fin 3) :
    R.ConvexMeasureNs1482 (fun _ : Unit => forms Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.wittSubspaceDef_454 (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (abs_eq_lem_138 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, ConvexMeasureNs2052.forms]
  · exact h.comp (e 1)
end ConvexMeasureNs2052

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {Z : Fin 2 → convexMeasureDef_416} {z : Fin 2 → ℕ → ℝ}
def IsAbsPropPred2 (Z : Fin 2 → convexMeasureDef_416) (v : Fin 3) : S.X := S.K (fun _ : Unit => ConvexMeasureNs2052.forms Z v) fun p => top R.n 1 p.2
theorem convex_measure_eq_of_log_lem_14 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.ConvexMeasureNs1482 Z E) (v : Fin 3) :
    S.MatrixLinearExpansionNs (fun p => S.A.primeDef_126 p.2 (S.rep (S.IsAbsPropPred2 Z v) p.1)) fun p => matrixLinearDef_1552 (S.ζ p) (E p) v :=
  (convex_measure_eq_lem_5120 (S.prime_eq_lem_232 _)).sum_ne_zero_of_abs_lem (S.convex_measure_eq_lem_6842 (fun _ => IsConvexMeasureExistsPred82.convex_measure_exists_of_log_lem_2 hz v) (hE.forms v) _)
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
