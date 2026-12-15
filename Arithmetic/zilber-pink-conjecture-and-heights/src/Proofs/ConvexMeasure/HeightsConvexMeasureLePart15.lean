module
public import Proofs.ConvexMeasure.HeightsCoeffAbsEqPart2
public import Proofs.ConvexMeasure.HeightsMatrixLinear1552Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart7

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights
open CoreArithmeticNs3666

theorem convex_measure_le_lem_2184 (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  by_cases hx : 0 < x
  · have h1 : 0 < ⌈x / 2⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h2 := Nat.le_ceil (x / 2)
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ x / 2)
    refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun _ => ⟨by omega, ?_, ?_⟩⟩ <;> push_cast <;> linarith
  · exact ⟨1, odd_one, fun h => absurd h hx⟩

theorem disjoint_exists_lem_48 (q : ℕ) (I : Finset CombinatoricsGraphNs16) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (convexMeasureDef_668 q l₁ l₂) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a ∈ I, (a : ℕ × ℕ).2 < M :=
    ⟨I.sup (fun a => (a : ℕ × ℕ).2) + 1, fun a ha =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (a : ℕ × ℕ).2) ha)⟩
  refine ⟨M, M + 1, by omega, ?_⟩
  simp only [convexMeasureDef_668, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  exact ⟨fun h => absurd (hM _ h) (by simp [MatrixLinearNs370.val_iff_lem_8]),
    fun h => absurd (hM _ h) (by simp [MatrixLinearNs370.val_iff_lem_8])⟩

namespace ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052}
theorem log_eventually_lem_2 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendsto_abs_eventually_lem_2.eventually_ge_atTop 4] with i hq matrix_eq_zero_lem_168
  have ht : 1 ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  have hc : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (pow_nonneg (by linarith) _)
  have hP : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    rw [show R.J i ^ 11 = R.J i * R.J i ^ 10 by ring]
    nlinarith
  have hA : 1 ≤ R.J i ^ (11 * R.n + 1) := one_le_pow₀ (by linarith)
  have hq' : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have := pow_le_pow_left₀ (by positivity) hP R.n
    rw [← pow_mul] at this
    rw [pow_succ, pow_succ] at *
    nlinarith
  rcases (q i).eq_zero_or_pos with h0 | h0
  · simp only [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  · calc Real.log (q i) ≤ Real.log (R.J i ^ (11 * R.n + 2)) := Real.log_le_log (by exact_mod_cast h0) hq'
      _ = _ := by rw [Real.log_pow]; push_cast; ring

theorem ConvexMeasureNs1482.disjoint_exists_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) :
    ∃ I : ℕ → Finset CombinatoricsGraphNs16, ∀ᶠ p in R.primeDef_32, DependsOn (fun ω α => E p α ω) (I p.1 : Set CombinatoricsGraphNs16) := by
  classical
  let I₀ : ℕ × Nat.Primes → Finset CombinatoricsGraphNs16 := fun p =>
    if hp : Loc (fun ω α => E p α ω) then hp.choose else ∅
  refine ⟨fun i => (R.coreArithmeticDef_804 i).biUnion fun P => if hP : P.Prime then I₀ (i, ⟨P, hP⟩) else ∅, ?_⟩
  filter_upwards [h.1, tendsto_comap.eventually R.prime_eventually_lem_12] with p hp hw
  have hl : Loc (fun ω α => E p α ω) := hp.1
  refine (hl.choose_spec).mono ?_
  intro a ha
  refine Finset.mem_biUnion.2 ⟨p.2, hw, ?_⟩
  simp only [show (p.2 : ℕ).Prime from p.2.2, ↓reduceDIte]
  change a ∈ I₀ p
  simpa only [I₀, hl, ↓reduceDIte, Finset.mem_coe] using ha

variable {Z : Fin 2 → convexMeasureDef_416} {z : Fin 2 → ℕ → ℝ}
theorem ConvexMeasureNs52.convex_measure_prop_of_log_lem_56 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.ConvexMeasureNs40 (Z 0 + Z 1) (z 0) := by
  have hb : R.Below (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine ConvexMeasureNs178.mono' (IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 1).IsPolynomialRingsLePred (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hz, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi matrix_eq_zero_lem_168
    refine measureReal_mono (fun ω (hω : _ < _) => show _ < _ from lt_of_le_of_lt ?_ hω)
    have hl : 0 ≤ Real.log (R.J i) := Real.log_nonneg matrix_eq_zero_lem_168
    rw [one_mul, le_div_iff₀ (by linarith), ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have := (convex_measure_eq_of_exp_lem_6 IsConvexMeasureExistsPred82 0 (fun _ v => v 1) (fun _ x y hxy => hxy 1 (by simp)) ⟨1, hb⟩).1.core_arithmetic_prop_lem_3572 0
  simp only [Function.update_self] at this
  exact this

def forms (Z : Fin 2 → convexMeasureDef_416) : Fin 3 → convexMeasureDef_416 := ![Z 0, Z 0 + Z 1, Z 1]
theorem ConvexMeasureNs52.convex_measure_exists_of_log_lem_2 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.ConvexMeasureNs40 (forms Z v) y := by
  fin_cases v
  exacts [⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 0⟩, ⟨_, IsConvexMeasureExistsPred82.convex_measure_prop_of_log_lem_56 hz⟩, ⟨_, IsConvexMeasureExistsPred82.core_arithmetic_prop_lem_3572 1⟩]
theorem ConvexMeasureNs1482.forms {E} (h : R.ConvexMeasureNs1482 Z E) (v : Fin 3) :
    R.ConvexMeasureNs1482 (fun _ : Unit => forms Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let L : ∀ m : ℕ, (Fin 2 → ZMod m) →+ (Unit → ZMod m) := fun m =>
    AddMonoidHom.mk' (fun x _ => ![x 0, x 0 + x 1, x 1] v) fun x y => by
      funext; fin_cases v <;> simp [add_add_add_comm]
  have hL : ∀ m, Function.Surjective (L m) := fun m y => by
    fin_cases v
    exacts [⟨![y (), 0], by funext; simp [L]⟩, ⟨![y (), 0], by funext; simp [L]⟩, ⟨![0, y ()], by funext; simp [L]⟩]
  refine ⟨h.1.mono fun p hp => ?_, (isBigO_of_le _ fun p => ?_).trans h.2⟩
  · convert hp.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (L _) (hL _)) using 1
    funext ω u; fin_cases v <;> rfl
  · unfold MatrixLinearNs370.card_abs_prod_le_lem
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    obtain ⟨_, hu⟩ := hω
    apply hu
    fin_cases v <;> simp [ConvexMeasureNs2052.forms, hc]
end ConvexMeasureNs2052

namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) {Z : Fin 2 → convexMeasureDef_416} {z : Fin 2 → ℕ → ℝ}
def IsAbsPropPred2 (Z : Fin 2 → convexMeasureDef_416) (v : Fin 3) : S.X := S.K (fun _ : Unit => ConvexMeasureNs2052.forms Z v) fun p => top R.n 1 p.2
theorem convex_measure_eq_of_log_lem_14 (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs52 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.ConvexMeasureNs1482 Z E) (v : Fin 3) :
    S.MatrixLinearExpansionNs (fun p => S.A.primeDef_126 p.2 (S.rep (S.IsAbsPropPred2 Z v) p.1)) fun p => matrixLinearDef_1552 (S.ζ p) (E p) v :=
  PolynomialRingsNs6.sum_ne_zero_of_abs_lem (convex_measure_eq_lem_5120 (S.prime_eq_lem_232 _)) (S.convex_measure_eq_lem_6842 (fun _ => IsConvexMeasureExistsPred82.convex_measure_exists_of_log_lem_2 hz v) (hE.forms v) _)
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
