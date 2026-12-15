module

public import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureEq
public import Proofs.ConvexMeasure.HeightsCardEventually6

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureIndexNs
open ConvexMeasureNs2052

section Index
variable {σ : Type} [Fintype σ]

theorem convex_measure_iff_lem_124 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := measureReal_mono fun ω => h ω

theorem convex_measure_le_lem_3616 (A : towerBound → Prop) : 0 ≤ card_abs_prod_le_lem A := measureReal_nonneg

theorem convex_measure_le_lem_2346 {Z : σ → towerBound → ℤ} (l : ∀ α, Loc (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % Q α) (Measure.pi fun α => IsConvexMeasureLePred120 (Q α)) ≤
      absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω) p + absMeasurableDef (p.map fun x α => x α % Q α) (Measure.pi fun α => IsConvexMeasureLePred120 (Q α)) := by
  have := fun α => exp_le_lem_536 (hQ α)
  exact (convex_measure_le_lem_2026 _ _ _).trans (add_le_add (convex_measure_le_of_measurable_lem_20 (MatrixLinearNs370.Loc.coreArithmeticDef_34 l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

theorem convex_measure_eq_of_zmod_lem_424 {E : towerBound → σ → ZMod q} (h : MatrixLinearNs1134 E) :
    CoreArithmeticInjNs2.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => IsConvexMeasureLePred120 q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := exp_le_lem_536 (u := q) (by exact_mod_cast hq)
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable_eq_lem_70 l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, ncard_mem_lem (Set.finite_Ico _ _), hc]
  by_cases core_arithmetic_prop_lem_2620 : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (core_arithmetic_prop_lem_2620 α).1 (core_arithmetic_prop_lem_2620 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [core_arithmetic_prop_lem_2620]
  · obtain ⟨α, hα⟩ := not_forall.1 core_arithmetic_prop_lem_2620
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

theorem zmod_exists_lem_18 {Z : σ → towerBound → ℤ} (l : ∀ α, Loc (Z α)) {E : σ → towerBound → ZMod q} (h : MatrixLinearNs1134 fun ω α => E α ω) :
    absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => IsConvexMeasureLePred120 q) ≤
      card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← convex_measure_eq_of_zmod_lem_424 h]
  refine (abs_ne_lem_38 ((MatrixLinearNs370.Loc.coreArithmeticDef_34 l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun coeff_ne_zero_of_val_lem => hcon ⟨α, coeff_ne_zero_of_val_lem⟩
  simp only [Function.comp, this, ZMod.val_intCast]

theorem zmod_exists_lem_42 {Z : σ → towerBound → ℤ} (l : ∀ α, Loc (Z α)) : ∃ E : σ → towerBound → ZMod q,
    (MatrixLinearNs1134 fun ω α => E α ω) ∧ (card_abs_prod_le_lem fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => IsConvexMeasureLePred120 q) := by
  obtain ⟨E₀, -, -, h_step_hyp_40588, -⟩ := MatrixLinearNs370.disjoint_exists_lem_62 (σ → ZMod q) ∅
  have h_step_hyp_60890 : Loc fun ω α => (Z α ω : ZMod q) := (MatrixLinearNs370.Loc.coreArithmeticDef_34 l).comp fun x α => (x α : ZMod q)
  have primeDef_224 : Loc fun ω α => Z α ω % (q : ℤ) := (MatrixLinearNs370.Loc.coreArithmeticDef_34 l).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := h_step_hyp_40588.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨I, hI⟩ := h_step_hyp_40588.1
  obtain ⟨I', hI'⟩ := h_step_hyp_60890
  obtain ⟨g, -, hg⟩ := MatrixLinearNs370.combinatorics_graph_ne_lem_72 (I := I ∪ I') (hI.mono (by simp)) (hI'.mono (by simp))
    (ε := absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => IsConvexMeasureLePred120 q)) fun A => by
      rw [← convex_measure_eq_of_zmod_lem_424 h_step_hyp_40588, convex_measure_eq_zero_lem_282]
      have h := (abs_sub_le_iff.1 (abs_le_lem_1066 (CoreArithmeticInjNs2.map fun ω α => ((E₀ ω α).val : ℤ))
        (CoreArithmeticInjNs2.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurable_eq_lem_70 lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurable_eq_lem_70 primeDef_224) MeasurableSet.of_discrete] at h
      simpa [card_abs_prod_le_lem] using h
  exact ⟨fun α ω => convex_measure_eq_lem_1760 g E₀ ω α, h_step_hyp_40588.convex_measure_eq_lem_1760 g, (convex_measure_iff_lem_124 fun ω hω => Function.ne_iff.2 hω).trans hg⟩
end Index

section Hom
variable {σ τ K : Type} [CommRing K]

def polyDef_76 [DecidableEq σ] (α γ : σ) (b c : K) : (σ → K) →+ (σ → K) :=
  AddMonoidHom.mk' (fun x => Function.update x α (b * x α + c * x γ)) fun x y => by
    funext δ
    by_cases hδ : δ = α <;> simp [hδ]
    ring

theorem surj_prop_lem_42 [DecidableEq σ] {α γ : σ} (coeff_ne_zero_of_val_lem : α ≠ γ) {b : K} (hb : IsUnit b) (c : K) :
    Function.Surjective (polyDef_76 α γ b c) := fun y => by
  obtain ⟨b', hb'⟩ := hb.exists_right_inv
  refine ⟨Function.update y α (b' * (y α - c * y γ)), funext fun δ => ?_⟩
  by_cases hδ : δ = α
  · simp [polyDef_76, hδ, coeff_ne_zero_of_val_lem.symm, ← mul_assoc, hb']
  · simp [polyDef_76, hδ]

end Hom

variable {R : ConvexMeasureNs2052} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem prime_iff_lem_50 : ∀ᶠ p in R.convexMeasureDef_102, p.2.Prime := by
  filter_upwards [R.prime_eventually_lem_12, R.tendsto_eq_lem_588.eventually (tendsto_abs_eventually_lem_2.eventually_ge_atTop 1)] with p h matrix_eq_zero_lem_168
  exact (R.matrix_linear_mem_lem_464 h matrix_eq_zero_lem_168).1

theorem prime_iff_lem_10 {f g : ℕ × ℕ → ℝ} :
    f =O[R.convexMeasureDef_102] g ↔ (fun p : ℕ × Nat.Primes => f (p.1, p.2)) =O[R.primeDef_32] fun p => g (p.1, p.2) := by
  simp only [isBigO_iff, R.prime_prop_lem_14]
  refine exists_congr fun c => ⟨fun h => h.mono fun p hp _ => hp, fun h => ?_⟩
  filter_upwards [h, prime_iff_lem_50] with p hp hP using hp hP

theorem prime_iff_lem_6 {Z : σ → convexMeasureDef_416} : R.ConvexMeasureNs588 Z ↔
    (fun p : ℕ × Nat.Primes => absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α p.1 ω % (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))
      (Measure.pi fun _ => IsConvexMeasureLePred120 (((p.2 : ℕ) ^ R.n : ℕ) : ℤ))) =O[R.primeDef_32] fun p => 1 / R.J p.1 := by
  simp only [Nat.cast_pow]
  exact prime_iff_lem_10

theorem exp_eventually_lem_14 : ∀ᶠ p in R.primeDef_32, R.J p.1 * (((p.2 : ℕ) ^ R.n : ℕ) : ℝ) ≤ Real.exp (R.logDef_22 p.1) := by
  rw [R.prime_prop_lem_14]
  have diff_on_diff_exists_lem_8 := (Real.tendsto_log_atTop.comp (tendsto_abs_eventually_lem_2 (R := R))).eventually_ge_atTop ((11 * R.n + 1 : ℕ) : ℝ)
  filter_upwards [R.prime_eventually_lem_12, R.tendsto_eq_lem_588.eventually (tendsto_abs_eventually_lem_2.eventually_ge_atTop 2), R.tendsto_eq_lem_588.eventually diff_on_diff_exists_lem_8]
    with p h matrix_eq_zero_lem_168 hl _
  have hP := (R.matrix_linear_mem_lem_464 h (by linarith)).2.2.1
  have h_lt_hyp_1466 : 0 < R.J p.1 := by linarith
  have h_step_hyp_13094 : (p.2 : ℝ) ≤ R.J p.1 ^ 11 := by
    refine hP.trans ?_
    rw [pow_succ' _ 10]
    gcongr
  have h_ne_zero_hyp_608 : 0 ≤ Real.log (R.J p.1) := Real.log_nonneg (by linarith)
  calc R.J p.1 * ((p.2 ^ R.n : ℕ) : ℝ) ≤ R.J p.1 * (R.J p.1 ^ 11) ^ R.n := by
        push_cast
        gcongr
    _ = Real.exp (((11 * R.n + 1 : ℕ) : ℝ) * Real.log (R.J p.1)) := by
        rw [Real.exp_nat_mul, Real.exp_log h_lt_hyp_1466]
        ring
    _ ≤ Real.exp (R.logDef_22 p.1) := by
        rw [logDef_22, sq]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hl h_ne_zero_hyp_608)

theorem exp_eventually_of_log_lem {z : ℕ → ℝ} (hz : R.ConvexMeasureNs764 z) {Q : ℕ → ℕ} (h1 : ∀ i, 1 ≤ Q i) (hQ : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 Q))
    (h : R.matrix_linear_le_lem_4 (fun i => Real.log (Q i)) < R.matrix_linear_le_lem_4 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Q i ≤ Real.exp (z i) := by
  have diff_on_diff_exists_lem_8 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_abs_eventually_lem_2
  have h₁ := diff_on_diff_exists_lem_8.add hQ.tendsto_log_le_lem_10.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz.tendsto_prop_of_matrix_lem h, exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right matrix_eq_zero_lem_168, ← Real.log_mul matrix_eq_zero_lem_168.ne' h_ne_zero_hyp_604.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos matrix_eq_zero_lem_168 h_ne_zero_hyp_604)).1 hi).le

theorem zmod_eventually_lem_2 {u : convexMeasureDef_58} (hu : R.ConvexMeasureNs88 u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.primeDef_32, IsUnit (u p.1 : ZMod ((p.2 : ℕ) ^ R.n)) := by
  filter_upwards [R.convex_measure_eventually_lem_16 u hu h0] with p hp
  rw [ZMod.coe_int_isUnit_iff_isCoprime]
  push_cast
  exact ((Nat.prime_iff_prime_int.1 p.2.2).coprime_iff_not_dvd.2 hp).pow_left

theorem convex_measure_eq_of_prime_surj_lem [DecidableEq σ] [DecidableEq τ] {Z : σ → convexMeasureDef_416} {E} (h : R.ConvexMeasureNs1482 Z E) {Z' : τ → convexMeasureDef_416}
    (Φ : ∀ p : ℕ × Nat.Primes, (σ → ZMod ((p.2 : ℕ) ^ R.n)) →+ (τ → ZMod ((p.2 : ℕ) ^ R.n)))
    (hΦ : ∀ᶠ p in R.primeDef_32, Function.Surjective (Φ p))
    (IsConvexMeasureExistsPred82 : ∀ p ω, Φ p (fun α => (Z α p.1 ω : ZMod _)) = fun β => (Z' β p.1 ω : ZMod _)) :
    R.ConvexMeasureNs1482 Z' fun p β ω => Φ p (fun α => E p α ω) β := by
  refine ⟨?_, convex_measure_eq_lem_7324 h.2 (fun _ => convex_measure_le_lem_3616 _) (Eventually.of_forall fun p => convex_measure_iff_lem_124 fun ω hω => ?_)⟩
  · filter_upwards [h.1, hΦ] with p hp hs using hp.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 _ hs)
  · by_contra hcon
    have e : (fun α => E p α ω) = fun α => (Z α p.1 ω : ZMod _) :=
      funext fun α => by_contra fun coeff_ne_zero_of_val_lem => hcon ⟨α, coeff_ne_zero_of_val_lem⟩
    obtain ⟨β, hβ⟩ := hω
    exact hβ (congrFun ((congrArg (Φ p) e).trans (IsConvexMeasureExistsPred82 p ω)) β)

end PlacedTensorLiouville.Heights.ConvexMeasureIndexNs
