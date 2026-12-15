module

public import Proofs.ConvexMeasure.HeightsArtinGalois1548
import Proofs.ConvexMeasure.ConvexMeasureNs1276AbsEventually52

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs662
open ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052}

theorem tendsto_le_lem_22 {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le

theorem convex_measure_eventually_of_tendsto_lem_4 {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, ConvexMeasureIndexNs.exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
  exact ((div_lt_div_iff_of_pos_right matrix_eq_zero_lem_168).1 hi).le

theorem convex_measure_prop_of_tendsto_lem_4 {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.ConvexMeasureNs764 f :=
  (convex_measure_eq_of_tendsto_lem_8 (convex_measure_eventually_of_tendsto_lem_4 ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_abs_eventually_lem_2)
    hf h0) h2 hf).1

theorem exp_eq_of_tendsto_lem {Y : convexMeasureDef_416} (hY : R.ConvexMeasurePermNs Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.Below Y fun i => Real.exp (f i) / R.J i := by
  refine ConvexMeasureNs178.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [convex_measure_eventually_of_tendsto_lem_4 (ConvexMeasureNs1276.tendsto_log_eq_lem_34 (s / 2) 1) hf (half_lt_self h0), ConvexMeasureIndexNs.exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ matrix_eq_zero_lem_168, ← Real.exp_log matrix_eq_zero_lem_168, ← Real.exp_add, Real.exp_log matrix_eq_zero_lem_168]
  exact Real.exp_le_exp.2 (by linarith)

theorem convex_measure_prop_lem_1226 {Z Y : convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z) (hz : 0 < R.matrix_linear_le_lem_4 z) (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) : R.ConvexMeasureNs40 (Z + Y) z := by
  have ind : R.ConvexMeasureNs492 Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => convex_measure_le_lem_3812 _ _) fun i => ?_
    have := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((measurable_eq_lem_70 (IsConvexMeasureExistsPred82.1 () i)).prodMk (measurable_eq_lem_70 (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (measurable_eq_lem_70 (hY i))] at this
  refine (convex_measure_eq_of_exp_lem_10 IsConvexMeasureExistsPred82 (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using exp_eq_of_tendsto_lem hb (IsConvexMeasureExistsPred82.2.1 ()).tendsto_prop_of_matrix_lem hz

theorem convex_measure_exists_lem_48 {s : ℝ} (hs : 0 < s) : ∃ u, (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R ∧ (CoreArithmeticNs226.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 2] with i matrix_eq_zero_lem_168
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (CoreArithmeticNs226.inf u).depth R = s := by
    refine ConvexMeasureNs2052.artin_galois_eventually_lem_6
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (ConvexMeasureNs1276.tendsto_log_eq_lem_34 s 0) (ConvexMeasureNs1276.tendsto_log_eq_lem_34 s 1) ?_ ?_)
    · filter_upwards [ConvexMeasureIndexNs.exp_eventually_lem_2] with i matrix_eq_zero_lem_168
      refine div_le_div_of_nonneg_right ?_ matrix_eq_zero_lem_168.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, ConvexMeasureIndexNs.exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) matrix_eq_zero_lem_168.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [ConvexMeasureIndexNs.exp_eventually_lem_2] with i matrix_eq_zero_lem_168
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs matrix_eq_zero_lem_168)
  · filter_upwards [up, ConvexMeasureIndexNs.exp_eventually_lem_2] with i hi matrix_eq_zero_lem_168
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self matrix_eq_zero_lem_168.le]

noncomputable def IsConvexMeasureEqZeroPred14 (R : ConvexMeasureNs2052) (𝔭 : CoreArithmeticNs226) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : CoreArithmeticNs226} {z : ℕ → ℝ}

theorem tendsto_log_eq_lem_40 : IsConvexMeasureEqZeroPred14 R 𝔭 z 0 = z := by
  funext i
  simp [IsConvexMeasureEqZeroPred14]

private theorem tendsto_log_eq_lem_14 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, CoreArithmeticNs226.depth] using
    h_step_hyp_14842.2.1.tendsto_log_le_lem_10.1.add (ConvexMeasureNs1276.tendsto_log_eq_lem_26.const_mul k)

theorem tendsto_eq_lem_120 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hz : R.ConvexMeasureNs764 z) (α : ℕ) :
    Tendsto (fun i => IsConvexMeasureEqZeroPred14 R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 z - α * 𝔭.depth R)) := by
  simpa only [IsConvexMeasureEqZeroPred14, sub_div, mul_div_assoc] using hz.tendsto_prop_of_matrix_lem.sub ((tendsto_log_eq_lem_14 h_step_hyp_14842 5).const_mul (α : ℝ))

variable {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)

theorem IsConvexMeasureLePred18 (hn : 0 < R.n) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) (hz : R.ConvexMeasureNs764 z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.matrix_linear_le_lem_4 z) : W.toConvexMeasureNs1562.IsPrimePrimeEqPred 𝔭 Set.univ ρ (IsConvexMeasureEqZeroPred14 R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.matrix_linear_le_lem_4 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.ConvexMeasureNs764 (IsConvexMeasureEqZeroPred14 R 𝔭 z α) := fun α hα =>
    convex_measure_prop_of_tendsto_lem_4 (tendsto_eq_lem_120 h_step_hyp_14842 hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.tendsto_eventually_lem_36.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.convex_measure_prop_of_log_lem_34 hn h_step_hyp_14842 hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using convex_measure_eventually_of_tendsto_lem_4 (tendsto_log_eq_lem_14 h_step_hyp_14842 1) (tendsto_eq_lem_120 h_step_hyp_14842 hz _) (above (α + 1) hα)
    · simp only [IsConvexMeasureEqZeroPred14]
      push_cast
      ring
  · filter_upwards [ConvexMeasureNs1276.abs_eventually_lem_52 h_step_hyp_14842, h_step_hyp_14842.1, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hm hu matrix_eq_zero_lem_168
    have e : IsConvexMeasureEqZeroPred14 R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + IsConvexMeasureEqZeroPred14 R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [IsConvexMeasureEqZeroPred14]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.sumDef_10 i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ matrix_eq_zero_lem_168 (by norm_num)

end PlacedTensorLiouville.Heights.ConvexMeasureNs662
