module

public import Proofs.Measure.MeasureFilterExp2
import Proofs.Measure.MeasureEventuallyFilterLe21

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2171
open AuxNs6363
variable {R : AuxNs6363}

theorem le_of_nnreal_lem_74 {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le

theorem eventually_filter_le_of_tendsto_lem_7 {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
  exact ((div_lt_div_iff_of_pos_right aux_sym_5952).1 hi).le

theorem of_tendsto_nhds_lem_10 {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.AuxNs2477 f :=
  (eq_of_tendsto_eventually_lem_5 (eventually_filter_le_of_tendsto_lem_7 ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_filter_lem_9)
    hf h0) h2 hf).1

theorem exp_of_tendsto_nhds_lem {Y : auxDef_6683} (hY : R.aux_sym_270 Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.AuxNs1162 Y fun i => Real.exp (f i) / R.J i := by
  refine AuxNs803.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_filter_le_of_tendsto_lem_7 (AuxNs4012.tendsto_nhds_lem_276 (s / 2) 1) hf (half_lt_self h0), AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ aux_sym_5952, ← Real.exp_log aux_sym_5952, ← Real.exp_add, Real.exp_log aux_sym_5952]
  exact Real.exp_le_exp.2 (by linarith)

theorem of_prod_lem_5 {Z Y : auxDef_6683} {z} (aux_sym_5944 : R.AuxNs131 Z z) (hz : 0 < R.aux_decl_53 z) (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) : R.AuxNs131 (Z + Y) z := by
  have ind : R.AuxNs1655 Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => le_of_measure_lem_10 _ _) fun i => ?_
    have := aux_le_lem_1140 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((measurable_lem_45 (aux_sym_5944.1 () i)).prodMk (measurable_lem_45 (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (measurable_lem_45 (hY i))] at this
  refine (of_exp_lem_12 aux_sym_5944 (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using exp_of_tendsto_nhds_lem hb (aux_sym_5944.2.1 ()).tendsto_nhds_lem_8 hz

theorem aux_sym_1234 {s : ℝ} (hs : 0 < s) : ∃ u, (aux_sym_360.inf u).AuxNs149 R ∧ (aux_sym_360.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 2] with i aux_sym_5952
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (aux_sym_360.inf u).depth R = s := by
    refine AuxNs6363.aux_eq_lem_283
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (AuxNs4012.tendsto_nhds_lem_276 s 0) (AuxNs4012.tendsto_nhds_lem_276 s 1) ?_ ?_)
    · filter_upwards [AuxNs594.eventually_filter_lt_lem_3] with i aux_sym_5952
      refine div_le_div_of_nonneg_right ?_ aux_sym_5952.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) aux_sym_5952.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [AuxNs594.eventually_filter_lt_lem_3] with i aux_sym_5952
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs aux_sym_5952)
  · filter_upwards [up, AuxNs594.eventually_filter_lt_lem_3] with i hi aux_sym_5952
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self aux_sym_5952.le]

noncomputable def aux_decl_713 (R : AuxNs6363) (𝔭 : aux_sym_360) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : aux_sym_360} {z : ℕ → ℝ}

theorem aux_eq_lem_16058 : aux_decl_713 R 𝔭 z 0 = z := by
  funext i
  simp [aux_decl_713]

private theorem tendsto_nhds_lem_114 (h_step_13091 : 𝔭.AuxNs149 R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, aux_sym_360.depth] using
    h_step_13091.2.1.tendsto_filter_lem_8.1.add (AuxNs4012.tendsto_nhds_lem_202.const_mul k)

theorem tendsto_nhds_lem_65 (h_step_13091 : 𝔭.AuxNs149 R) (hz : R.AuxNs2477 z) (α : ℕ) :
    Tendsto (fun i => aux_decl_713 R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 z - α * 𝔭.depth R)) := by
  simpa only [aux_decl_713, sub_div, mul_div_assoc] using hz.tendsto_nhds_lem_8.sub ((tendsto_nhds_lem_114 h_step_13091 5).const_mul (α : ℝ))

variable {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)

theorem aux_sym_1233 (hn : 0 < R.n) (h_step_13091 : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) (hz : R.AuxNs2477 z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.aux_decl_53 z) : W.toAuxStruct239.auxDef_5240 𝔭 Set.univ ρ (aux_decl_713 R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.aux_decl_53 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.AuxNs2477 (aux_decl_713 R 𝔭 z α) := fun α hα =>
    of_tendsto_nhds_lem_10 (tendsto_nhds_lem_65 h_step_13091 hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.aux_le_lem_8118.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.of_eventually_filter_lem_21 hn h_step_13091 hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using eventually_filter_le_of_tendsto_lem_7 (tendsto_nhds_lem_114 h_step_13091 1) (tendsto_nhds_lem_65 h_step_13091 hz _) (above (α + 1) hα)
    · simp only [aux_decl_713]
      push_cast
      ring
  · filter_upwards [AuxNs4012.aux_le_lem_9002 h_step_13091, h_step_13091.1, tendsto_filter_lem_9.eventually_ge_atTop 1] with i hm hu aux_sym_5952
    have e : aux_decl_713 R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + aux_decl_713 R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [aux_decl_713]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.aux_sym_199 i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ aux_sym_5952 (by norm_num)

end aux_sym_4249.AuxNs1028.AuxNs2171
