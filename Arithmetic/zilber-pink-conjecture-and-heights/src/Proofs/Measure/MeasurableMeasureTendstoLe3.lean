module

public import Proofs.Measure.MeasureFilterExp11
import Proofs.Measure.MeasureEventuallyFilterLe62

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2171
open AuxNs6363
variable {R : AuxNs6363}

theorem le_of_nnreal_lem_74 {x y : ℝ} (K : ℝ)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  refine ge_of_tendsto (f := fun ε : ℝ≥0 => y + ε * K) (x := 𝓝[>] 0) ?_ ?_
  · simpa using (tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto 0).mul_const K)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using h ε hε.1 hε.2

theorem eventually_filter_le_of_tendsto_lem_7 {f g : ℕ → ℝ} {s t : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [tendsto_filter_lem_9.eventually_gt_atTop 0,
    (hg.sub hf).eventually (lt_mem_nhds (sub_pos.2 h))] with i aux_sym_5952 hi
  rw [← sub_div] at hi
  linarith [(div_pos_iff_of_pos_right aux_sym_5952).1 hi]

theorem of_tendsto_nhds_lem_10 {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.AuxNs2477 f := by
  have hm : Tendsto (fun i => R.logDef_34 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto tendsto_filter_lem_9).tendsto_div_nhds_zero
  exact (eq_of_tendsto_eventually_lem_5 (eventually_filter_le_of_tendsto_lem_7 hm hf h0) h2 hf).1

theorem exp_of_tendsto_nhds_lem {Y : auxDef_6683} (hY : R.aux_sym_270 Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.AuxNs1162 Y fun i => Real.exp (f i) / R.J i := by
  refine (hY (s / 2) (by positivity)).mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [eventually_filter_le_of_tendsto_lem_7 (AuxNs4012.tendsto_nhds_lem_276 (s / 2) 1) hf (by linarith),
    tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  have hle : Real.exp (s / 2 * R.J i) ≤ Real.exp (f i) / R.J i := calc
    _ = Real.exp (s / 2 * R.J i + Real.log (R.J i)) / R.J i := by
      rw [Real.exp_add, Real.exp_log aux_sym_5952, mul_div_cancel_right₀ _ aux_sym_5952.ne']
    _ ≤ _ := by gcongr; linarith
  exact measureReal_mono fun ω hω => lt_of_le_of_lt hle hω

theorem of_prod_lem_5 {Z Y : auxDef_6683} {z} (aux_sym_5944 : R.AuxNs131 Z z) (hz : 0 < R.aux_decl_53 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.AuxNs803 fun i => aux_sym_5955 (aux_sym_7730.map fun ω => (Z i ω, Y i ω)) ((aux_sym_7730.map (Z i)).prod (aux_sym_7730.map (Y i))))
    (hb : R.aux_sym_270 Y) : R.AuxNs131 (Z + Y) z := by
  have hs : R.AuxNs2477 z := aux_sym_5944.2.1 ()
  have hn : R.AuxNs1655 Z fun _ : Unit => Y := by
    refine hi.mono (fun i => le_of_measure_lem_10 _ _) fun i => ?_
    have mZ := measurable_lem_45 (aux_sym_5944.1 () i)
    have aux_sym_1612 := measurable_lem_45 (hY i)
    have aux_sym_9701 : Measurable fun y : ℤ => fun _ : Unit => y := by fun_prop
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × ℤ)
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × (Unit → ℤ))
    convert aux_le_lem_1140 _ _ (Prod.map id fun y : ℤ => fun _ : Unit => y) using 2
    · rw [Measure.map_map (measurable_id.prodMap aux_sym_9701) (mZ.prodMk aux_sym_1612)]; rfl
    · rw [← Measure.map_prod_map _ _ measurable_id aux_sym_9701, Measure.map_id, Measure.map_map aux_sym_9701 aux_sym_1612]; rfl
    all_goals infer_instance
  exact (of_exp_lem_12 aux_sym_5944 (fun _ => hY) hn (fun _ v => v ())
    ⟨1, by simpa using exp_of_tendsto_nhds_lem hb hs.tendsto_nhds_lem_8 hz⟩).1

theorem aux_sym_1234 {s : ℝ} (hs : 0 < s) : ∃ u, (aux_sym_360.inf u).AuxNs149 R ∧ (aux_sym_360.inf u).depth R = s := by
  set u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 1 < (u i : ℝ) ∧ s * R.J i ≤ Real.log (u i) ∧
      Real.log (u i) ≤ s * R.J i + Real.log 2 := by
    filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop 1] with i hi
    have h1 : 1 < Real.exp (s * R.J i) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
    have hu : Real.exp (s * R.J i) ≤ u i := Nat.le_ceil _
    have hu' : (u i : ℝ) ≤ 2 * Real.exp (s * R.J i) := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (s * R.J i)).le]
    refine ⟨hi, by linarith, (Real.le_log_iff_exp_le (by linarith)).2 hu, ?_⟩
    calc Real.log (u i) ≤ Real.log (2 * Real.exp (s * R.J i)) := Real.log_le_log (by linarith) hu'
      _ = _ := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  have aux_sym_10764 := (tendsto_const_nhds (x := s)).add
    ((tendsto_const_nhds (x := Real.log 2)).div_atTop (tendsto_filter_lem_9 (R := R)))
  rw [add_zero] at aux_sym_10764
  have ht : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds aux_sym_10764 ?_ ?_ <;>
      filter_upwards [hb] with i ⟨aux_sym_5952, _, h2, h3⟩
    · exact (le_div_iff₀ (by linarith)).2 h2
    · rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]; linarith
  have hd : (aux_sym_360.inf u).depth R = s := AuxNs6363.aux_eq_lem_283 ht
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => (by rw [hd]; exact hs)⟩, hd⟩ <;>
    filter_upwards [hb] with i ⟨aux_sym_5952, h1, _, h3⟩
  · exact_mod_cast h1
  · simp only [aux_sym_2745, Int.cast_natCast, Nat.abs_cast]
    change (u i : ℝ) ≤ _
    rw [← Real.exp_log (by linarith : (0 : ℝ) < u i)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])

noncomputable def aux_decl_713 (R : AuxNs6363) (𝔭 : aux_sym_360) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : aux_sym_360} {z : ℕ → ℝ}

theorem aux_eq_lem_16058 : aux_decl_713 R 𝔭 z 0 = z := by
  funext i; simp [aux_decl_713]

private theorem tendsto_nhds_lem_114 (h_step_13091 : 𝔭.AuxNs149 R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ)
    (𝓝 (𝔭.depth R)) := by
  have := h_step_13091.2.1.tendsto_filter_lem_8.1.add ((AuxNs4012.tendsto_nhds_lem_202 (R := R)).const_mul k)
  rw [mul_zero, add_zero] at this
  exact this.congr fun i => by ring

theorem tendsto_nhds_lem_65 (h_step_13091 : 𝔭.AuxNs149 R) (hz : R.AuxNs2477 z) (α : ℕ) :
    Tendsto (fun i => aux_decl_713 R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 z - α * 𝔭.depth R)) :=
  (hz.tendsto_nhds_lem_8.sub ((tendsto_nhds_lem_114 h_step_13091 5).const_mul (α : ℝ))).congr fun i => by simp only [aux_decl_713]; ring

variable {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c)

theorem aux_sym_1233 (hn : 0 < R.n) (h_step_13091 : 𝔭.AuxNs149 R) (hd : 0 < 𝔭.depth R) (hz : R.AuxNs2477 z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.aux_decl_53 z) : W.toAuxStruct239.auxDef_5240 𝔭 Set.univ ρ (aux_decl_713 R 𝔭 z) := by
  have hle : ∀ α ≤ ρ, (α : ℝ) * 𝔭.depth R ≤ ρ * 𝔭.depth R := fun α hα => by gcongr
  have hsize : ∀ α ≤ ρ, R.AuxNs2477 (aux_decl_713 R 𝔭 z α) := fun α hα =>
    of_tendsto_nhds_lem_10 (tendsto_nhds_lem_65 h_step_13091 hz α) (by linarith [hle α hα])
      (by linarith [hz.aux_le_lem_8118.2, mul_nonneg (Nat.cast_nonneg α) hd.le])
  have aux_sym_5024 : ∀ α i, aux_decl_713 R 𝔭 z α i =
      aux_decl_713 R 𝔭 z (α + 1) i + (Real.log (𝔭.u i) + 5 * Real.log (R.J i)) :=
    fun α i => by simp only [aux_decl_713]; push_cast; ring
  refine ⟨fun α hα => ⟨trivial, hsize α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.of_eventually_filter_lem_21 hn h_step_13091 hd (hsize α hα.le) (hsize _ hα) ?_
      (Eventually.of_forall fun i => le_of_eq (by rw [aux_sym_5024 α i, add_assoc]))
    refine (eventually_filter_le_of_tendsto_lem_7 (tendsto_nhds_lem_114 h_step_13091 1) (tendsto_nhds_lem_65 h_step_13091 hz (α + 1)) ?_).mono
      fun i h => by linarith
    have := hle (α + 1) hα
    push_cast at this ⊢; linarith
  · filter_upwards [AuxNs4012.aux_le_lem_9002 h_step_13091, tendsto_filter_lem_9.eventually_ge_atTop 1, h_step_13091.1]
      with i hm aux_sym_5952 hu
    have hu0 : (0 : ℝ) < 𝔭.u i := by exact_mod_cast (by omega : 0 < 𝔭.u i)
    have h5 : Real.exp (5 * Real.log (R.J i)) = R.J i ^ 5 := by
      rw [show (5 : ℝ) * _ = ((5 : ℕ) : ℝ) * Real.log (R.J i) by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity)]
    rw [aux_sym_5024 α, Real.exp_add, Real.exp_add, Real.exp_log hu0, h5]
    have hm' : R.J i * 𝔭.aux_sym_199 i ≤ R.J i ^ 5 * 𝔭.u i := calc
      R.J i * 𝔭.aux_sym_199 i ≤ R.J i * 𝔭.u i := mul_le_mul_of_nonneg_left hm (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ aux_sym_5952 (by norm_num)) hu0.le
    calc _ ≤ R.J i ^ 5 * 𝔭.u i * Real.exp (aux_decl_713 R 𝔭 z (α + 1) i) :=
          mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
      _ = _ := by ring

end aux_sym_4249.AuxNs1028.AuxNs2171
