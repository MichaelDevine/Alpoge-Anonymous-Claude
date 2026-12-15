module

public import Proofs.ConvexMeasure.HeightsArtinGalois1548Part2
import Proofs.ConvexMeasure.ConvexMeasureNs1276AbsEventually52Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs662
open ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052}

theorem tendsto_le_lem_22 {x y : ℝ} (K : ℝ)
    (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  refine ge_of_tendsto (f := fun ε : ℝ≥0 => y + ε * K) (x := 𝓝[>] 0) ?_ ?_
  · simpa using (tendsto_const_nhds.add ((NNReal.continuous_coe.tendsto 0).mul_const K)).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using h ε hε.1 hε.2

theorem convex_measure_eventually_of_tendsto_lem_4 {f g : ℕ → ℝ} {s t : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [tendsto_abs_eventually_lem_2.eventually_gt_atTop 0,
    (hg.sub hf).eventually (lt_mem_nhds (sub_pos.2 h))] with i matrix_eq_zero_lem_168 hi
  rw [← sub_div] at hi
  linarith [(div_pos_iff_of_pos_right matrix_eq_zero_lem_168).1 hi]

theorem convex_measure_prop_of_tendsto_lem_4 {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.ConvexMeasureNs764 f := by
  have hm : Tendsto (fun i => R.logDef_22 i / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).comp_tendsto tendsto_abs_eventually_lem_2).tendsto_div_nhds_zero
  exact (convex_measure_eq_of_tendsto_lem_8 (convex_measure_eventually_of_tendsto_lem_4 hm hf h0) h2 hf).1

theorem exp_eq_of_tendsto_lem {Y : convexMeasureDef_416} (hY : R.ConvexMeasurePermNs Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.Below Y fun i => Real.exp (f i) / R.J i := by
  refine (hY (s / 2) (by positivity)).mono' (Eventually.of_forall fun i => measureReal_nonneg) ?_
  filter_upwards [convex_measure_eventually_of_tendsto_lem_4 (ConvexMeasureNs1276.tendsto_log_eq_lem_34 (s / 2) 1) hf (by linarith),
    tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  have hle : Real.exp (s / 2 * R.J i) ≤ Real.exp (f i) / R.J i := calc
    _ = Real.exp (s / 2 * R.J i + Real.log (R.J i)) / R.J i := by
      rw [Real.exp_add, Real.exp_log matrix_eq_zero_lem_168, mul_div_cancel_right₀ _ matrix_eq_zero_lem_168.ne']
    _ ≤ _ := by gcongr; linarith
  exact measureReal_mono fun ω hω => lt_of_le_of_lt hle hω

theorem convex_measure_prop_lem_1226 {Z Y : convexMeasureDef_416} {z} (IsConvexMeasureExistsPred82 : R.ConvexMeasureNs40 Z z) (hz : 0 < R.matrix_linear_le_lem_4 z)
    (hY : ∀ i, Loc (Y i))
    (hi : R.ConvexMeasureNs178 fun i => absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (Z i ω, Y i ω)) ((CoreArithmeticInjNs2.map (Z i)).prod (CoreArithmeticInjNs2.map (Y i))))
    (hb : R.ConvexMeasurePermNs Y) : R.ConvexMeasureNs40 (Z + Y) z := by
  have hs : R.ConvexMeasureNs764 z := IsConvexMeasureExistsPred82.2.1 ()
  have hn : R.ConvexMeasureNs492 Z fun _ : Unit => Y := by
    refine hi.mono (fun i => convex_measure_le_lem_3812 _ _) fun i => ?_
    have mZ := measurable_eq_lem_70 (IsConvexMeasureExistsPred82.1 () i)
    have sumDef_106 := measurable_eq_lem_70 (hY i)
    have polynomial_rings_eq_of_matrix_lem_166 : Measurable fun y : ℤ => fun _ : Unit => y := by fun_prop
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × ℤ)
    have := MeasurableSingletonClass.toDiscreteMeasurableSpace (α := ℤ × (Unit → ℤ))
    convert discr_measurable_le_lem _ _ (Prod.map id fun y : ℤ => fun _ : Unit => y) using 2
    · rw [Measure.map_map (measurable_id.prodMap polynomial_rings_eq_of_matrix_lem_166) (mZ.prodMk sumDef_106)]; rfl
    · rw [← Measure.map_prod_map _ _ measurable_id polynomial_rings_eq_of_matrix_lem_166, Measure.map_id, Measure.map_map polynomial_rings_eq_of_matrix_lem_166 sumDef_106]; rfl
    all_goals infer_instance
  exact (convex_measure_eq_of_exp_lem_10 IsConvexMeasureExistsPred82 (fun _ => hY) hn (fun _ v => v ())
    ⟨1, by simpa using exp_eq_of_tendsto_lem hb hs.tendsto_prop_of_matrix_lem hz⟩).1

theorem convex_measure_exists_lem_48 {s : ℝ} (hs : 0 < s) : ∃ u, (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R ∧ (CoreArithmeticNs226.inf u).depth R = s := by
  set u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ 1 < (u i : ℝ) ∧ s * R.J i ≤ Real.log (u i) ∧
      Real.log (u i) ≤ s * R.J i + Real.log 2 := by
    filter_upwards [tendsto_abs_eventually_lem_2.eventually_ge_atTop 1] with i hi
    have h1 : 1 < Real.exp (s * R.J i) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
    have hu : Real.exp (s * R.J i) ≤ u i := Nat.le_ceil _
    have hu' : (u i : ℝ) ≤ 2 * Real.exp (s * R.J i) := by
      linarith [Nat.ceil_lt_add_one (Real.exp_pos (s * R.J i)).le]
    refine ⟨hi, by linarith, (Real.le_log_iff_exp_le (by linarith)).2 hu, ?_⟩
    calc Real.log (u i) ≤ Real.log (2 * Real.exp (s * R.J i)) := Real.log_le_log (by linarith) hu'
      _ = _ := by rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  have mvpoly_poly_ideal_exists_lem_42 := (tendsto_const_nhds (x := s)).add
    ((tendsto_const_nhds (x := Real.log 2)).div_atTop (tendsto_abs_eventually_lem_2 (R := R)))
  rw [add_zero] at mvpoly_poly_ideal_exists_lem_42
  have ht : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds mvpoly_poly_ideal_exists_lem_42 ?_ ?_ <;>
      filter_upwards [hb] with i ⟨matrix_eq_zero_lem_168, _, h2, h3⟩
    · exact (le_div_iff₀ (by linarith)).2 h2
    · rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]; linarith
  have hd : (CoreArithmeticNs226.inf u).depth R = s := ConvexMeasureNs2052.artin_galois_eventually_lem_6 ht
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => (by rw [hd]; exact hs)⟩, hd⟩ <;>
    filter_upwards [hb] with i ⟨matrix_eq_zero_lem_168, h1, _, h3⟩
  · exact_mod_cast h1
  · simp only [IsAbelianHeightsLePred24, Int.cast_natCast, Nat.abs_cast]
    change (u i : ℝ) ≤ _
    rw [← Real.exp_log (by linarith : (0 : ℝ) < u i)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9])

noncomputable def IsConvexMeasureEqZeroPred14 (R : ConvexMeasureNs2052) (𝔭 : CoreArithmeticNs226) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : CoreArithmeticNs226} {z : ℕ → ℝ}

theorem tendsto_log_eq_lem_40 : IsConvexMeasureEqZeroPred14 R 𝔭 z 0 = z := by
  funext i; simp [IsConvexMeasureEqZeroPred14]

private theorem tendsto_log_eq_lem_14 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ)
    (𝓝 (𝔭.depth R)) := by
  have := h_step_hyp_14842.2.1.tendsto_log_le_lem_10.1.add ((ConvexMeasureNs1276.tendsto_log_eq_lem_26 (R := R)).const_mul k)
  rw [mul_zero, add_zero] at this
  exact this.congr fun i => by ring

theorem tendsto_eq_lem_120 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hz : R.ConvexMeasureNs764 z) (α : ℕ) :
    Tendsto (fun i => IsConvexMeasureEqZeroPred14 R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.matrix_linear_le_lem_4 z - α * 𝔭.depth R)) :=
  (hz.tendsto_prop_of_matrix_lem.sub ((tendsto_log_eq_lem_14 h_step_hyp_14842 5).const_mul (α : ℝ))).congr fun i => by simp only [IsConvexMeasureEqZeroPred14]; ring

variable {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)

theorem IsConvexMeasureLePred18 (hn : 0 < R.n) (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) (hd : 0 < 𝔭.depth R) (hz : R.ConvexMeasureNs764 z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.matrix_linear_le_lem_4 z) : W.toConvexMeasureNs1562.IsPrimePrimeEqPred 𝔭 Set.univ ρ (IsConvexMeasureEqZeroPred14 R 𝔭 z) := by
  have hle : ∀ α ≤ ρ, (α : ℝ) * 𝔭.depth R ≤ ρ * 𝔭.depth R := fun α hα => by gcongr
  have hsize : ∀ α ≤ ρ, R.ConvexMeasureNs764 (IsConvexMeasureEqZeroPred14 R 𝔭 z α) := fun α hα =>
    convex_measure_prop_of_tendsto_lem_4 (tendsto_eq_lem_120 h_step_hyp_14842 hz α) (by linarith [hle α hα])
      (by linarith [hz.tendsto_eventually_lem_36.2, mul_nonneg (Nat.cast_nonneg α) hd.le])
  have core_arithmetic_exists_lem_630 : ∀ α i, IsConvexMeasureEqZeroPred14 R 𝔭 z α i =
      IsConvexMeasureEqZeroPred14 R 𝔭 z (α + 1) i + (Real.log (𝔭.u i) + 5 * Real.log (R.J i)) :=
    fun α i => by simp only [IsConvexMeasureEqZeroPred14]; push_cast; ring
  refine ⟨fun α hα => ⟨trivial, hsize α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.convex_measure_prop_of_log_lem_34 hn h_step_hyp_14842 hd (hsize α hα.le) (hsize _ hα) ?_
      (Eventually.of_forall fun i => le_of_eq (by rw [core_arithmetic_exists_lem_630 α i, add_assoc]))
    refine (convex_measure_eventually_of_tendsto_lem_4 (tendsto_log_eq_lem_14 h_step_hyp_14842 1) (tendsto_eq_lem_120 h_step_hyp_14842 hz (α + 1)) ?_).mono
      fun i h => by linarith
    have := hle (α + 1) hα
    push_cast at this ⊢; linarith
  · filter_upwards [ConvexMeasureNs1276.abs_eventually_lem_52 h_step_hyp_14842, tendsto_abs_eventually_lem_2.eventually_ge_atTop 1, h_step_hyp_14842.1]
      with i hm matrix_eq_zero_lem_168 hu
    have hu0 : (0 : ℝ) < 𝔭.u i := by exact_mod_cast (by omega : 0 < 𝔭.u i)
    have h5 : Real.exp (5 * Real.log (R.J i)) = R.J i ^ 5 := by
      rw [show (5 : ℝ) * _ = ((5 : ℕ) : ℝ) * Real.log (R.J i) by norm_num, ← Real.log_pow,
        Real.exp_log (by positivity)]
    rw [core_arithmetic_exists_lem_630 α, Real.exp_add, Real.exp_add, Real.exp_log hu0, h5]
    have hm' : R.J i * 𝔭.sumDef_10 i ≤ R.J i ^ 5 * 𝔭.u i := calc
      R.J i * 𝔭.sumDef_10 i ≤ R.J i * 𝔭.u i := mul_le_mul_of_nonneg_left hm (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀ matrix_eq_zero_lem_168 (by norm_num)) hu0.le
    calc _ ≤ R.J i ^ 5 * 𝔭.u i * Real.exp (IsConvexMeasureEqZeroPred14 R 𝔭 z (α + 1) i) :=
          mul_le_mul_of_nonneg_right hm' (Real.exp_pos _).le
      _ = _ := by ring

end PlacedTensorLiouville.Heights.ConvexMeasureNs662
