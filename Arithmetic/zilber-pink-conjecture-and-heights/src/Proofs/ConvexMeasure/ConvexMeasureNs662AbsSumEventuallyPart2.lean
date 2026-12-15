module
public import Proofs.ConvexMeasure.HeightsCoreArithmeticLePart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs564Part2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs662
variable {R : ConvexMeasureNs2052}

theorem abs_sum_eventually_lem {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k : ι, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp (fun x => f x.1), Fintype.sum_sigma]
  simp

theorem convex_measure_le_lem_1102 {t v : ℝ} (ht : 0 < t) (core_arithmetic_eq_lem_15176 : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  have hq : 0 < t / v := div_pos ht core_arithmetic_eq_lem_15176
  have h1 : 1 ≤ ⌈t / v⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq).ne'
  refine ⟨⌈t / v⌉₊ - 1, ?_, ?_⟩ <;> push_cast [h1]
  · linarith [(lt_div_iff₀ core_arithmetic_eq_lem_15176).1 (show (⌈t / v⌉₊ : ℝ) - 1 < t / v by linarith [Nat.ceil_lt_add_one hq.le])]
  · linarith [(div_le_iff₀ core_arithmetic_eq_lem_15176).1 (Nat.le_ceil (t / v))]

theorem convex_measure_prop_of_tendsto_log_lem {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi matrix_eq_zero_lem_168
  rw [div_lt_iff₀ matrix_eq_zero_lem_168] at hi
  simpa [IsAbelianHeightsLePred24] using (Real.le_exp_log _).trans (Real.exp_le_exp.2 hi.le)

theorem convex_measure_eventually_of_tendsto_log_lem {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hlt
  obtain h' | h' : u i = 0 ∨ u i = 1 := by omega
  all_goals simp [h'] at hi

theorem convex_measure_prop_of_tendsto_log_lem_2 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (CoreArithmeticNs226.fin u).ConvexMeasureSitesNs2 R :=
  ⟨convex_measure_eventually_of_tendsto_log_lem hw h, convex_measure_prop_of_tendsto_log_lem h, fun _ h' => nomatch h'⟩

theorem tendsto_log_sum_mem_lem_2 {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  push_cast
  rw [Real.log_prod fun b _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (h0 b i).ne'), Finset.sum_div]
  simp [Real.log_pow, mul_div_assoc]

theorem convex_measure_prop_lem_368 {Q Q' : ℕ → ℕ} {Z Z' : convexMeasureDef_416} (h : R.IsAbsEqPred2 Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.IsAbsEqPred2 Q' Z Z' := by
  refine ConvexMeasureNs2052.ConvexMeasureNs178.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd] with i hi
  exact measureReal_mono fun ω hω hc => hω (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hi) hc)

theorem convex_measure_mem_of_tendsto_log_lem (d : ConvexMeasureNs908.SchemesCurvesNs262 R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set ProjectiveVarieties, ConvexMeasureNs2052.ConvexMeasureNs1580 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.core_arithmetic_eq_lem_17920 α = c b → R.IsAbsEqPred2 (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  let Q : d.ι → ℕ → ℕ := fun k i => ∏ b with c b = k, u b i ^ r
  have h_step_hyp_9322 : ∀ k i, 1 ≤ Q k i := fun k i =>
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b i).ne')
  have h_step_hyp_42784 : ∀ k, Tendsto (fun i => Real.log (Q k i : ℕ) / R.J i) (R.U : Filter ℕ)
      (𝓝 (∑ b with c b = k, r * w)) := fun k => tendsto_log_sum_mem_lem_2 _ h0 hu r
  have hunif : R.IsConvexMeasureEqPred190 d.Z fun α => Q (d.core_arithmetic_eq_lem_17920 α) :=
    d.deriv_norm_eventually_lem Q h_step_hyp_9322 fun k => ⟨convex_measure_prop_of_tendsto_log_lem (h_step_hyp_42784 k), (ConvexMeasureNs2052.artin_galois_eventually_lem_6 (h_step_hyp_42784 k)).trans_lt (ht k)⟩
  have two : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ u b i ^ r) ∧
      Pairwise fun b b' => Nat.Coprime (u b i ^ r) (u b' i ^ r) := by
    filter_upwards [Filter.eventually_all.2 fun b => convex_measure_eventually_of_tendsto_log_lem hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' hbb' => (hcop i hbb').pow r r⟩
  exact ConvexMeasureNs2052.convex_measure_mem_of_coprime_prod_lem (fun α => ((d.val_fld_160 (d.core_arithmetic_eq_lem_17920 α)).1 ⟨α, rfl⟩)) d.core_arithmetic_eq_lem_17920 c
    (fun b i => u b i ^ r) two hunif

theorem mvpoly_poly_ne_zero_lem_8 (W : ConvexMeasureNs1562 R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (h_le_hyp_860 : ∀ i, Ps i ⊆ R.coreArithmeticDef_804 i)
    (h_step_hyp_58940 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.CoreArithmeticNs3170 𝔖 P)
    (ok : (CoreArithmeticNs226.fin fun i => ∏ P ∈ Ps i, P).ConvexMeasureSitesNs2 R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, ConvexMeasureNs1562.TowerConstants R 𝔖 (z α) ∧ 0 < R.matrix_linear_le_lem_4 (z α)) {Z : σ → convexMeasureDef_416} (h : R.ConvexMeasureNs52 Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup ProjectiveVarieties)
    (hG : ∀ g ∈ G, ∀ α, R.IsAbsEqPred2 (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ convexMeasureDef_468 R.n r * r * √W.matrix_linear_ne_zero_lem_38 := by
  set CombinatoricsGraphNs812 : CoreArithmeticNs226 := .fin fun i => ∏ P ∈ Ps i, P
  set e := convexMeasureDef_468 R.n r * r * √W.matrix_linear_ne_zero_lem_38
  set y : W.X := (r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2
  have sizes : ∀ α, ∃ z, R.ConvexMeasureNs40 (Z α) z := fun α => ⟨_, h.core_arithmetic_prop_lem_3572 α⟩
  have prime : ∀ i, ∀ P ∈ Ps i, P.Prime := fun i P hP => (Finset.mem_filter.1 (h_le_hyp_860 i hP)).2
  have move : ∀ g : G, dist (g • W.ν CombinatoricsGraphNs812 y) (W.ν CombinatoricsGraphNs812 y) ≤ e := by
    intro g
    have hg := g.2
    rw [Subgroup.smul_def, ← W.prop_fld_1510 _ _ _ ok, W.prop_fld_2298, W.convex_measure_eq_lem_6206 _ _ _ sizes]
    refine W.prod_le_of_prime_lem Ps _ _ e prime ok fun P hP => ?_
    rw [dist_comm]
    refine W.convex_measure_le_of_card_lem_8 (hP.mono fun i hi => h_le_hyp_860 i hi) (h_step_hyp_58940 P hP) hσ hz h (h.smul g) hr
      fun α => convex_measure_prop_lem_368 (hG g hg α) ?_
    filter_upwards [hP] with i hi
    exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r
  have : IsIsometricSMul G (W.B CombinatoricsGraphNs812) := ⟨fun g => isometry_smul (W.B CombinatoricsGraphNs812) (g : ProjectiveVarieties)⟩
  obtain ⟨p, hfix, hp⟩ := PlacedTensorLiouville.CoreArithmeticNs176.convex_measure_exists_lem_512 (G := G) (W.ν CombinatoricsGraphNs812 y) e move
  exact ⟨p, fun g hg => hfix ⟨g, hg⟩, hp⟩

end PlacedTensorLiouville.Heights.ConvexMeasureNs662
