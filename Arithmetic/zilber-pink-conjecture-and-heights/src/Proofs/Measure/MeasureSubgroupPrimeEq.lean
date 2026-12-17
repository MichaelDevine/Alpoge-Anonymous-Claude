module
public import Proofs.Measure.MeasurableMeasureTendstoLe4
public import Proofs.Measure.MeasureCoprimeTendstoDefs2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2171
variable {R : AuxNs6363}

theorem aux_lem_25664 {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k : ι, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp (fun x => f x.1), Fintype.sum_sigma]
  simp

theorem aux_le_lem_2665 {t v : ℝ} (ht : 0 < t) (aux_sym_6589 : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  have hq : 0 < t / v := div_pos ht aux_sym_6589
  have h1 : 1 ≤ ⌈t / v⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hq).ne'
  refine ⟨⌈t / v⌉₊ - 1, ?_, ?_⟩ <;> push_cast [h1]
  · linarith [(lt_div_iff₀ aux_sym_6589).1 (show (⌈t / v⌉₊ : ℝ) - 1 < t / v by linarith [Nat.ceil_lt_add_one hq.le])]
  · linarith [(div_le_iff₀ aux_sym_6589).1 (Nat.le_ceil (t / v))]

theorem of_tendsto_nhds_lem_16 {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.AuxNs408 (aux_sym_2745 u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), AuxNs6363.tendsto_filter_lem_9.eventually_gt_atTop 0] with i hi aux_sym_5952
  rw [div_lt_iff₀ aux_sym_5952] at hi
  simpa [aux_sym_2745] using (Real.le_exp_log _).trans (Real.exp_le_exp.2 hi.le)

theorem eventually_filter_le_of_tendsto_lem_3 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hlt
  obtain h' | h' : u i = 0 ∨ u i = 1 := by omega
  all_goals simp [h'] at hi

theorem of_tendsto_nhds_lem_26 {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (aux_sym_360.fin u).AuxNs149 R :=
  ⟨eventually_filter_le_of_tendsto_lem_3 hw h, of_tendsto_nhds_lem_16 h, fun _ h' => nomatch h'⟩

theorem tendsto_nhds_mem_of_finset_lem {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  push_cast
  rw [Real.log_prod fun b _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (h0 b i).ne'), Finset.sum_div]
  simp [Real.log_pow, mul_div_assoc]

theorem of_eventually_filter_lem_6 {Q Q' : ℕ → ℕ} {Z Z' : auxDef_6683} (h : R.aux_decl_141 Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.aux_decl_141 Q' Z Z' := by
  refine AuxNs6363.AuxNs803.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd] with i hi
  exact measureReal_mono fun ω hω hc => hω (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 hi) hc)

theorem aux_lem_31902 (d : AuxNs2914.aux_sym_2482 R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set aux_sym_7646, AuxNs6363.AuxNs4920 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.aux_sym_7739 α = c b → R.aux_decl_141 (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  let Q : d.ι → ℕ → ℕ := fun k i => ∏ b with c b = k, u b i ^ r
  have h_step_8187 : ∀ k i, 1 ≤ Q k i := fun k i =>
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b i).ne')
  have h_step_37774 : ∀ k, Tendsto (fun i => Real.log (Q k i : ℕ) / R.J i) (R.U : Filter ℕ)
      (𝓝 (∑ b with c b = k, r * w)) := fun k => tendsto_nhds_mem_of_finset_lem _ h0 hu r
  have hunif : R.measureDef_13 d.Z fun α => Q (d.aux_sym_7739 α) :=
    d.aux_sym_4795 Q h_step_8187 fun k => ⟨of_tendsto_nhds_lem_16 (h_step_37774 k), (AuxNs6363.aux_eq_lem_283 (h_step_37774 k)).trans_lt (ht k)⟩
  have two : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ u b i ^ r) ∧
      Pairwise fun b b' => Nat.Coprime (u b i ^ r) (u b' i ^ r) := by
    filter_upwards [Filter.eventually_all.2 fun b => eventually_filter_le_of_tendsto_lem_3 hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' hbb' => (hcop i hbb').pow r r⟩
  exact AuxNs6363.eq_of_coprime_eventually_lem (fun α => ((d.aux_sym_662 (d.aux_sym_7739 α)).1 ⟨α, rfl⟩)) d.aux_sym_7739 c
    (fun b i => u b i ^ r) two hunif

theorem aux_lem_593 (W : AuxStruct239 R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (h_step_3053 : ∀ i, Ps i ⊆ R.aux_sym_3054 i)
    (h_step_52168 : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.aux_sym_8606 𝔖 P)
    (ok : (aux_sym_360.fin fun i => ∏ P ∈ Ps i, P).AuxNs149 R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, AuxStruct239.AuxStruct14 R 𝔖 (z α) ∧ 0 < R.aux_decl_53 (z α)) {Z : σ → auxDef_6683} (h : R.AuxNs212 Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup aux_sym_7646)
    (hG : ∀ g ∈ G, ∀ α, R.aux_decl_141 (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ auxDef_7463 R.n r * r * √W.aux_sym_619 := by
  set aux_sym_8188 : aux_sym_360 := .fin fun i => ∏ P ∈ Ps i, P
  set e := auxDef_7463 R.n r * r * √W.aux_sym_619
  set y : W.X := (r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2
  have sizes : ∀ α, ∃ z, R.AuxNs131 (Z α) z := fun α => ⟨_, h.aux_sym_10048 α⟩
  have prime : ∀ i, ∀ P ∈ Ps i, P.Prime := fun i P hP => (Finset.mem_filter.1 (h_step_3053 i hP)).2
  have move : ∀ g : G, dist (g • W.ν aux_sym_8188 y) (W.ν aux_sym_8188 y) ≤ e := by
    intro g
    have hg := g.2
    rw [Subgroup.smul_def, ← W.fld_1903 _ _ _ ok, W.nnreal_fld_8, W.aux_sym_9002 _ _ _ sizes]
    refine W.aux_sym_1373 Ps _ _ e prime ok fun P hP => ?_
    rw [dist_comm]
    refine W.dist_nnreal_le_of_eventually_lem (hP.mono fun i hi => h_step_3053 i hi) (h_step_52168 P hP) hσ hz h (h.smul g) hr
      fun α => of_eventually_filter_lem_6 (hG g hg α) ?_
    filter_upwards [hP] with i hi
    exact pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r
  have : IsIsometricSMul G (W.B aux_sym_8188) := ⟨fun g => isometry_smul (W.B aux_sym_8188) (g : aux_sym_7646)⟩
  obtain ⟨p, hfix, hp⟩ := aux_sym_4249.AuxNs355.aux_lem_31132 (G := G) (W.ν aux_sym_8188 y) e move
  exact ⟨p, fun g hg => hfix ⟨g, hg⟩, hp⟩

end aux_sym_4249.AuxNs1028.AuxNs2171
