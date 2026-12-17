module

public import Proofs.Measure.MeasureSubgroupPrime2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs2206
open AuxNs2171
variable {R : AuxNs6363} {σ : Type} [Fintype σ]

theorem dist_le_lem_264 (W : AuxStruct239 R) {Z : σ → auxDef_6683} (h : AuxStruct239.AuxStruct302 R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) →
      dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨1 + ∑ α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, ((min (j : ℕ) j' + 1) * W.κ : ℝ),
    fun a a' ha => ?_⟩
  nlinarith [sq_nonneg (dist (W.K Z a) (W.K Z a') - 1), (W.dist_sum_eq_lem_4 h a a').trans_le
    (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ =>
      mul_le_of_le_one_left (mul_nonneg (by positivity) W.fld_2002.le)
        (by nlinarith [abs_le.1 (ha (α, j)), abs_le.1 (ha (α, j'))]))]

omit [Fintype σ] in
theorem nnreal_le_lem_77 (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(nnrealDef_68 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • nnrealDef_68 o t) p| ≤ 1 := by
  simp only [nnrealDef_68, aux_sym_10420, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ r * t p.1)
    rw [abs_le]; constructor <;> linarith
  · simp

theorem aux_le_lem_5118 (W : AuxStruct239 R) {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z) (o : σ → Fin R.n)
    {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      AuxNs99 W Z z k (nnrealDef_68 o fun α => k α) (e * r) ∧
      dist (W.K Z (nnrealDef_68 o fun α => k α)) ((r : ℝ≥0) • W.K Z (nnrealDef_68 o t)) ≤ e * r := by
  have hF := AuxStruct239.AuxStruct302.aux_lem_28384 h
  obtain ⟨C, hC⟩ := dist_le_lem_264 W hF
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have ev : ∀ᶠ r : ℕ in atTop, (∀ α, 1 ≤ (r : ℝ) * t α) ∧ C ≤ e * r ∧ 0 < r := by
    refine (eventually_all.2 fun α => (hN.eventually_ge_atTop (1 / t α)).mono fun r hr => ?_).and
      (((hN.eventually_ge_atTop (C / e)).mono fun r hr => ?_).and (eventually_gt_atTop 0))
    · rwa [div_le_iff₀ (NNReal.coe_pos.2 (ht α))] at hr
    · rw [div_le_iff₀ he] at hr; linarith
  obtain ⟨r, hr, hr1, aux_sym_4352, hr0⟩ := ((W.eventually_filter_le_lem_9 (σ := σ) _ he).and ev).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr0, fun α => ⟨Nat.floor_pos.2 (hr1 α), hk α⟩,
    fun P Z₂ hP hG hc => hr o _ (fun α => (hk α).trans (by
      gcongr; exact Finset.single_le_sum (fun β _ => (t β).2) (Finset.mem_univ α))) hP hG
      (aux_lem_4165 z) h hc, ?_⟩
  rw [← W.eq_of_nnreal_lem_186 hF]
  exact (hC _ _ (nnreal_le_lem_77 o t r)).trans aux_sym_4352

theorem aux_lem_25526 {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c) {Z : σ → auxDef_6683} {z} (h : R.AuxNs212 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.aux_decl_53 (z α)) {e v : ℝ} (he : 0 < e)
    (aux_sym_6589 : 0 < v) :
    ∃ τ : W.toAuxStruct239.AuxNs3, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (aux_sym_2804 (W.K Z (nnrealDef_68 o t)) + 2 * e) ∧
      ∀ x, aux_sym_6129 x (W.K Z (nnrealDef_68 o t)) - (v * aux_sym_2804 (W.K Z (nnrealDef_68 o t)) + 2 * e) * aux_sym_2804 x ≤ τ.aux_sym_5421 x := by
  set ω := W.K Z (nnrealDef_68 o t)
  obtain ⟨r, k, hr0, hk, st, hd⟩ := aux_le_lem_5118 W.toAuxStruct239 h o (fun α => (ht α).1) he
  set m := ⌈1 / v - 1⌉₊
  have h1 : 1 - v ≤ m * v := by
    have := Nat.le_ceil (1 / v - 1); rw [sub_le_iff_le_add, div_le_iff₀ aux_sym_6589] at this; nlinarith
  have h2 : (m : ℝ) * v < 1 := by
    rcases le_or_gt (1 / v - 1) 0 with h0 | h0
    · simp [m, Nat.ceil_eq_zero.2 h0]
    · have := Nat.ceil_lt_add_one h0.le; rwa [sub_add_cancel, lt_div_iff₀ aux_sym_6589] at this
  have hr : (0 : ℝ) < r := Nat.cast_pos.2 hr0
  set w := v / r
  have hw : 0 < w := div_pos aux_sym_6589 hr
  have hwr : w * r = v := div_mul_cancel₀ _ hr.ne'
  obtain ⟨u, pt, aux_sym_7039, hcop, hsq, hfix, h_step_42453⟩ :=
    aux_lem_15662 W h st (fun α => (hk α).1) m hw fun α =>
    calc (m : ℝ) * (k α * w) ≤ m * (r * t α * w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hk α).2 hw.le) m.cast_nonneg
      _ = t α * (m * v) := by linear_combination (m * t α : ℝ) * hwr
      _ < t α * 1 := mul_lt_mul_of_pos_left h2 (NNReal.coe_pos.2 (ht α).1)
      _ ≤ _ := by rw [mul_one]; exact (ht α).2
  have aux_sym_3679 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ e * r + e * r := fun β =>
    (dist_triangle _ _ _).trans (add_le_add (h_step_42453 β) ((W.dist_fld_9 _ _ _ (aux_sym_7039 β).1).trans hd))
  refine ⟨⟨m, u, pt, fun β => (aux_sym_7039 β).1, fun β β' aux_sym_8036 => ?_, hsq, hfix, v * (aux_sym_2804 ω + 2 * e),
    fun β => ?_⟩, h2.le, rfl, fun x => ?_⟩
  · simp only [aux_sym_360.AuxNs5081]; exact Eventually.of_forall fun i => hcop i aux_sym_8036
  · rw [(aux_sym_7039 β).2]
    have hb := dist_le_of_nnreal_lem_41 W.toAuxStruct239 (aux_sym_7039 β).1 ω (r : ℝ≥0) (aux_sym_3679 β)
    push_cast at hb
    linear_combination mul_le_mul_of_nonneg_left hb hw.le + (aux_sym_2804 ω + 2 * e) * hwr
  have hb : ∀ β, w * (r * aux_sym_6129 x ω - aux_sym_2804 x * (e * r + e * r)) ≤
      (aux_sym_360.fin (u β)).depth R * W.aux_sym_5047 _ x (pt β) := fun β => by
    rw [(aux_sym_7039 β).2]
    have := le_of_dist_nnreal_lem_12 W.toAuxStruct239 (aux_sym_7039 β).1 x ω (r : ℝ≥0) (aux_sym_3679 β)
    push_cast at this
    exact mul_le_mul_of_nonneg_left this hw.le
  refine le_trans ?_ (Finset.sum_le_sum fun β _ => hb β)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hI := (le_abs_self _).trans (AuxNs4291.aux_le_lem_2748 x ω)
  have h0 : 0 ≤ aux_sym_2804 x := dist_nonneg
  have h3 : (0 : ℝ) ≤ 1 - m * v := by linarith
  linear_combination mul_le_mul_of_nonneg_left hI h3 + mul_le_mul_of_nonneg_right
    (by linarith : 1 - m * v ≤ v) (mul_nonneg h0 (dist_nonneg : 0 ≤ aux_sym_2804 ω)) +
    mul_nonneg h3 (mul_nonneg (mul_nonneg zero_le_two he.le) h0) -
    (m * (aux_sym_6129 x ω - 2 * e * aux_sym_2804 x)) * hwr

theorem aux_le_lem_5259 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h := (((continuous_id.mul continuous_const : Continuous fun v : ℝ => v * M).tendsto' 0 0
    (zero_mul M)).eventually (ge_mem_nhds hε)).and
    (((continuous_const.mul (Real.continuous_rpow_const (by norm_num)) :
      Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by norm_num)).eventually
        (ge_mem_nhds hε))
  obtain ⟨v, ⟨h1, h2⟩, aux_sym_6589⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  exact ⟨v, aux_sym_6589, h1, h2⟩

theorem aux_le_lem_4344 {m v : ℝ} (hm : 0 ≤ m) (aux_sym_6589 : 0 < v) (h : m * v ≤ 1) :
    m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  calc m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow hm aux_sym_6589.le, mul_assoc, ← Real.rpow_add aux_sym_6589]; norm_num
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one (by positivity) h (by norm_num))

end aux_sym_4249.AuxNs1028.AuxNs2206
