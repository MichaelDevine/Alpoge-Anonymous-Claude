module

public import Proofs.Measure.MeasureTendstoEventually11
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Topology.TendstoEventuallyNhds2
import Proofs.Measure.MeasureIntegrableIntegralLe26

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace aux_sym_4249.AuxNs1028.TendstoEventuallyNs4
open AuxNs2793
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' : S.auxDef_11078} {y y' : ℕ → S.A.M.F}

theorem le_of_tendsto_eventually_lem_7 (h : S.aux_sym_96 y x) (fin : ∀ i, S.A.AuxNs1526 (y' i)) {ρ : ℕ → ℕ} (aux_sym_5829 : ∀ i, aux_sym_10033.AuxNs2652 (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (aux_sym_3679 : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.aux_sym_96 y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).aux_sym_181 - (y' i).aux_sym_181) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (aux_sym_6440.dist_le_lem_339 (aux_sym_1852 S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (filter_of_tendsto_nhds_lem S aux_sym_3679))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, aux_lem_21404 S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.aux_sym_3481 (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.aux_sym_7570 y' := ⟨fin, ⟨ρ, aux_sym_5829, hρ⟩, mean, bound⟩
  exact ⟨h.aux_lem_546 adm aux_sym_3679,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 adm).1 (height ε hε)⟩

theorem aux_eq_lem_9916 (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendsto_nhds_lem_268 h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))

theorem tendsto_nhds_lem_56 (h : S.aux_sym_96 y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.AuxNs1071 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).aux_decl_133 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, aux_sym_5829⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [aux_sym_5829, range, (h.tendsto_nhds_lem_268 rep).eventually_lt_const close] with i hb hn hi
  have tail := aux_sym_6440.dist_le_of_nnreal_lem_60 (x := y i) (R := n i) (hb.aux_sym_224 hn).aux_sym_7862
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith

theorem le_of_eventually_filter_lem_4 (h : S.aux_sym_96 y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.AuxNs1071 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.aux_sym_96 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, aux_sym_10033.AuxNs2652 (y' i) (n i) := by
  obtain ⟨ρ, aux_sym_5829, -⟩ := h.1.range
  have aux_sym_10838 := fun i => aux_lem_25550 (aux_sym_5829 i) (n i)
  have main := le_of_tendsto_eventually_lem_7 h (fun i => (h.1.fin i).aux_decl_133 (n i)) aux_sym_10838 hn (tendsto_nhds_lem_56 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), aux_lem_21404 S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.le_of_nnreal_lem_203 (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, aux_sym_10838⟩

variable (S) in
theorem filter_lem_21 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.aux_sym_1290, aux_le_lem_4201 R] with i hi aux_sym_5952
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem aux_le_lem_8771 (hx : x ∈ S.AuxNs5212) (h : S.aux_sym_96 y x) :
    ∃ y', S.aux_sym_96 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, aux_sym_10033.AuxNs2652 (y' i) (S.lam i ^ 2) := by
  refine le_of_eventually_filter_lem_4 h (filter_lem_21 S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((aux_sym_9372 S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem le_of_dist_lem_26 (h : S.aux_sym_96 y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.AuxNs5212, ∃ y', S.aux_sym_96 y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.aux_sym_96 y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.AuxNs1526 (w i) ∧ aux_sym_10033.AuxNs2652 (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', aux_sym_939, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, aux_sym_2317, le, aux_sym_5829⟩ := aux_le_lem_8771 aux_sym_939 rep
    exact ⟨w, fun i => ⟨aux_sym_2317.1.fin i, aux_sym_5829 i⟩, ((h.tendsto_nhds_lem_268 aux_sym_2317).eventually_lt_const close).and
      ((AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 aux_sym_2317.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := aux_lem_28873 R.U R.hU _ small
  have aux_sym_597 : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, le_of_tendsto_eventually_lem_7 h (fun i => (good _ i).1) (fun i => (good _ i).2) (filter_lem_21 S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) aux_sym_597)
    fun ε hε => ?_⟩
  filter_upwards [diag, aux_sym_597.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]

variable (S) in
theorem of_nnreal_lem_98 (a : ℝ≥0) : LipschitzWith 1 (S.nnrealDef_37 a) :=
  (aux_sym_8508.aux_lem_12589 _ 1 (S.of_nnreal_lem_366 a) (S.of_nnreal_lem_143 a)).choose_spec.1

theorem eq_of_eventually_filter_lem_10 {a : ℝ≥0} (h : S.aux_sym_96 y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).aux_decl_133 (a * S.lam i) = y i) : S.nnrealDef_37 a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.aux_decl_133 a
  refine aux_eq_lem_9916 rep (h.aux_lem_546 rep.1 ?_)
  have bound := h.tendsto_nhds_lem_254.2.2.add (tendsto_nhds_of_eventually_lem_15 S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).aux_sym_2728).trans (by linarith)) (Nat.cast_nonneg _)

theorem eq_of_nnreal_lem_477 {a a' : ℝ≥0} (h : x ∈ S.AuxNs1071 a) (ha : a + 1 ≤ a') : S.nnrealDef_37 a' x = x := by
  obtain ⟨y, rep, aux_sym_5829⟩ := h
  refine eq_of_eventually_filter_lem_10 rep ?_
  filter_upwards [aux_sym_5829, aux_le_lem_6335 S] with i hi h₁
  refine aux_sym_6440.AuxNs381.aux_eq_lem_10710 (hi.aux_sym_7862.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end aux_sym_4249.AuxNs1028.TendstoEventuallyNs4
