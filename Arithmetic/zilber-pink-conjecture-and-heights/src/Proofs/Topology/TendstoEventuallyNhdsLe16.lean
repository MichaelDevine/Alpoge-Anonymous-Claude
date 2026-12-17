module
public import Proofs.Measure.MeasureTendstoEventually27
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Topology.TendstoEventuallyNhds20
import Proofs.Measure.MeasureTendstoNhdsLe7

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
  have mean : (fun i => (y' i).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    refine IsBigO.trans_isLittleO (.of_bound' (.of_forall fun i => ?_))
      (h.1.mean.abs_left.add (filter_of_tendsto_nhds_lem S aux_sym_3679))
    have h₁ := abs_sub_abs_le_abs_sub (y' i).aux_sym_181 (y i).aux_sym_181
    have h₂ := aux_sym_6440.dist_le_lem_339 (aux_sym_1852 S.A) (y i) (y' i)
    rw [abs_sub_comm] at h₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  have aux_sym_7269 : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, aux_lem_21404 S] with i hi hs
    rw [Real.norm_of_nonneg (S.d.aux_sym_3481 (fin i)), Real.norm_of_nonneg hs.le]
    exact (div_le_iff₀ hs).1 hi
  have adm : S.aux_sym_7570 y' := ⟨fin, ⟨ρ, aux_sym_5829, hρ⟩, mean, aux_sym_7269⟩
  exact ⟨h.aux_lem_546 adm aux_sym_3679, le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 adm).1 (height ε hε)⟩

theorem aux_eq_lem_9916 (h : S.aux_sym_96 y x) (h' : S.aux_sym_96 y x') : x = x' := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  rfl

theorem tendsto_nhds_lem_56 (h : S.aux_sym_96 y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.AuxNs1071 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).aux_decl_133 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le
    (div_nonneg dist_nonneg (Nat.cast_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨z, aux_sym_8374, hz⟩, close, hn⟩ := approx (ε / 3) (by positivity)
  filter_upwards [(h.tendsto_nhds_lem_268 aux_sym_8374).eventually (gt_mem_nhds close), hz, hn] with i h₁ h₂ h₃
  have w : (z i).AuxNs381 ((n i : ℝ≥0) : ℝ) :=
    h₂.aux_sym_7862.mono (by rw [NNReal.coe_natCast]; exact_mod_cast h₃)
  have two := aux_sym_6440.dist_le_of_nnreal_lem_60 (x := y i) w
  calc _ ≤ 2 * (dist (y i) (z i) / S.lam i) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right two (Nat.cast_nonneg _)
    _ < ε := by linarith

theorem le_of_eventually_filter_lem_4 (h : S.aux_sym_96 y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.AuxNs1071 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.aux_sym_96 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, aux_sym_10033.AuxNs2652 (y' i) (n i) := by
  obtain ⟨ρ, aux_sym_5829, -⟩ := h.1.range
  have fin := fun i => (h.1.fin i).aux_decl_133 (n i : ℝ≥0)
  have aux_sym_10838 := fun i => aux_lem_25550 (aux_sym_5829 i) (n i)
  have low : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ),
      S.d.D ((y i).aux_decl_133 (n i)) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ S.ht y + ε := fun ε hε => by
    filter_upwards [(AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 (S := S) h.1).1.eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε)), aux_lem_21404 S] with i hi hs
    exact (div_le_div_of_nonneg_right (S.d.le_of_nnreal_lem_203 (h.1.fin i) _) hs.le).trans hi
  obtain ⟨rep, le⟩ := le_of_tendsto_eventually_lem_7 h fin aux_sym_10838 hn (tendsto_nhds_lem_56 h approx) low
  exact ⟨_, rep, le, aux_sym_10838⟩

variable (S) in
theorem filter_lem_21 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.aux_sym_1290, aux_le_lem_4201 R] with i hi aux_sym_5952
  have e : (R.J i ^ (1 / 20 : ℝ)) ^ 2 = R.J i ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, Nat.cast_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← e]
  gcongr

theorem aux_le_lem_8771 (hx : x ∈ S.AuxNs5212) (h : S.aux_sym_96 y x) :
    ∃ y', S.aux_sym_96 y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, aux_sym_10033.AuxNs2652 (y' i) (S.lam i ^ 2) := by
  obtain ⟨-, aux_sym_446⟩ := hx
  refine le_of_eventually_filter_lem_4 h (n := fun i => S.lam i ^ 2) (filter_lem_21 S) fun ε hε => ?_
  obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 aux_sym_446 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  refine ⟨a, z, ha, close, ?_⟩
  filter_upwards [(aux_sym_9372 S).eventually_ge_atTop (a : ℝ)] with i hi
  refine Nat.ceil_le.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (S.lam i))]

private theorem aux_lem_28873 {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ i in (U : Filter ℕ), P k i) :
    ∃ κ : ℕ → ℕ, ∀ K, ∀ᶠ i in (U : Filter ℕ), K ≤ κ i ∧ P (κ i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun K => ∀ j ≤ K, P j i) i, fun K => ?_⟩
  have all : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ {j | j ≤ K}, P j i :=
    (Set.finite_le_nat K).eventually_all.2 fun j _ => hP j
  filter_upwards [all, hU (eventually_ge_atTop K)] with i hi h_step_15994
  exact ⟨Nat.le_findGreatest h_step_15994 hi, Nat.findGreatest_spec (P := fun K => ∀ j ≤ K, P j i) h_step_15994 hi _ le_rfl⟩

theorem le_of_dist_lem_26 (h : S.aux_sym_96 y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.AuxNs5212, ∃ y', S.aux_sym_96 y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.aux_sym_96 y' x ∧ S.ht y' ≤ c := by
  have ε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose x' aux_sym_939 y'' rep close low using fun k => approx _ (ε_pos k)
  choose z aux_sym_8374 hz aux_sym_5829 using fun k => aux_le_lem_8771 (aux_sym_939 k) (rep k)
  have good : ∀ k : ℕ, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z k i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
      S.d.D (z k i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k =>
    ((h.tendsto_nhds_lem_268 (aux_sym_8374 k)).eventually (gt_mem_nhds (close k))).and
      ((AuxStruct10.aux_sym_7570.tendsto_nhds_le_lem_24 (S := S) (aux_sym_8374 k).1).1.eventually (gt_mem_nhds ((hz k).trans_lt (low k))))
  obtain ⟨κ, hκ⟩ := aux_lem_28873 R.hU good
  have small : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z (κ i) i) / S.lam i < ε ∧
      S.d.D (z (κ i) i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + ε := fun ε hε => by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [hκ K] with i ⟨hi, h₁, h₂⟩
    have : 1 / ((κ i : ℝ) + 1) < ε := (Nat.one_div_le_one_div hi).trans_lt hK
    exact ⟨h₁.trans this, h₂.trans (by linarith)⟩
  exact ⟨_, le_of_tendsto_eventually_lem_7 h (fun i => (aux_sym_8374 (κ i)).1.fin i) (fun i => aux_sym_5829 (κ i) i) (filter_lem_21 S)
    (tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (div_nonneg dist_nonneg (Nat.cast_nonneg _)),
      fun a ha => (small a ha).mono fun i hi => hi.1⟩) fun ε hε => (small ε hε).mono fun i hi => hi.2.le⟩

variable (S) in
theorem of_nnreal_lem_98 (a : ℝ≥0) : LipschitzWith 1 (S.nnrealDef_37 a) :=
  (aux_sym_8508.aux_lem_12589 _ 1 (S.of_nnreal_lem_366 a) (S.of_nnreal_lem_143 a)).choose_spec.1

theorem eq_of_eventually_filter_lem_10 {a : ℝ≥0} (h : S.aux_sym_96 y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).aux_decl_133 (a * S.lam i) = y i) : S.nnrealDef_37 a x = x := by
  have centre := h.tendsto_nhds_lem_254.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  have bdd : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728 0 ≤ C := by
    refine ⟨C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩
    simpa [AuxNs2793.of_nnreal_lem_143, aux_sym_6440.aux_eq_zero_lem_1335] using (S.of_nnreal_lem_366 a i).dist_le_mul (y i) 0
  have e : S.nnrealDef_37 a (aux_sym_8508.mk ⟨y, ⟨C, hC⟩⟩) = aux_sym_8508.mk ⟨_, bdd⟩ :=
    (aux_sym_8508.aux_lem_12589 _ 1 (S.of_nnreal_lem_366 a) (S.of_nnreal_lem_143 a)).choose_spec.2 _ _ fun _ => rfl
  refine e.trans (aux_sym_8508.aux_lem_77.2 (centre.congr' ?_))
  filter_upwards [keep] with i hi
  show dist (y i) (y i).aux_sym_2728 / S.lam i = |1 / (S.lam i : ℝ)| * dist ((y i).aux_decl_133 (a * S.lam i)).aux_sym_2728 (y i)
  rw [hi, aux_eq_lem_4088, dist_comm]

theorem eq_of_nnreal_lem_477 {a a' : ℝ≥0} (h : x ∈ S.AuxNs1071 a) (ha : a + 1 ≤ a') : S.nnrealDef_37 a' x = x := by
  obtain ⟨y, rep, hy⟩ := h
  refine eq_of_eventually_filter_lem_10 rep ?_
  filter_upwards [hy, aux_le_lem_6335 S] with i hi hl
  refine (hi.aux_sym_7862.mono ?_).aux_eq_lem_10710
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₂ : (a : ℝ) + 1 ≤ a' := by exact_mod_cast ha
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (S.lam i))
  push_cast
  nlinarith

end aux_sym_4249.AuxNs1028.TendstoEventuallyNs4
