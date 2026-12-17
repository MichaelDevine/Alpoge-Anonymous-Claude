module

public import Proofs.Measure.MeasureTendstoEventuallyMem
import Proofs.Measure.MeasureTendstoEventuallyLe
import Proofs.Topology.TendstoEventuallyNhds2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028
open aux_sym_10020 AuxStruct315 AuxNs6111

namespace AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.AuxNs4330}

theorem aux_le_lem_5904 (x : S.X) (β : ℝ) {ϱ : ℝ} (h_step_2350 : 0 < ϱ) : ∃ T, S.aux_sym_2464 T ∧
    (S.aux_sym_240 x).step (β + 2 * ϱ) ≤ S.aux_sym_205 T ∧ S.aux_sym_205 T ≤ (S.aux_sym_240 x).step (β - ϱ) ∧
    ∀ z, S.aux_decl_135.Top (P₀ R) z → S.aux_sym_5482 x z = S.D x →
      -(aux_sym_2804 z * √(val ((S.aux_sym_240 x).step (β - ϱ)) - val ((S.aux_sym_240 x).step (β + 2 * ϱ)))) ≤ S.AuxNs5395 z T := by
  lift ϱ to ℝ≥0 using h_step_2350.le
  obtain ⟨y, rep, least⟩ := S.aux_lem_9785 x
  obtain ⟨ρ, aux_sym_5829, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.aux_le_lem_2649 (tendsto_filter_lem_4 ha) (sub_le_self β h_step_2350.le)
  have low := rep.le_of_tendsto_nhds_lem_20 (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendsto_filter_lem_4 ha).add (tendsto_filter_lem_4 hk')) (by linarith)
  obtain ⟨aux_sym_8863, hm, aux_sym_10867⟩ := le_of_eventually_filter_lem_7 (k := k) (c := 2 * ϱ + 3) rep least a
    (S.aux_le_lem_6335.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' aux_sym_9131 using fun i => aux_le_lem_9738 (a i) (k i) (rep.1.fin i) (aux_sym_5829 i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := aux_le_lem_4170 hm.1 h_step_2350 word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (aux_sym_9131 i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.aux_sym_205 fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.aux_sym_205 fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have aux_sym_3679 := (dist_le_of_nnreal_lem_40 hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (aux_sym_5520 high) (aux_sym_5520 low))) h_step_2350.le)
  have aux_sym_10973 := (dist_le_lem_51 aux_sym_8863 _ z).trans (mul_le_mul_of_nonneg_right aux_sym_3679 dist_nonneg)
  rw [eq_of_nnreal_lem_366] at aux_sym_10973
  refine le_of_mul_le_mul_left ?_ h_step_2350
  rw [AuxNs5395]
  linarith [aux_sym_10867 z top e]

private theorem aux_sym_2464.aux_le_lem_10441 (h : S.aux_sym_2464 T) (top : S.aux_decl_135.Top (P₀ R) z) : S.AuxNs5395 z T ≤ 0 := by
  have le : S.aux_sym_5482 (S.aux_decl_224 T) z ≤ S.D (S.aux_decl_224 T) := top _
  rw [AuxNs5395]
  linarith [h.aux_le_lem_3458]

private theorem aux_sym_2464.aux_le_lem_6581 (h : S.aux_sym_2464 T) (z : S.X) : S.AuxNs5395 z T - aux_sym_2804 z ≤ S.aux_sym_92 T := by
  have one : dist (S.aux_decl_224 T) 0 ≤ 1 := by
    refine (aux_lem_21358.aux_sym_2804 _).ge.trans (h.aux_eq_lem_4374 ▸ (aux_sym_6440.aux_le_lem_2853 aux_eq_lem_954 _).trans ?_)
    exact (sq_le_one_iff₀ (aux_sym_6881 _)).1 ((aux_sym_6440.aux_eq_lem_10643 _).trans_le ((aux_sym_6440.aux_sym_630 _).trans_eq aux_eq_lem_954))
  have zero : S.aux_sym_5482 0 z = 0 := by simpa only [AuxNs4291.zero_smul', NNReal.coe_zero, zero_mul] using eq_of_nnreal_lem_366 0 0 z
  have aux_sym_10973 := (dist_le_lem_51 (S.aux_decl_224 T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [AuxNs5395]
  linarith

private theorem filter_lem_23 {T : ℕ → S.AuxNs4330} (tm : ∀ n, S.aux_sym_2464 (T n)) {s : S.aux_sym_2816}
    (lim : Tendsto (fun n => aux_decl_247 (S.aux_sym_205 (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.aux_sym_92 (T n)) :
    ∃ V, S.aux_sym_2464 V ∧ S.aux_sym_205 V = s ∧ ∀ δ, Tendsto (fun n => S.aux_sym_92 (T n)) atTop (𝓝 δ) → S.aux_sym_92 V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := aux_lem_28873 R.U R.hU (fun n i =>
      dist (S.aux_sym_92 (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      aux_decl_247 (T n i) (S.aux_sym_249 s i) ≤ aux_decl_247 (S.aux_sym_205 (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have aux_sym_3679 := S.aux_sym_7520.tendsto_nhds_lem_300 (T n) (S.aux_sym_249 s)
    rw [S.aux_eq_lem_12112] at aux_sym_3679
    exact ((Metric.tendsto_nhds.1 (tm n).tendsto_nhds_lem_82 _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (aux_sym_3679.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have h_step_49705 : S.aux_sym_2464 fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.aux_le_lem_6335, AuxNs2793.aux_le_lem_4201 R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, h_step_49705, ?_, fun δ hδ => tendsto_nhds_unique h_step_49705.tendsto_nhds_lem_82 ((hδ.comp top).congr_dist ?_)⟩
  · refine (aux_eq_lem_553 (tendsto_nhds_unique (S.aux_sym_7520.tendsto_nhds_lem_300 _ (S.aux_sym_249 s)) ?_)).trans (S.aux_eq_lem_12112 s)
    exact squeeze_zero' (.of_forall fun _ => aux_le_lem_7355 _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)

theorem aux_lem_2432 (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.aux_sym_240 x).step c)) β) {z₀ : S.X}
    (h₀ : S.aux_decl_135.Top (P₀ R) z₀) (e₀ : S.aux_sym_5482 x z₀ = S.D x) : ∃ T, S.aux_sym_205 T = (S.aux_sym_240 x).step β ∧
    ∀ z, S.aux_decl_135.Top (P₀ R) z → S.aux_sym_5482 x z = S.D x → S.AuxNs458 z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => aux_le_lem_5904 x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.aux_sym_240 x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.aux_sym_240 x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have aux_sym_3679 : ∀ n, aux_decl_247 (S.aux_sym_205 (T n)) ((S.aux_sym_240 x).step β) ≤ ε n := fun n =>
    sub_le_sub (aux_sym_5520 (sup_le (high n) ((S.aux_sym_240 x).anti (by linarith [pos n]))))
      (aux_sym_5520 (le_inf (low n) ((S.aux_sym_240 x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (aux_sym_6440.aux_sym_10201 _)).trans ((aux_sym_6440.aux_sym_630 _).trans_eq aux_eq_lem_954))
  obtain ⟨V, h_step_49705, cls, deg⟩ := filter_lem_23 tm (squeeze_zero (fun _ => aux_le_lem_7355 _ _) aux_sym_3679 hε)
    (C := 2 * aux_sym_2804 z₀) fun n => by
      linarith [(tm n).aux_le_lem_6581 z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ aux_sym_2804 z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨h_step_49705, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.AuxNs5395 z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (aux_sym_2804 z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).aux_le_lem_10441 top
  have aux_sym_5047 : Tendsto (fun n => S.aux_sym_5482 (S.aux_decl_224 (T n)) z) atTop (𝓝 (S.aux_sym_5482 (S.aux_decl_224 V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (aux_sym_2804 z)))
    have close : dist (S.aux_decl_224 (T n)) (S.aux_decl_224 V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).dist_le_lem_217 h_step_49705).trans (cls ▸ aux_sym_3679 n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ aux_sym_2804 z)
    exact abs_sub_le_iff.2 ⟨(dist_le_lem_51 _ _ z).trans this, (dist_le_lem_51 _ _ z).trans (dist_comm (S.aux_decl_224 V) _ ▸ this)⟩
  rw [AuxNs5395, deg _ (by simpa only [AuxNs5395, add_sub_cancel_right] using psi.sub aux_sym_5047), zero_sub, neg_add_cancel]

end AuxStruct10
end aux_sym_4249.AuxNs1028
