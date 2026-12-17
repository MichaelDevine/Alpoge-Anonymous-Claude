module

public import Proofs.Measure.MeasureFilterDist35
import Proofs.Measure.MeasureFilterDistLe14
import Proofs.Topology.TendstoEventuallyNhds20

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs6111
open aux_sym_10020 aux_sym_6440 AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def eventuallyFilterDistDef (S : AuxStruct10 R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.AuxNs381 (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem aux_lem_30967 (h : S.aux_sym_96 y x.1) : eventuallyFilterDistDef S y := by
  intro ε hε
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', h', aux_sym_9320⟩ := Set.mem_iUnion.1 hx'
  have hlim := (AuxStruct10.aux_sym_96.tendsto_nhds_lem_268 h h').eventually (gt_mem_nhds hd)
  refine ⟨a + 1, ?_⟩
  filter_upwards [hlim, aux_sym_9320, AuxNs2793.aux_le_lem_6335 S] with i hi hl h1
  refine ⟨y' i, hl.aux_sym_7862.mono ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ a * S.lam i by positivity)
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by linarith)] at hi
    exact hi.le

theorem aux_lem_28258 (h : S.aux_sym_7570 y) (ht : eventuallyFilterDistDef S y) : ∃ x : S.X, S.aux_sym_96 y x.1 := by
  obtain ⟨c, hc⟩ := ht 1 one_pos
  obtain ⟨x, hx⟩ := AuxStruct10.aux_sym_7570.aux_lem_93 h ⟨(c : ℝ) + 1, by
    filter_upwards [hc] with i ⟨v, aux_sym_6589, hd⟩
    have e : aux_sym_10020.aux_sym_2804 (y i) ≤ dist (y i) v + aux_sym_10020.aux_sym_2804 v := dist_triangle _ _ _
    have := aux_sym_6589.aux_sym_9458 (by positivity) (AuxNs2793.aux_sym_1852 S.A).le
    nlinarith⟩
  refine ⟨(⟨x, AuxStruct10.aux_sym_96.aux_sym_939 hx fun ε hε => ?_⟩ : S.AuxNs5212), hx⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (by positivity)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with i ⟨v, aux_sym_6589, hd⟩
  have := dist_le_of_nnreal_lem_63 (r := c * (S.lam i : ℝ≥0)) (by push_cast; exact aux_sym_6589) (y i)
  linarith

theorem aux_eq_lem_13579 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y x'.1) : x = x' := by
  obtain ⟨-, p, hp⟩ := h
  obtain ⟨-, p', hp'⟩ := h'
  exact Subtype.ext (hp.trans hp'.symm)

theorem tendsto_nhds_of_nnreal_lem_9 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).aux_sym_2728 (t • (y' i).aux_sym_2728) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := by
  obtain ⟨z, hz, -, hd, -⟩ := h'.smul t
  have e₀ : Tendsto (fun i => dist (y i) (z i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := h.tendsto_nhds_lem_268 hz
  have e₃ : Tendsto (fun i => (2 : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (c := 2) (Eventually.of_forall fun _ => by norm_num)
  have e : Tendsto (fun i => (dist (y i) (y i).aux_sym_2728 + t * dist (y' i) (y' i).aux_sym_2728 + 2) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    have := (h.tendsto_nhds_lem_254.2.2.add (h'.tendsto_nhds_lem_254.2.2.const_mul (t : ℝ))).add e₃
    simp only [mul_zero, add_zero] at this
    refine this.congr fun i => ?_
    ring
  have key : ∀ i, |dist (y i).aux_sym_2728 (t • (y' i).aux_sym_2728) - dist (y i) (z i)| ≤
      dist (y i) (y i).aux_sym_2728 + t * dist (y' i) (y' i).aux_sym_2728 + 2 := fun i => by
    have h₁ := dist_dist_dist_le (y i).aux_sym_2728 (t • (y' i).aux_sym_2728) (y i) (z i)
    have h₂ := dist_triangle (t • (y' i).aux_sym_2728) (t • y' i) (z i)
    rw [aux_sym_10020.aux_sym_9889, dist_comm (y' i).aux_sym_2728] at h₂
    rw [Real.dist_eq] at h₁
    linarith [hd i, dist_comm (y i).aux_sym_2728 (y i), dist_comm (y' i).aux_sym_2728 (y' i),
      dist_comm (t • y' i) (z i)]
  have d : Tendsto (fun i => (dist (y i).aux_sym_2728 (t • (y' i).aux_sym_2728) - dist (y i) (z i)) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) e
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key i) (Nat.cast_nonneg _)
  simpa [sub_div] using e₀.add d

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem filter_of_eventually_lem_2 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound (c : ℝ) (hk.mono fun i hi => ?_)).trans
    (AuxNs2793.filter_lem_14 S)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  exact hi

private theorem filter_lem (h : S.aux_sym_7570 y) (fin : ∀ i, S.A.AuxNs1526 (y' i))
    (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  refine (Asymptotics.isBigO_of_le _ fun i => ?_).trans h.height
  rw [Real.norm_of_nonneg (S.d.aux_sym_3481 (fin i)), Real.norm_of_nonneg (S.d.aux_sym_3481 (h.fin i))]
  exact le i

private theorem filter_lem_4 (y : ℕ → S.A.M.F) :
    (fun i => (auxDef_11272 (a i) (k i) (y i)).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine AuxNs2793.filter_of_tendsto_nhds_lem S (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (c := 1)
    (Eventually.of_forall fun i => ?_))
  exact aux_le_lem_8533 _ _ _ (AuxNs2793.aux_sym_1852 S.A)

theorem exists_of_eventually_filter_lem_5 (h : S.aux_sym_7570 y)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ aux_sym_8863 : S.X, S.aux_sym_96 (fun i => auxDef_11272 (a i) (k i) (y i)) aux_sym_8863.1 := by
  have hm := AuxNs2793.aux_sym_1852 S.A
  obtain ⟨ρ, hρ, -⟩ := h.range
  have fin := fun i => aux_lem_22804 (S := S) (a i) (k i) (h.fin i)
  refine aux_lem_28258 ⟨fin, ⟨fun i => 2 * k i + 1, fun i => aux_lem_26326 _ _ hm (hρ i),
    filter_of_eventually_lem_2 hk⟩, filter_lem_4 y, filter_lem h fin fun i => ?_⟩ fun ε hε => ?_
  · have := aux_eq_lem_10716 (S := S) (a i) (k i) (hρ i)
    have := S.d.aux_sym_3481 (aux_lem_32300 (S := S) (a i) (k i) (h.fin i))
    linarith
  · refine ⟨c, hk.mono fun i hi => ⟨auxDef_11272 (a i) (k i) (y i),
      (aux_lem_8888 (a i) (k i) (y i) hm).mono ?_, ?_⟩⟩
    · push_cast at hi ⊢
      linarith
    · rw [dist_self]
      exact mul_nonneg hε.le (by positivity)

theorem exists_of_eventually_filter_lem_6 (h : S.aux_sym_96 y x.1)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ aux_sym_9032 : S.X, S.aux_sym_96 (fun i => auxDef_11027 (a i) (k i) (y i)) aux_sym_9032.1 := by
  have hm := AuxNs2793.aux_sym_1852 S.A
  obtain ⟨ρ, hρ, h_step_49239⟩ := h.1.range
  have fin := fun i => aux_lem_32300 (S := S) (a i) (k i) (h.1.fin i)
  refine aux_lem_28258 ⟨fin, ⟨fun i => ρ i + (2 * k i + 1), fun i => aux_lem_25260 _ _ hm (hρ i),
    (h_step_49239.add (filter_of_eventually_lem_2 hk)).congr_left fun i => by push_cast; ring⟩,
    (h.1.mean.sub (filter_lem_4 (a := a) (k := k) y)).congr_left fun i => ?_,
    filter_lem h.1 fin fun i => ?_⟩
    fun ε hε => ?_
  · have := aux_eq_lem_2289 (auxDef_11027 (a i) (k i) (y i)) (auxDef_11272 (a i) (k i) (y i))
    rw [aux_eq_lem_1355] at this
    linarith
  · have := aux_eq_lem_10716 (S := S) (a i) (k i) (hρ i)
    have := S.d.aux_sym_3481 (aux_lem_22804 (S := S) (a i) (k i) (h.1.fin i))
    linarith
  · obtain ⟨c', hc'⟩ := aux_lem_30967 h ε hε
    refine ⟨c' + c, (hc'.and hk).mono fun i ⟨⟨v, aux_sym_6589, hd⟩, hi⟩ => ?_⟩
    obtain ⟨w, hw, h_step_40688⟩ := dist_le_lem_111 (a i) (k i) (y i) hm aux_sym_6589
    refine ⟨w, hw.mono ?_, h_step_40688.trans hd⟩
    push_cast at hi ⊢
    linarith

theorem le_of_eventually_filter_lem_7 (h : S.aux_sym_96 y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ aux_sym_8863 : S.X, S.aux_sym_96 (fun i => auxDef_11272 (a i) (k i) (y i)) aux_sym_8863.1 ∧
      ∀ z, S.aux_decl_135.Top (P₀ R) z → S.aux_sym_5482 x z = S.D x →
      S.ht (fun i => auxDef_11272 (a i) (k i) (y i)) ≤ S.aux_sym_5482 aux_sym_8863 z := by
  obtain ⟨aux_sym_8863, hm⟩ := exists_of_eventually_filter_lem_5 (a := a) h.1 hk
  obtain ⟨aux_sym_9032, hr⟩ := exists_of_eventually_filter_lem_6 (a := a) h hk
  have hc : ∀ᶠ i in (R.U : Filter ℕ), auxDef_7304 (auxDef_11027 (a i) (k i) (y i)) (auxDef_11272 (a i) (k i) (y i)) :=
    Eventually.of_forall fun i => aux_lem_26994 _ _ _
  have aux_sym_903 : (fun i => auxDef_11027 (a i) (k i) (y i) ⊞₂ auxDef_11272 (a i) (k i) (y i)) = y :=
    funext fun i => aux_eq_lem_1355 _ _ _
  have hx : AuxNs4291.box aux_sym_9032 aux_sym_8863 = x := by
    have hs := (hr.box hm).1
    rw [aux_sym_903] at hs
    exact aux_eq_lem_13579 hs h
  refine ⟨aux_sym_8863, hm, fun z hz hb => ?_⟩
  have h_step_43670 := hr.eq_of_eventually_filter_lem_5 hm hc
  rw [aux_sym_903] at h_step_43670
  have h_step_2239 := hr.eq_of_eventually_filter_lem_2 hm hc z
  rw [hx] at h_step_2239
  have h₁ : S.aux_sym_5482 aux_sym_9032 z ≤ S.D aux_sym_9032 := hz aux_sym_9032
  have h₂ := S.aux_le_lem_6301 hr
  linarith

end aux_sym_4249.AuxNs1028.AuxNs6111
