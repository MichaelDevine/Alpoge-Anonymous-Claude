module

public import Proofs.Measure.MeasureFilterDist8
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Topology.TendstoEventuallyNhds2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs1028.AuxNs6111
open aux_sym_10020 aux_sym_6440 AuxStruct10
variable {R : AuxNs6363} {S : AuxStruct10 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def eventuallyFilterDistDef (S : AuxStruct10 R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.AuxNs381 (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem aux_lem_30967 (h : S.aux_sym_96 y x.1) : eventuallyFilterDistDef S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.aux_eq_lem_7031.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.aux_le_lem_6335] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.aux_decl_920 y i).aux_decl_133 c, mul_comm (c : ℝ) _ ▸ (of_nnreal_lem_371 _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [aux_sym_10020.dist_eq_of_nnreal_lem, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem aux_lem_28258 (h : S.aux_sym_7570 y) (ht : eventuallyFilterDistDef S y) : ∃ x : S.X, S.aux_sym_96 y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.aux_sym_96 y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine aux_sym_7570.aux_lem_93 h ⟨1 + c, hc.mono fun i ⟨v, aux_sym_6589, aux_sym_3679⟩ => ?_⟩
    have short := aux_sym_6589.aux_sym_9458 (by positivity) (AuxNs2793.aux_sym_1852 S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add aux_sym_3679 short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.aux_sym_939 fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, aux_sym_6589, aux_sym_3679⟩ => (dist_le_of_nnreal_lem_63 aux_sym_6589 _).trans (by linarith)⟩

theorem aux_eq_lem_13579 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)

theorem tendsto_nhds_of_nnreal_lem_9 (h : S.aux_sym_96 y x.1) (h' : S.aux_sym_96 y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).aux_sym_2728 (t • (y' i).aux_sym_2728) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, aux_sym_3679, -⟩ := h'.smul t
  have err := (h.tendsto_nhds_lem_254.2.2.add (h'.tendsto_nhds_lem_254.2.2.const_mul (t : ℝ))).add
    (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendsto_nhds_lem_268 rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).aux_sym_2728), aux_sym_3679 i, aux_sym_10020.dist_eq_of_nnreal_lem t (y' i) (y' i).aux_sym_2728]

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem filter_of_eventually_lem_2 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (AuxNs2793.filter_lem_14 S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi

private theorem filter_lem (h : S.aux_sym_7570 y) (fin : ∀ i, S.A.AuxNs1526 (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.aux_sym_3481 (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height

private theorem filter_lem_4 (y : ℕ → S.A.M.F) :
    (fun i => (auxDef_11272 (a i) (k i) (y i)).aux_sym_181) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  AuxNs2793.filter_of_tendsto_nhds_lem S (AuxNs2793.tendsto_nhds_of_eventually_lem_15 S (.of_forall fun _ => aux_le_lem_8533 _ _ _ (AuxNs2793.aux_sym_1852 S.A)))

theorem exists_of_eventually_filter_lem_5 (h : S.aux_sym_7570 y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ aux_sym_8863 : S.X, S.aux_sym_96 (fun i => auxDef_11272 (a i) (k i) (y i)) aux_sym_8863.1 := by
  obtain ⟨ρ, aux_sym_5829, -⟩ := h.range
  have fin := fun i => aux_lem_22804 (a i) (k i) (h.fin i)
  refine aux_lem_28258 ⟨fin, ⟨_, fun i => aux_lem_26326 _ _ (AuxNs2793.aux_sym_1852 S.A) (aux_sym_5829 i), filter_of_eventually_lem_2 hk⟩,
    filter_lem_4 y, filter_lem h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (aux_lem_8888 _ (k i) _ (AuxNs2793.aux_sym_1852 S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [aux_eq_lem_10716 (a i) (k i) (aux_sym_5829 i), S.d.aux_sym_3481 (aux_lem_32300 (a i) (k i) (h.fin i))]

theorem exists_of_eventually_filter_lem_6 (h : S.aux_sym_96 y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ aux_sym_9032 : S.X, S.aux_sym_96 (fun i => auxDef_11027 (a i) (k i) (y i)) aux_sym_9032.1 := by
  obtain ⟨ρ, aux_sym_5829, hρ⟩ := h.1.range
  have fin := fun i => aux_lem_32300 (a i) (k i) (h.1.fin i)
  refine aux_lem_28258 ⟨fin, ⟨_, fun i => aux_lem_25260 _ _ (AuxNs2793.aux_sym_1852 S.A) (aux_sym_5829 i), ?_⟩, ?_,
    filter_lem h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (filter_of_eventually_lem_2 hk)
  · refine (h.1.mean.sub (filter_lem_4 (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← aux_eq_lem_2289, aux_eq_lem_1355]
  · linarith [aux_eq_lem_10716 (a i) (k i) (aux_sym_5829 i), S.d.aux_sym_3481 (aux_lem_22804 (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := aux_lem_30967 h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, aux_sym_6589, aux_sym_3679⟩ hi
    obtain ⟨w, hw, aux_sym_827⟩ := dist_le_lem_111 (a i) (k i) (y i) (AuxNs2793.aux_sym_1852 S.A) aux_sym_6589
    exact ⟨w, hw.mono (by push_cast; linarith), aux_sym_827.trans aux_sym_3679⟩

theorem le_of_eventually_filter_lem_7 (h : S.aux_sym_96 y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ aux_sym_8863 : S.X, S.aux_sym_96 (fun i => auxDef_11272 (a i) (k i) (y i)) aux_sym_8863.1 ∧ ∀ z, S.aux_decl_135.Top (P₀ R) z → S.aux_sym_5482 x z = S.D x →
      S.ht (fun i => auxDef_11272 (a i) (k i) (y i)) ≤ S.aux_sym_5482 aux_sym_8863 z := by
  obtain ⟨aux_sym_8863, hm⟩ := exists_of_eventually_filter_lem_5 (a := a) h.1 hk
  obtain ⟨aux_sym_9032, hr⟩ := exists_of_eventually_filter_lem_6 (a := a) h hk
  refine ⟨aux_sym_8863, hm, fun z top aux_sym_10867 => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), auxDef_7304 (auxDef_11027 (a i) (k i) (y i)) (auxDef_11272 (a i) (k i) (y i)) :=
    .of_forall fun i => aux_lem_26994 _ _ _
  have aux_sym_6661 := hr.eq_of_eventually_filter_lem_5 hm chain
  have sum := (hr.box hm).1
  simp only [aux_eq_lem_1355] at aux_sym_6661 sum
  obtain rfl : x = aux_sym_9032 ⊞ aux_sym_8863 := aux_eq_lem_13579 h sum
  have aux_sym_5108 : S.aux_sym_5482 aux_sym_9032 z ≤ S.D aux_sym_9032 := top aux_sym_9032
  linarith [hr.eq_of_eventually_filter_lem_2 hm chain z, S.aux_le_lem_6301 hr, show S.ht (fun i => y i) = S.ht y from rfl]

end aux_sym_4249.AuxNs1028.AuxNs6111
