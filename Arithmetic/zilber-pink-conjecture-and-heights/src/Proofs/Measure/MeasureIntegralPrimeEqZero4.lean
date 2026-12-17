module
public import Proofs.ZMod.ZmodPrimeNnrealLe10
public import Proofs.Finset.LogFinsetCardLe27
import Proofs.Measure.MeasurableMeasureIntegralEq46

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_177)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxStruct177
open _root_.aux_sym_4249
open _root_.aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256 hiding aux_sym_177
open _root_.aux_sym_4249.aux_sym_1256 hiding aux_sym_177
open AuxNs1028.AuxNs5013

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance aux_lem_2555 : IsFiniteMeasure (measureEnnrealDef p) := by
  refine isFiniteMeasure_withDensity
    (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  exact setLIntegral_mono' measurableSet_Ico fun μ hμ =>
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)

theorem aux_eq_zero_lem_885 : measureEnnrealDef p (Set.Ico 1 (p : ℝ))ᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ico)

theorem aux_lem_521 {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂measureEnnrealDef p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (hs.ae_notMem _))

theorem aux_lt_lem_1026 (hη : 0 < η) (hl : 0 < l) : lo η l < aux_sym_231 η l := by
  unfold lo aux_sym_231; nlinarith

theorem aux_le_lem_2088 (hη : 0 < η) (hl : 0 < l) (h : aux_sym_3054 η l ⊆ Set.Ioo 1 (p : ℝ)) :
    1 ≤ lo η l ∧ aux_sym_231 η l ≤ p :=
  (Set.Ioo_subset_Ioo_iff (aux_lt_lem_1026 hη hl)).1 h

theorem aux_lem_27333 (hp : 7 ≤ p) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) (_hl : 0 < l)
    (h : 1 ≤ lo η l ∧ aux_sym_231 η l ≤ p) : aux_sym_5591 p η l where
  aux_sym_9678 := hp
  aux_sym_5940 := hη
  aux_sym_2271 := aux_sym_600
  aux_sym_1758 := h.1
  hip := h.2

theorem sum_eq_of_nnreal_finset_lem_11 {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l')
    (c : ℝ → ℝ≥0) (hl : l ∈ Λ) (hμ : μ ∈ aux_sym_3054 η l) : (∑ l ∈ Λ, c l • aux_sym_6937 η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl]
  · simp [aux_sym_6937, hμ]
  intro l' hl' ne
  have out : μ ∉ aux_sym_3054 η l' := fun h => by
    rcases ne.lt_or_gt with lt | lt
    · linarith [hd l' hl' l hl lt, hμ.1, h.2]
    · linarith [hd l hl l' hl' lt, hμ.2, h.1]
  simp [aux_sym_6937, out]

theorem sum_eq_zero_of_nnreal_finset_lem_2 {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ aux_sym_3054 η l) :
    (∑ l ∈ Λ, c l • aux_sym_6937 η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [aux_sym_6937, hμ l hl]

def aux_sym_373 (p : ℕ) (η : ℝ) : ℕ := ⌈p / (aux_sym_177 η - 1)⌉₊
open Classical in
def aux_decl_89 (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (aux_sym_373 p η)).image (aux_decl_415 1 η 1)).filter fun l => aux_sym_3054 η l ⊆ U
def aux_sym_302 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 :=
  ∑ l ∈ aux_decl_89 p U η, g (lo η l) • aux_sym_6937 η l

open Classical in
theorem aux_subset_lem_214 (hl : l ∈ aux_decl_89 p U η) : aux_sym_3054 η l ⊆ U := (Finset.mem_filter.1 hl).2

open Classical in
theorem aux_lem_30106 (hl : l ∈ aux_decl_89 p U η) : ∃ k, aux_decl_415 1 η 1 k = l := by
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, hk⟩

theorem aux_eq_zero_lem_1790 (hμ : μ ∉ U) : aux_sym_302 p U η g μ = 0 :=
  sum_eq_zero_of_nnreal_finset_lem_2 (fun l => g (lo η l)) fun _ hl h => hμ (aux_subset_lem_214 hl h)

section AuxNs3783
variable (hη : 0 < η) (aux_sym_600 : η < 1 / 4)
include hη aux_sym_600

theorem aux_lt_lem_862 (hl : l ∈ aux_decl_89 p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := aux_lem_30106 hl
  have := pow_pos (zero_lt_one.trans (aux_le_lem_4454 hη aux_sym_600).1) k
  exact div_pos (by linarith) (by linarith)

theorem aux_lem_20488 : ∀ l ∈ aux_decl_89 p U η, ∀ l' ∈ aux_decl_89 p U η, l < l' → aux_sym_231 η l ≤ lo η l' := by
  intro l hl l' hl' lt
  obtain ⟨k, rfl⟩ := aux_lem_30106 hl
  obtain ⟨k', rfl⟩ := aux_lem_30106 hl'
  rw [aux_eq_lem_15706, aux_eq_lem_13878 aux_sym_600]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (aux_le_lem_4454 hη aux_sym_600).1.le ?_) (by norm_num)
  exact (aux_lem_29983 (θ := 1) (by norm_num) hη aux_sym_600 one_pos).lt_iff_lt.1 lt

theorem aux_lem_32463 (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 1 (p : ℝ)) :
    AuxNs4970.AuxNs5211 p η (aux_decl_89 p U η) :=
  ⟨fun _ hl => aux_lem_27333 hp hη aux_sym_600 (aux_lt_lem_862 hη aux_sym_600 hl)
    (aux_le_lem_2088 hη (aux_lt_lem_862 hη aux_sym_600 hl) ((aux_subset_lem_214 hl).trans hU)), aux_lem_20488 hη aux_sym_600⟩

theorem aux_le_lem_1712 : (p : ℝ) ≤ aux_sym_177 η ^ aux_sym_373 p η := by
  have r := (aux_le_lem_4454 hη aux_sym_600).1
  have hn := (div_le_iff₀ (sub_pos.2 r)).1 (Nat.le_ceil ((p : ℝ) / (aux_sym_177 η - 1)))
  have hb := one_add_mul_le_pow (a := aux_sym_177 η - 1) (by linarith) (aux_sym_373 p η)
  rw [add_sub_cancel] at hb
  unfold aux_sym_373 at hb ⊢
  linarith

theorem dist_le_lem_316 (hμ : μ ∈ Set.Ioo 1 (p : ℝ)) (off : ∀ k : ℕ, μ ≠ aux_sym_177 η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ aux_sym_302 p U η g μ = g x := by
  obtain ⟨r1, r2, -⟩ := aux_le_lem_4454 hη aux_sym_600
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := exists_nat_pow_near (x := μ) hμ.1.le r1
  have below : aux_sym_177 η ^ k < μ := lt_of_le_of_ne aux_sym_6640 (off k).symm
  have len : 1 * 1 * aux_sym_177 η ^ (k + 1) - 1 * 1 * aux_sym_177 η ^ k ≤ η * μ := by
    rw [pow_succ]; nlinarith [pow_pos (zero_lt_one.trans r1) k]
  have mem : μ ∈ aux_sym_3054 η (aux_decl_415 1 η 1 k) := by
    rw [aux_sym_3054, aux_eq_lem_13878 aux_sym_600, aux_eq_lem_15706]; exact ⟨by linarith, by linarith⟩
  have sub : aux_sym_3054 η (aux_decl_415 1 η 1 k) ⊆ U := fun x hx => by
    rw [aux_sym_3054, aux_eq_lem_13878 aux_sym_600, aux_eq_lem_15706] at hx
    refine ball (Metric.mem_closedBall.2 ?_)
    rw [Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
  have aux_sym_3546 : k < aux_sym_373 p η := by
    by_contra h
    linarith [pow_le_pow_right₀ r1.le (not_lt.1 h), aux_le_lem_1712 hη aux_sym_600 (p := p), hμ.2,
      (p.cast_nonneg : (0 : ℝ) ≤ p)]
  refine ⟨lo η (aux_decl_415 1 η 1 k), ?_,
    sum_eq_of_nnreal_finset_lem_11 (aux_lem_20488 hη aux_sym_600) (fun l => g (lo η l)) ?_ mem⟩
  · rw [aux_eq_lem_13878 aux_sym_600, Real.dist_eq, abs_le]; constructor <;> linarith
  · classical exact Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_range.2 aux_sym_3546, rfl⟩, sub⟩

theorem aux_lem_13978 (hU : U ⊆ Set.Ioo 1 (p : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C)
    (μ : ℝ) : aux_sym_302 p U η g μ ≤ C := by
  by_cases h : ∃ l ∈ aux_decl_89 p U η, μ ∈ aux_sym_3054 η l
  · obtain ⟨l, hl, hμ⟩ := h
    have e := aux_le_lem_2088 hη (aux_lt_lem_862 hη aux_sym_600 hl) ((aux_subset_lem_214 hl).trans hU)
    have aux_sym_2211 := aux_lt_lem_1026 hη (aux_lt_lem_862 hη aux_sym_600 hl)
    exact (show aux_sym_302 p U η g μ = g (lo η l) from
      sum_eq_of_nnreal_finset_lem_11 (aux_lem_20488 hη aux_sym_600) _ hl hμ).trans_le (hC _ ⟨by linarith, by linarith⟩)
  · simp only [not_exists, not_and] at h
    exact (show aux_sym_302 p U η g μ = 0 from sum_eq_zero_of_nnreal_finset_lem_2 _ h).trans_le zero_le

end AuxNs3783

def aux_sym_5647 (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem aux_lt_lem_827 (n : ℕ) : 0 < aux_sym_5647 n := by unfold aux_sym_5647; positivity

theorem aux_lt_lem_547 (n : ℕ) : aux_sym_5647 n < 1 / 4 := by
  have : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  unfold aux_sym_5647; linarith

theorem tendsto_nhds_lem_175 : Tendsto aux_sym_5647 atTop (𝓝 0) := by
  show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) / 5) atTop (𝓝 0)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (5 : ℝ)

theorem tendsto_nhds_lem_114 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ aux_sym_177 (aux_sym_5647 n) ^ k) :
    Tendsto (fun n => aux_sym_302 p U (aux_sym_5647 n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμU : μ ∈ U
  swap
  · simp only [Set.indicator_of_notMem hμU, aux_eq_zero_lem_1790 hμU]; exact tendsto_const_nhds
  rw [Set.indicator_of_mem hμU, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU μ hμU
  obtain ⟨δ, hδ, h_step_32629⟩ := Metric.continuous_iff.1 hg μ ε hε
  have small : Tendsto (fun n => aux_sym_5647 n * μ) atTop (𝓝 0) := by
    simpa using tendsto_nhds_lem_175.mul_const μ
  filter_upwards [small.eventually (gt_mem_nhds (lt_min hδ hr))] with n hn
  obtain ⟨x, hx, he⟩ := dist_le_lem_316 (g := g) (aux_lt_lem_827 n) (aux_lt_lem_547 n) (hU' hμU) (off n)
    ((Metric.closedBall_subset_ball (hn.trans_le (min_le_right _ _))).trans hball)
  rw [he]; exact h_step_32629 x (hx.trans_lt (hn.trans_le (min_le_left _ _)))

variable [Fact p.Prime]
theorem aux_lem_29234 : aux_sym_5666 p (aux_sym_302 p U η g) :=
  Finset.sum_induction _ (aux_sym_5666 p) (fun _ _ h h' => h.add h') (aux_sym_5666.const 0)
    fun l _ => (aux_sym_9561 η l).smul _

theorem integral_tendsto_lem_3 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ)) (hg : Continuous g)
    (hg' : aux_sym_5666 p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - aux_sym_302 p U (aux_sym_5647 n) g μ : ℝ) ^ 2 ∂measureEnnrealDef p)
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have ha : ∀ μ, U.indicator g μ ≤ C := fun μ => Set.indicator_apply_le'
    (fun h => hC' μ ⟨by linarith [(hU' h).1], by linarith [(hU' h).1, (hU' h).2]⟩) fun _ => zero_le
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _, (0 : ℝ) ∂measureEnnrealDef p) by simp]
  refine tendsto_integral_of_dominated_convergence (fun _ => (C : ℝ) ^ 2) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun μ => ?_) ?_
  · exact (((hg.measurable.indicator hU.measurableSet).coe_nnreal_real.sub
      (aux_lem_29234 (p := p)).1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · have a := NNReal.coe_le_coe.2 (ha μ)
    have b := NNReal.coe_le_coe.2 (aux_lem_13978 (aux_lt_lem_827 n) (aux_lt_lem_547 n) hU' hC' μ)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [NNReal.coe_nonneg (U.indicator g μ)])
      (by linarith [NNReal.coe_nonneg (aux_sym_302 p U (aux_sym_5647 n) g μ)])
  · filter_upwards [aux_lem_521 (p := p)
      (Set.countable_range fun q : ℕ × ℕ => aux_sym_177 (aux_sym_5647 q.1) ^ q.2)] with μ hμ
    have t := NNReal.tendsto_coe.2 (tendsto_nhds_lem_114 hU hU' hg fun n k h => hμ ⟨(n, k), h.symm⟩)
    simpa using ((tendsto_const_nhds (x := ((U.indicator g μ : ℝ≥0) : ℝ))).sub t).pow 2

theorem aux_lem_32137 (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 1 (p : ℝ))
    (hg : Continuous g) (hg' : aux_sym_5666 p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ AuxNs4970.AuxNs5211 p η Λ ∧ (∀ l ∈ Λ, aux_sym_3054 η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • aux_sym_6937 η l) μ : ℝ) ^ 2 ∂measureEnnrealDef p < ε := by
  obtain ⟨n, h1, h2⟩ := ((tendsto_nhds_lem_175.eventually (gt_mem_nhds hε)).and
    ((integral_tendsto_lem_3 hU hU' hg hg').eventually (gt_mem_nhds hε))).exists
  exact ⟨aux_sym_5647 n, _, h1, aux_lem_32463 (aux_lt_lem_827 n) (aux_lt_lem_547 n) hp hU', fun _ => aux_subset_lem_214, h2⟩

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxStruct177
