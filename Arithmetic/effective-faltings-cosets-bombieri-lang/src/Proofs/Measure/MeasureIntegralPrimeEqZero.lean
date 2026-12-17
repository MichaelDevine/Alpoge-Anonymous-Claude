module
public import Proofs.ZMod.ZmodPrimeNnrealLe2
public import Proofs.Finset.LogFinsetCardLe11
import Proofs.Measure.MeasurableMeasureIntegralEq13

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxStruct177
open aux_sym_1256 hiding aux_sym_177
open AuxNs1028.AuxNs5013

variable {p : ℕ} {U : Set ℝ} {η l μ : ℝ} {g : ℝ → ℝ≥0}

instance aux_lem_2555 : IsFiniteMeasure (measureEnnrealDef p) := by
  refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (b := ∫⁻ _ in Set.Ico (1 : ℝ) p, 1) (by simp) ?_)
  refine setLIntegral_mono' measurableSet_Ico fun μ hμ => ?_
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
theorem aux_eq_zero_lem_885 : measureEnnrealDef p (Set.Ico 1 (p : ℝ))ᶜ = 0 := AuxNs6342.aux_eq_zero_lem_885
theorem aux_lem_521 {s : Set ℝ} (hs : s.Countable) : ∀ᵐ μ ∂measureEnnrealDef p, μ ∉ s :=
  (withDensity_absolutelyContinuous _ _).ae_le (hs.ae_notMem _)

theorem aux_lt_lem_1026 (hη : 0 < η) (hl : 0 < l) : lo η l < aux_sym_231 η l := by
  rw [lo, aux_sym_231]
  nlinarith
theorem aux_le_lem_2088 (hη : 0 < η) (hl : 0 < l) (h : aux_sym_3054 η l ⊆ Set.Ioo 2 (p / 2 : ℝ)) :
    2 ≤ lo η l ∧ aux_sym_231 η l ≤ p / 2 := (Set.Ioo_subset_Ioo_iff (aux_lt_lem_1026 hη hl)).1 h
theorem aux_lem_27333 (hp : 7 ≤ p) (hη : 0 < η) (aux_sym_600 : η < 1 / 4) (hl : 0 < l) (h : 2 ≤ lo η l ∧ aux_sym_231 η l ≤ p / 2) :
    aux_sym_5591 p η l := by
  rw [lo, aux_sym_231] at h
  exact ⟨hp, hη, aux_sym_600, by nlinarith [h.1], by nlinarith [h.2]⟩

theorem sum_eq_of_nnreal_finset_lem_11 {Λ : Finset ℝ} (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_231 η l ≤ lo η l') (c : ℝ → ℝ≥0)
    (hl : l ∈ Λ) (hμ : μ ∈ aux_sym_3054 η l) : (∑ l ∈ Λ, c l • aux_sym_6937 η l) μ = c l := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem l hl fun l' hl' e => by
    simp [aux_sym_6937, Set.indicator_of_notMem fun hμ' => e (AuxNs4970.aux_eq_lem_4621 hd hl' hl hμ' hμ)]]
  simp [aux_sym_6937, hμ]
theorem sum_eq_zero_of_nnreal_finset_lem_2 {Λ : Finset ℝ} (c : ℝ → ℝ≥0) (hμ : ∀ l ∈ Λ, μ ∉ aux_sym_3054 η l) :
    (∑ l ∈ Λ, c l • aux_sym_6937 η l) μ = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun l hl => by simp [aux_sym_6937, hμ l hl]

def aux_sym_373 (p : ℕ) (η : ℝ) : ℕ := ⌈p / (aux_sym_177 η - 1)⌉₊
open Classical in
def aux_decl_89 (p : ℕ) (U : Set ℝ) (η : ℝ) : Finset ℝ :=
  ((Finset.range (aux_sym_373 p η)).image (aux_decl_415 1 η 2)).filter fun l => aux_sym_3054 η l ⊆ U
def aux_sym_302 (p : ℕ) (U : Set ℝ) (η : ℝ) (g : ℝ → ℝ≥0) : ℝ → ℝ≥0 := ∑ l ∈ aux_decl_89 p U η, g (lo η l) • aux_sym_6937 η l

theorem aux_subset_lem_214 (hl : l ∈ aux_decl_89 p U η) : aux_sym_3054 η l ⊆ U := by
  classical exact (Finset.mem_filter.1 hl).2
theorem aux_lem_30106 (hl : l ∈ aux_decl_89 p U η) : ∃ k, aux_decl_415 1 η 2 k = l := by
  classical
  obtain ⟨k, -, e⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hl).1
  exact ⟨k, e⟩
theorem aux_eq_zero_lem_1790 (hμ : μ ∉ U) : aux_sym_302 p U η g μ = 0 :=
  sum_eq_zero_of_nnreal_finset_lem_2 _ fun _ hl h => hμ (aux_subset_lem_214 hl h)

section AuxNs3783
variable (hη : 0 < η) (aux_sym_600 : η < 1 / 4)
include hη aux_sym_600

theorem aux_lt_lem_862 (hl : l ∈ aux_decl_89 p U η) : 0 < l := by
  obtain ⟨k, rfl⟩ := aux_lem_30106 hl
  have := one_pos.trans (aux_le_lem_4454 hη aux_sym_600).1
  exact div_pos (by positivity) (by linarith)
theorem aux_lem_20488 : ∀ l ∈ aux_decl_89 p U η, ∀ l' ∈ aux_decl_89 p U η, l < l' → aux_sym_231 η l ≤ lo η l' := by
  intro l hl l' hl' h
  obtain ⟨k, rfl⟩ := aux_lem_30106 hl
  obtain ⟨k', rfl⟩ := aux_lem_30106 hl'
  rw [aux_eq_lem_15706, aux_eq_lem_13878 aux_sym_600]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (aux_le_lem_4454 hη aux_sym_600).1.le
    ((aux_lem_29983 (by norm_num) hη aux_sym_600 two_pos).lt_iff_lt.1 h)) (by norm_num)
theorem aux_lem_32463 (hp : 7 ≤ p) (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) : AuxNs4970.AuxNs5211 p η (aux_decl_89 p U η) :=
  ⟨fun _ hl => aux_lem_27333 hp hη aux_sym_600 (aux_lt_lem_862 hη aux_sym_600 hl)
    (aux_le_lem_2088 hη (aux_lt_lem_862 hη aux_sym_600 hl) ((aux_subset_lem_214 hl).trans hU)), aux_lem_20488 hη aux_sym_600⟩

theorem aux_le_lem_1712 : (p : ℝ) ≤ aux_sym_177 η ^ aux_sym_373 p η := by
  have r := (aux_le_lem_4454 hη aux_sym_600).1
  have many : p / (aux_sym_177 η - 1) ≤ aux_sym_373 p η := Nat.le_ceil _
  rw [div_le_iff₀ (by linarith)] at many
  linarith [one_add_mul_sub_le_pow (a := aux_sym_177 η) (by linarith) (aux_sym_373 p η)]

theorem dist_le_lem_316 (hμ : μ ∈ Set.Ioo 2 (p / 2 : ℝ)) (off : ∀ k : ℕ, μ ≠ 2 * aux_sym_177 η ^ k)
    (ball : Metric.closedBall μ (η * μ) ⊆ U) : ∃ x, dist x μ ≤ η * μ ∧ aux_sym_302 p U η g μ = g x := by
  classical
  obtain ⟨r₁, r₂, -⟩ := aux_le_lem_4454 hη aux_sym_600
  obtain ⟨k, low, high⟩ := exists_nat_pow_near (x := μ / 2) (by linarith [hμ.1]) r₁
  have pos : 0 < aux_sym_177 η ^ k := by positivity
  have h_step_37746 : lo η (aux_decl_415 1 η 2 k) = 2 * aux_sym_177 η ^ k := by rw [aux_eq_lem_13878 aux_sym_600, one_mul]
  have h_step_30203 : aux_sym_231 η (aux_decl_415 1 η 2 k) = 2 * aux_sym_177 η ^ (k + 1) := by rw [aux_eq_lem_15706, one_mul]
  have mem : μ ∈ aux_sym_3054 η (aux_decl_415 1 η 2 k) := by
    rw [aux_sym_3054, h_step_37746, h_step_30203]
    exact ⟨lt_of_le_of_ne (by linarith) (off k).symm, by linarith⟩
  have short : 2 * aux_sym_177 η ^ (k + 1) - 2 * aux_sym_177 η ^ k ≤ η * μ := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left r₂ pos.le, mul_le_mul_of_nonneg_left low hη.le]
  have lt : k < aux_sym_373 p η := by
    refine (pow_lt_pow_iff_right₀ r₁).1 (lt_of_lt_of_le ?_ (aux_le_lem_1712 hη aux_sym_600))
    linarith [hμ.1, hμ.2]
  have sub : aux_sym_3054 η (aux_decl_415 1 η 2 k) ⊆ U := fun x hx => ball (by
    rw [aux_sym_3054, h_step_37746, h_step_30203] at hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2])
  refine ⟨_, ?_, sum_eq_of_nnreal_finset_lem_11 (aux_lem_20488 hη aux_sym_600) _
    (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_range.2 lt), sub⟩) mem⟩
  rw [h_step_37746, Real.dist_eq, abs_le]
  constructor <;> nlinarith [hμ.1]

theorem aux_lem_13978 (hU : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) {C : ℝ≥0} (hC : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C) (μ : ℝ) :
    aux_sym_302 p U η g μ ≤ C := by
  by_cases hμ : ∃ l ∈ aux_decl_89 p U η, μ ∈ aux_sym_3054 η l
  · obtain ⟨l, hl, hμ⟩ := hμ
    obtain ⟨low, high⟩ := aux_le_lem_2088 hη (aux_lt_lem_862 hη aux_sym_600 hl) ((aux_subset_lem_214 hl).trans hU)
    refine (sum_eq_of_nnreal_finset_lem_11 (aux_lem_20488 hη aux_sym_600) _ hl hμ).trans_le (hC _ ⟨by linarith, ?_⟩)
    linarith [hμ.1, hμ.2]
  · exact (sum_eq_zero_of_nnreal_finset_lem_2 _ fun l hl h => hμ ⟨l, hl, h⟩).trans_le zero_le
end AuxNs3783

def aux_sym_5647 (n : ℕ) : ℝ := 1 / (n + 1) / 5
theorem aux_lt_lem_827 (n : ℕ) : 0 < aux_sym_5647 n := by unfold aux_sym_5647; positivity
theorem aux_lt_lem_547 (n : ℕ) : aux_sym_5647 n < 1 / 4 := by
  have : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  rw [aux_sym_5647]
  linarith
theorem tendsto_nhds_lem_175 : Tendsto aux_sym_5647 atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 5
  rwa [zero_div] at this

theorem tendsto_nhds_lem_114 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (off : ∀ n k : ℕ, μ ≠ 2 * aux_sym_177 (aux_sym_5647 n) ^ k) :
    Tendsto (fun n => aux_sym_302 p U (aux_sym_5647 n) g μ) atTop (𝓝 (U.indicator g μ)) := by
  by_cases hμ : μ ∈ U
  · rw [Set.indicator_of_mem hμ]
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hμ) (hg.continuousAt.preimage_mem_nhds hV))
    have small : Tendsto (fun n => aux_sym_5647 n * μ) atTop (𝓝 0) := by simpa using tendsto_nhds_lem_175.mul_const μ
    filter_upwards [small.eventually_le_const hr] with n hn
    obtain ⟨x, hx, e⟩ := dist_le_lem_316 (g := g) (aux_lt_lem_827 n) (aux_lt_lem_547 n) (hU' hμ) (off n)
      ((Metric.closedBall_subset_closedBall hn).trans (sub.trans Set.inter_subset_left))
    rw [Set.mem_preimage, e]
    exact (sub (hx.trans hn)).2
  · simp only [aux_eq_zero_lem_1790 hμ, Set.indicator_of_notMem hμ, tendsto_const_nhds]

variable [Fact p.Prime]
theorem aux_lem_29234 : aux_sym_5666 p (aux_sym_302 p U η g) := AuxNs4970.sum_mem_of_nnreal_finset_lem_2 fun l _ => (aux_sym_9561 η l).smul _

theorem integral_tendsto_lem_3 (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : aux_sym_5666 p g) :
    Tendsto (fun n => ∫ μ, ((U.indicator g μ : ℝ≥0) - aux_sym_302 p U (aux_sym_5647 n) g μ : ℝ) ^ 2 ∂measureEnnrealDef p) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hg'.2
  have hC' : ∀ x ∈ Set.Ico (1 : ℝ) p, g x ≤ C := fun x hx => hC ⟨x, hx, rfl⟩
  have lim := tendsto_integral_of_dominated_convergence (μ := measureEnnrealDef p) (f := fun _ => (0 : ℝ))
    (F := fun n μ => ((U.indicator g μ : ℝ≥0) - aux_sym_302 p U (aux_sym_5647 n) g μ : ℝ) ^ 2) (fun _ => (C : ℝ) ^ 2)
    (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
  · simpa using lim
  · exact (((hg'.1.indicator hU.measurableSet).coe_nnreal_real.sub
      aux_lem_29234.1.coe_nnreal_real).pow_const 2).aestronglyMeasurable
  · filter_upwards [mem_ae_iff.2 (aux_eq_zero_lem_885 (p := p))] with μ hμ
    have h₁ : ((U.indicator g μ : ℝ≥0) : ℝ) ≤ C := (Set.indicator_le_self U g μ).trans (hC' μ hμ)
    have h₂ : (aux_sym_302 p U (aux_sym_5647 n) g μ : ℝ) ≤ C := aux_lem_13978 (aux_lt_lem_827 n) (aux_lt_lem_547 n) hU' hC' μ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> linarith [(U.indicator g μ).coe_nonneg, (aux_sym_302 p U (aux_sym_5647 n) g μ).coe_nonneg]
  · filter_upwards [aux_lem_521 (p := p)
      (Set.countable_range fun q : ℕ × ℕ => 2 * aux_sym_177 (aux_sym_5647 q.1) ^ q.2)] with μ hμ
    have := NNReal.tendsto_coe.2 (tendsto_nhds_lem_114 hU hU' hg fun n k e => hμ ⟨(n, k), e.symm⟩)
    simpa using (this.const_sub ((U.indicator g μ : ℝ≥0) : ℝ)).pow 2

theorem aux_lem_32137 (hp : 7 ≤ p) (hU : IsOpen U) (hU' : U ⊆ Set.Ioo 2 (p / 2 : ℝ)) (hg : Continuous g)
    (hg' : aux_sym_5666 p g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (Λ : Finset ℝ), η < ε ∧ AuxNs4970.AuxNs5211 p η Λ ∧ (∀ l ∈ Λ, aux_sym_3054 η l ⊆ U) ∧
      ∫ μ, ((U.indicator g μ : ℝ≥0) - (∑ l ∈ Λ, g (lo η l) • aux_sym_6937 η l) μ : ℝ) ^ 2 ∂measureEnnrealDef p < ε := by
  obtain ⟨n, aux_sym_3124, close⟩ := ((tendsto_nhds_lem_175.eventually_lt_const hε).and
    ((integral_tendsto_lem_3 hU hU' hg hg').eventually_lt_const hε)).exists
  exact ⟨aux_sym_5647 n, aux_decl_89 p U (aux_sym_5647 n), aux_sym_3124, aux_lem_32463 (aux_lt_lem_827 n) (aux_lt_lem_547 n) hp hU',
    fun _ => aux_subset_lem_214, close⟩

end aux_sym_4249.AuxNs4096.AuxStruct177
