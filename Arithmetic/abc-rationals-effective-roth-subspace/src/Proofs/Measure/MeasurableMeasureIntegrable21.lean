module

public import Proofs.Measure.MeasurableMeasureIntegrable43

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_lem_54 {β : Type*} [MeasurableSpace β] (χ : α → β) : Measurable fun a => χ (s a) :=
  fun t _ => by
    have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet

theorem integrable_le_lem {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have aux_sym_8596 : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (measurable_lem_54 anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne aux_sym_8596.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain

namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

theorem integral_le_of_integrable_lem_4 {deg : L → ℝ} {x : aux_sym_6440 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integralDef_6 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integralDef_6]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem AuxNs381.integral_le_lem_10 {x : aux_sym_6440 L} {R : ℝ} (hR : AuxNs381 x R) (h_step_46033 : 0 ≤ R) (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (integrable_lem_55 hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring

theorem integral_tendsto_lem_3 {ι : Type*} {l : Filter ι} {x : aux_sym_6440 L} (hx : (range x.step).Finite) (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := nnreal_exists_lem_5 hx
  have bound : Tendsto (fun i => 2 * (R : ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2 * (R : ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.integral_le_lem_10 R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))

section h_step_31265
variable {L' : Type*} [aux_sym_7861 L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L') (aux_sym_6589 : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_nhds_lem_241 (S : L) {y : aux_sym_6440 L} (hy : (range y.step).Finite) :
    Tendsto (fun i => aux_sym_6129 (aux_sym_294 (f i S)) (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y) - aux_sym_6129 (aux_sym_294 S) y) l (𝓝 0) := by
  refine (integral_tendsto_lem_3 hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [aux_eq_lem_5399 (f i) (aux_sym_6589 i), aux_sym_7861.val_bot]
  · simp [ht, aux_sym_6589]
  · rw [integral_le_lem_47, integral_le_lem_47, ← integral_sub (integrable_le_lem_2 _ _)
      (integrable_le_lem_2 _ _)]
    simp only [aux_sym_824, aux_sym_6589, sub_sub_sub_cancel_right]

private theorem tendsto_nhds_lem_258 {x y : aux_sym_6440 L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    Tendsto (fun i => aux_sym_6129 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) x) (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y) - aux_sym_6129 x y) l (𝓝 0) := by
  refine (integral_tendsto_lem_3 hx (fun i S => aux_sym_6129 (aux_sym_294 (f i S)) (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y) - aux_sym_6129 (aux_sym_294 S) y)
    (fun i => ?_) (fun i => ?_) fun S => tendsto_nhds_lem_241 f aux_sym_6589 ht lim S hy).congr fun i => ?_
  · simp [aux_eq_lem_5399 (f i) (aux_sym_6589 i), aux_eq_zero_lem_892]
  · simp [ht, aux_eq_lem_4633, aux_eq_lem_4859]
  · rw [integral_lem_11, integral_lem_11, ← integral_sub (integrable_le_lem_5 _ _) (integrable_le_lem_5 _ _)]
    simp only [aux_sym_824, aux_eq_lem_4859, sub_sub_sub_cancel_right]

theorem tendsto_nhds_lem_89 (x y : aux_sym_6440 L) :
    Tendsto (fun i => aux_sym_6129 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) x) (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y)) l (𝓝 (aux_sym_6129 x y)) := by
  have aux_sym_4301 : ∀ i z, aux_sym_2804 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) z) = aux_sym_2804 z := fun i z => (aux_le_lem_396 _ _ _ z z).2
  have short : ∀ i z z', dist (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) z) (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (aux_lem_22837 (f i) (aux_sym_6589 i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, aux_sym_3501⟩ := dist_lt_lem x (ε := ε / 5 / (aux_sym_2804 y + 1)) (by have := aux_sym_6881 y; positivity)
  obtain ⟨y', -, hy', -, aux_sym_8322⟩ := dist_lt_lem y (ε := ε / 5 / (aux_sym_2804 x' + 1)) (by have := aux_sym_6881 x'; positivity)
  rw [lt_div_iff₀ (by have := aux_sym_6881 y; positivity)] at aux_sym_3501
  rw [lt_div_iff₀ (by have := aux_sym_6881 x'; positivity)] at aux_sym_8322
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_nhds_lem_258 f aux_sym_6589 ht lim hx' hy') (ε / 5) (by positivity)]
    with i hi
  have h₁ := aux_le_lem_3977 y x x'
  have h₂ := aux_le_lem_3977 x' y y'
  have h₃ := (aux_le_lem_3977 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (aux_sym_6881 _))
  have h₄ := (aux_le_lem_3977 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (aux_sym_6881 _))
  rw [aux_sym_4301] at h₃ h₄
  rw [aux_sym_876 y, aux_sym_876 y] at h₁
  rw [aux_sym_876 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y), aux_sym_876 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end h_step_31265

end aux_sym_6440
end aux_sym_4249
