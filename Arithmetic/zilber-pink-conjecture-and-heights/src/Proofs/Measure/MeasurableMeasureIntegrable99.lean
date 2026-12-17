module

public import Proofs.Measure.MeasurableMeasureIntegrable148

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_lem_54 {β : Type*} [MeasurableSpace β] (χ : α → β) :
    Measurable fun a => χ (s a) := by
  intro t _
  have e : (fun a => χ (s a)) ⁻¹' t = ⋃ v ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {v} := by ext a; simp
  rw [e]
  exact (fin.subset inter_subset_left).measurableSet_biUnion fun v _ =>
    (ordConnected_preimage (⟨OrderDual.toDual ∘ s, anti⟩ : ℝ →o αᵒᵈ)
      (s := {OrderDual.toDual v})).measurableSet

theorem integrable_le_lem {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T)
    (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun v => ‖χ v‖).bddAbove
  refine (Measure.integrableOn_of_bounded (M := C + ‖χ T‖) measure_Icc_lt_top.ne
    ((measurable_lem_54 anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const
      measurable_const)).aestronglyMeasurable (ae_of_all _ fun a => (norm_sub_le _ _).trans
      (add_le_add (hC (mem_image_of_mem _ (mem_range_self a)))
        (by dsimp only; split_ifs <;> simp))))
    |>.integrable_of_forall_notMem_eq_zero (s := Icc (min lo 0) (max hi 0)) fun a ha => ?_
  have := low a
  have := high a
  grind [Pi.sub_apply]
end Chain

namespace aux_sym_6440
open aux_sym_10020 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

theorem integral_le_of_integrable_lem_4 {deg : L → ℝ} {x : aux_sym_6440 L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integralDef_6 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [integralDef_6, ← integral_add_compl measurableSet_Iic int, compl_Iic, add_comm]
  congr 1 <;> exact setIntegral_congr_fun (by simp) fun a ha => by grind

theorem AuxNs381.integral_le_lem_10 {x : aux_sym_6440 L} {R : ℝ} (hR : AuxNs381 x R) (h_step_46033 : 0 ≤ R)
    (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have hb a : χ (x.step a) ≤ (Ioc (-R) R).indicator (fun _ => c) a := by
    have := hR.low a
    have := hR.high a
    grind [indicator_apply]
  refine (integral_mono (integrable_lem_55 hx χ h₀ h₁)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc)
    hb).trans_eq ?_
  simp [integral_indicator_const _ measurableSet_Ioc, h_step_46033, two_mul, add_mul]

private theorem integral_tendsto_le_of_filter_lem {ι : Type*} {l : Filter ι} {x : aux_sym_6440 L}
    (hx : (range x.step).Finite) (χ : ι → L → ℝ) (h₀ : ∀ i, χ i ⊥ = 0)
    (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, (χ i (x.step a) - if a ≤ 0 then χ i ⊤ else 0)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := nnreal_exists_lem_5 hx
  refine squeeze_zero_norm
    (a := fun i => volume.real (Icc (-R : ℝ) R) • (2 * ∑ S ∈ hx.toFinset, ‖χ i S‖))
    (fun i => (norm_integral_le_of_norm_le ((integrableOn_const measure_Icc_lt_top.ne)
      |>.integrable_indicator measurableSet_Icc) (ae_of_all _ fun a => ?_)).trans_eq
      (integral_indicator_const _ measurableSet_Icc))
    (by simpa using ((tendsto_finsetSum hx.toFinset fun S _ => (lim S).norm).const_mul 2)
          |>.const_smul (volume.real (Icc (-R : ℝ) R)))
  have hS {S} (h : S ∈ range x.step) : ‖χ i S‖ ≤ ∑ S ∈ hx.toFinset, ‖χ i S‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (hx.mem_toFinset.2 h)
  have := hS (mem_range_self a)
  have := hS ⟨-R - 1, hR.low _ (by linarith [R.coe_nonneg])⟩
  have := hR.low a
  have := hR.high a
  have := norm_sub_le (χ i (x.step a)) (χ i ⊤)
  grind [indicator_apply, R.coe_nonneg, norm_nonneg, sub_zero, sub_self, norm_zero]

theorem integral_tendsto_lem_3 {ι : Type*} {l : Filter ι} {x : aux_sym_6440 L} (hx : (range x.step).Finite)
    (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  simpa [h₁] using integral_tendsto_le_of_filter_lem hx χ h₀ lim

private theorem tendsto_nhds_of_filter_lem_8 {L' : Type*} [aux_sym_7861 L'] {ι : Type*} {l : Filter ι}
    {F : ι → aux_sym_6440 L → aux_sym_6440 L'} (hF : ∀ i z w, dist (F i z) (F i w) ≤ dist z w)
    (fin : ∀ z w : aux_sym_6440 L, (range z.step).Finite → (range w.step).Finite →
      Tendsto (fun i => dist (F i z) (F i w)) l (𝓝 (dist z w))) (x y : aux_sym_6440 L) :
    Tendsto (fun i => dist (F i x) (F i y)) l (𝓝 (dist x y)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have e : 0 < ε / 5 := by positivity
  obtain ⟨x', -, hx', -, hxx⟩ := dist_lt_lem x e
  obtain ⟨y', -, hy', -, h_step_17688⟩ := dist_lt_lem y e
  filter_upwards [Metric.tendsto_nhds.1 (fin x' y' hx' hy') _ e] with i hi
  linarith [(dist_dist_dist_le (F i x) (F i y) (F i x') (F i y')).trans
    (add_le_add (hF i x x') (hF i y y')), dist_dist_dist_le x y x' y',
    dist_comm (dist x y) (dist x' y'),
    dist_triangle4 (dist (F i x) (F i y)) (dist (F i x') (F i y')) (dist x' y') (dist x y)]

section h_step_31265
variable {L' : Type*} [aux_sym_7861 L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L')
  (aux_sym_6589 : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_nhds_lem_241 (S : L) {y : aux_sym_6440 L} (hy : (range y.step).Finite) :
    Tendsto (fun i => aux_sym_6129 (aux_sym_294 (f i S)) (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y) - aux_sym_6129 (aux_sym_294 S) y) l (𝓝 0) := by
  refine (integral_tendsto_lem_3 hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T))
    (fun i => by simp [aux_eq_lem_5399 (f i) (aux_sym_6589 i), aux_sym_7861.val_bot]) (fun i => by simp [ht i, aux_sym_6589 i])
    (fun T => by simpa using (lim S T).sub_const (val (S ⊓ T)))).congr fun i => ?_
  rw [integral_le_lem_47, integral_le_lem_47,
    ← integral_sub (integrable_le_lem_2 _ _) (integrable_le_lem_2 _ _)]
  congr 1; ext a; simp only [aux_sym_824, aux_sym_6589 i S]; ring

private theorem tendsto_nhds_lem_258 {x y : aux_sym_6440 L} (hx : (range x.step).Finite)
    (hy : (range y.step).Finite) :
    Tendsto (fun i => aux_sym_6129 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) x) (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y) - aux_sym_6129 x y) l
      (𝓝 0) := by
  refine (integral_tendsto_le_of_filter_lem hx
    (fun i S => aux_sym_6129 (aux_sym_294 (f i S)) (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y) - aux_sym_6129 (aux_sym_294 S) y)
    (fun i => by simp [aux_eq_lem_5399 (f i) (aux_sym_6589 i), integral_le_lem_47, aux_sym_7861.val_bot])
    (fun S => tendsto_nhds_lem_241 f aux_sym_6589 ht lim S hy)).congr fun i => ?_
  rw [integral_lem_11 (aux_decl_211 _ _ _ x), integral_lem_11 x y,
    ← integral_sub (integrable_le_lem_5 _ _) (integrable_le_lem_5 _ _)]
  congr 1; ext a; simp only [aux_sym_824, ht i, aux_eq_lem_4633]; split_ifs <;> ring

theorem tendsto_nhds_lem_89 (x y : aux_sym_6440 L) :
    Tendsto (fun i => aux_sym_6129 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) x) (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) y)) l
      (𝓝 (aux_sym_6129 x y)) := by
  have hn i z : aux_sym_2804 (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) z) = aux_sym_2804 z :=
    (aux_le_lem_396 (f i) (aux_sym_6589 i) (ht i) z z).2
  have hd := tendsto_nhds_of_filter_lem_8 (F := fun i => aux_decl_211 (f i) (aux_sym_6589 i) (ht i))
    (fun i z w => by simpa using (aux_lem_22837 (f i) (aux_sym_6589 i) (ht i)).dist_le_mul z w)
    (fun z w hz hw => by
      have h := (((tendsto_nhds_lem_258 f aux_sym_6589 ht lim hz hw).const_mul 2).const_sub
        (dist z w ^ 2)).congr fun i => show _ = dist (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) z)
          (aux_decl_211 (f i) (aux_sym_6589 i) (ht i) w) ^ 2 by simp only [aux_sym_10020.aux_sym_6129, hn]; ring
      simpa [Real.sqrt_sq dist_nonneg] using h.sqrt) x y
  exact (((hd.pow 2).const_sub (aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2)).div_const 2).congr fun i => by
    simp only [aux_sym_10020.aux_sym_6129, hn]
end h_step_31265

end aux_sym_6440
end aux_sym_4249
