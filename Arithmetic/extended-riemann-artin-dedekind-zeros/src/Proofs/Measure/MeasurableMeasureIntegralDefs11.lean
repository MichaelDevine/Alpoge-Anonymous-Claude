module

public import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6445
open aux_sym_10020 aux_sym_6440 AuxStruct315
variable {L : Type*} [aux_sym_7861 L]

structure AuxNs5235 (ε : L → ℝ≥0∞) : Prop where
  bot : ε ⊥ = 0
  top : ε ⊤ = 0
  aux_sym_2982 : @LowerSemicontinuous L _ (AuxStruct315.distDef_2 (L := L)).toUniformSpace.toTopologicalSpace _ ε

def aux_decl_350 (ε : L → ℝ≥0∞) (x : aux_sym_6440 L) : ℝ≥0∞ := ∫⁻ a, ε (x.step a)

variable {ε : L → ℝ≥0∞}

private theorem integral_sum_eq_of_ennreal_lem {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ a, f a = ∑' k : ℤ, ∫⁻ a in Ioc (θ + k • δ) (θ + (k + 1) • δ), f a := by
  rw [← lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_add_zsmul θ δ),
    iUnion_Ioc_add_zsmul hδ θ, Measure.restrict_univ]

private theorem integral_ennreal_eq_of_nnreal_lem (F : ℝ → ℝ≥0∞) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) :
    ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ)) := by
  rw [integral_sum_eq_of_ennreal_lem hδ θ]
  congr 1
  ext k
  rw [setLIntegral_congr_fun measurableSet_Ioc (g := fun _ => F (θ + (δ + k • δ))),
    setLIntegral_const, Real.volume_Ioc,
    show θ + (k + 1) • δ - (θ + k • δ) = δ by simp; ring, mul_comm]
  intro a ha
  have hc : ⌈(a - θ) / δ⌉ = k + 1 := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
    push_cast [zsmul_eq_mul] at ha ⊢
    constructor <;> linarith [ha.1, ha.2]
  simp [hc, zsmul_eq_mul]
  ring_nf

theorem integral_le_of_measurable_ennreal_lem_3 {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  by_cases hI : ∫⁻ a, F a = ∞
  · exact ⟨0, hI ▸ le_top⟩
  by_contra! aux_sym_3246
  set g : ℝ → ℝ≥0∞ := fun θ => ∑' k : ℤ, ENNReal.ofReal δ * F (θ + (δ + k • δ))
  have hg : Measurable g :=
    Measurable.tsum fun k => measurable_const.mul (hF.comp (measurable_add_const _))
  have h_step_47938 : ∫⁻ θ in Ioc 0 δ, g θ = ENNReal.ofReal δ * ∫⁻ a, F a := by
    simp only [g, ENNReal.tsum_mul_left]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum (f := fun (k : ℤ) θ => F (θ + (δ + k • δ))) fun k =>
        (hF.comp (measurable_add_const _)).aemeasurable, integral_sum_eq_of_ennreal_lem hδ δ]
    congr 2
    ext k
    rw [show δ + (k + 1) • δ = δ + k • δ + δ by simp; ring]
    simpa [preimage_add_const_Ioc] using (measurePreserving_add_right volume (δ + k • δ))
      |>.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _) F
        (Ioc (δ + k • δ) (δ + k • δ + δ))
  have hμ : volume.restrict (Ioc 0 δ) ≠ 0 := by simp [hδ]
  have := lintegral_strict_mono hμ hg.aemeasurable (by simp [ENNReal.mul_eq_top, hI])
    (ae_of_all _ fun θ => (aux_sym_3246 θ).trans_eq (integral_ennreal_eq_of_nnreal_lem F hδ θ))
  simp [h_step_47938, mul_comm] at this

namespace AuxNs5235
variable (h : AuxNs5235 ε)
include h

theorem le_of_tendsto_nhds_lem {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => AuxStruct315.aux_decl_247 (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := AuxStruct315.distDef_2 (L := L)
  exact (h.aux_sym_2982.le_liminf T).trans (tendsto_iff_dist_tendsto_zero.2 lim).liminf_le_liminf_comp

theorem measurable_lem_3 (x : aux_sym_6440 L) : Measurable fun a => ε (x.step a) := by
  let _ := AuxStruct315.distDef_2 (L := L)
  refine measurable_of_Ioi fun c => ?_
  set S := (fun a => ε (x.step a)) ⁻¹' Ioi c
  set D := {a | ¬ContinuousAt (fun a => val (x.step a)) a}
  have hD : D.Countable :=
    Antitone.countable_not_continuousAt fun _ _ hab => AuxStruct315.aux_sym_5520 (x.anti hab)
  have key : S ⊆ interior S ∪ (S ∩ D) := by
    intro a ha
    by_cases hc : a ∈ D
    · exact Or.inr ⟨ha, hc⟩
    left
    obtain ⟨r, hr, hT⟩ := Metric.eventually_nhds_iff.1 (h.aux_sym_2982 (x.step a) c ha)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [Metric.tendsto_nhds.1 (not_not.1 hc) r hr] with b hb
    apply hT
    show aux_decl_247 _ _ < r
    rw [Real.dist_eq, abs_lt] at hb
    rcases le_total a b with hab | hab
    · rw [aux_eq_lem_3923 (x.anti hab)]; linarith [hb.1]
    · rw [aux_eq_lem_10867, aux_eq_lem_3923 (x.anti hab)]; linarith [hb.2]
  rw [key.antisymm (union_subset interior_subset inter_subset_left)]
  exact isOpen_interior.measurableSet.union (hD.mono inter_subset_right).measurableSet

theorem ennreal_nnreal_lem_3 : LowerSemicontinuous (aux_decl_350 ε : aux_sym_6440 L → ℝ≥0∞) := by
  intro x c hc
  by_contra! aux_sym_8036
  obtain ⟨y, hy, hyc⟩ := Filter.exists_seq_forall_of_frequently aux_sym_8036
  obtain ⟨k, -, hk⟩ := aux_sym_6440.tendsto_nhds_exists_lem_2 hy
  exact not_le.2 hc ((lintegral_mono_ae (hk.mono fun _ ha => h.le_of_tendsto_nhds_lem ha)).trans
    ((lintegral_liminf_le fun n => h.measurable_lem_3 (y (k n))).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => hyc (k n)))))

theorem le_of_nnreal_lem_84 (A : ℝ≥0) (x : aux_sym_6440 L) : aux_decl_350 ε (aux_decl_133 A x) ≤ aux_decl_350 ε x := by
  refine lintegral_mono fun a => ?_
  rw [aux_sym_7525]
  split_ifs <;> simp [h.top, h.bot]

theorem aux_lem_2182 (x : aux_sym_6440 L) {η : ℝ} (hη : 0 < η) :
    ∃ y : aux_sym_6440 L, (range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ aux_decl_350 ε y ≤ aux_decl_350 ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_nhds_lem_263 x).eventually (gt_mem_nhds (half_pos hη))).exists
  set s := √(aux_sym_127 L)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set δ := η / (2 * (s + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨θ, hθ⟩ := integral_le_of_measurable_ennreal_lem_3 (h.measurable_lem_3 x) hδ
  refine ⟨(x.aux_decl_82 δ θ hδ).aux_decl_133 n, of_nnreal_lem_439 x θ hδ n, fun a => ?_, ?_, ?_⟩
  · rw [aux_sym_7525]
    split_ifs <;> simp [aux_eq_lem_12189]
  · have hlip : dist (x.aux_decl_133 n) ((x.aux_decl_82 δ θ hδ).aux_decl_133 n) ≤ dist x (x.aux_decl_82 δ θ hδ) := by
      simpa using (of_nnreal_lem_366 (L := L) n).dist_le_mul x (x.aux_decl_82 δ θ hδ)
    have : δ * (s + 1) = η / 2 := by simp only [δ]; field_simp
    linarith [dist_triangle x (x.aux_decl_133 n) ((x.aux_decl_82 δ θ hδ).aux_decl_133 n), dist_le_lem_299 (θ := θ) hδ x]
  · exact (h.le_of_nnreal_lem_84 _ _).trans (by simpa only [aux_decl_350, aux_eq_lem_12189] using hθ)

end AuxNs5235
end AuxNs6445
end aux_sym_4249
