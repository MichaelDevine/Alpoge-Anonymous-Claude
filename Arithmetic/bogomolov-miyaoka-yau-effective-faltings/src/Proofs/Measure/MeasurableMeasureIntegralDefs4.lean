module

public import Proofs.Measure.MeasurableMeasureIntegrableEq11

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs6445
open aux_sym_10020 aux_sym_6440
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

theorem integral_le_of_measurable_ennreal_lem_3 {F : ℝ → ℝ≥0∞} (hF : Measurable F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) ≤ ∫⁻ a, F a := by
  have aux_sym_7090 : ∀ θ, ∫⁻ a, F (θ + δ * ⌈(a - θ) / δ⌉) = (∑' k : ℤ, F (θ + (k + 1) • δ)) * ENNReal.ofReal δ := fun θ => by
    rw [integral_sum_eq_of_ennreal_lem hδ θ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [setLIntegral_congr_fun (g := fun _ => F (θ + (k + 1) • δ)) measurableSet_Ioc fun a ha => ?_,
      setLIntegral_const, Real.volume_Ioc]
    · congr 2
      rw [add_smul]; ring
    · have : ⌈(a - θ) / δ⌉ = k + 1 := by
        simp only [mem_Ioc, zsmul_eq_mul] at ha
        rw [Int.ceil_eq_iff, lt_div_iff₀ hδ, div_le_iff₀ hδ]
        push_cast at ha ⊢
        constructor <;> linarith [ha.1, ha.2]
      simp only [this, zsmul_eq_mul, mul_comm]
  have aux_sym_8596 : ∀ k : ℤ, Measurable fun θ => F (θ + (k + 1) • δ) := fun k => hF.comp (measurable_add_const _)
  have mean : ∫⁻ θ in Ioc (-δ) 0, ∑' k : ℤ, F (θ + (k + 1) • δ) = ∫⁻ a, F a := by
    rw [lintegral_tsum fun k => (aux_sym_8596 k).aemeasurable, integral_sum_eq_of_ennreal_lem hδ 0]
    refine tsum_congr fun k => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self ((Ioc (0 + k • δ) (0 + (k + 1) • δ)).indicator F) ((k + 1) • δ)]
    refine lintegral_congr fun θ => ?_
    have : θ + (k + 1) • δ ∈ Ioc (0 + k • δ) (0 + (k + 1) • δ) ↔ θ ∈ Ioc (-δ) 0 := by
      simp only [mem_Ioc, add_smul, one_smul]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    simp only [indicator, this]
  have aux_sym_10069 : volume (Ioc (-δ) 0) = ENNReal.ofReal δ := by simp
  have pos : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
  obtain ⟨θ, -, hθ⟩ := exists_le_setLAverage (μ := volume) (s := Ioc (-δ) 0) (aux_sym_10069 ▸ pos) measure_Ioc_lt_top.ne
    (f := fun θ => ∑' k : ℤ, F (θ + (k + 1) • δ)) (Measurable.tsum aux_sym_8596).aemeasurable
  rw [setLAverage_eq, mean, aux_sym_10069, ENNReal.le_div_iff_mul_le (.inl pos) (.inl ENNReal.ofReal_ne_top)] at hθ
  exact ⟨θ, (aux_sym_7090 θ).trans_le hθ⟩

namespace AuxNs5235
variable (h : AuxNs5235 ε)
include h

theorem le_of_tendsto_nhds_lem {ι : Type*} {l : Filter ι} {S : ι → L} {T : L}
    (lim : Tendsto (fun i => AuxStruct315.aux_decl_247 (S i) T) l (𝓝 0)) : ε T ≤ liminf (fun i => ε (S i)) l := by
  let _ := AuxStruct315.distDef_2 (L := L)
  have lim' : Tendsto S l (𝓝 T) := tendsto_iff_dist_tendsto_zero.2 lim
  exact le_of_forall_lt_imp_le_of_dense fun c hc =>
    le_liminf_of_le (h := (lim'.eventually (h.aux_sym_2982 T c hc)).mono fun _ => le_of_lt)

theorem measurable_lem_3 (x : aux_sym_6440 L) : Measurable fun a => ε (x.step a) := by
  let _ := AuxStruct315.distDef_2 (L := L)
  borelize L
  have anti : Antitone fun a => val (x.step a) := fun a b e => aux_sym_5520 (x.anti e)
  refine h.aux_sym_2982.measurable.comp (measurable_of_countable_not_continuousAt
    (anti.countable_not_continuousAt.mono fun a ha (cont : ContinuousAt _ a) => ha ?_))
  refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 cont).congr fun b => ?_)
  change |val (x.step b) - val (x.step a)| = AuxStruct315.aux_decl_247 _ _
  rcases le_total a b with e | e
  · rw [AuxStruct315.aux_eq_lem_3923 (x.anti e), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti e))]
  · rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (x.anti e), abs_of_nonneg (sub_nonneg.2 (anti e))]

theorem ennreal_nnreal_lem_3 : LowerSemicontinuous (aux_decl_350 ε : aux_sym_6440 L → ℝ≥0∞) := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => IsSeqClosed.isClosed fun x y hx lim => ?_
  obtain ⟨k, -, ae⟩ := tendsto_nhds_exists_lem_2 lim
  calc aux_decl_350 ε y ≤ ∫⁻ a, liminf (fun n => ε ((x (k n)).step a)) atTop :=
        lintegral_mono_ae (ae.mono fun a ha => h.le_of_tendsto_nhds_lem ha)
    _ ≤ liminf (fun n => aux_decl_350 ε (x (k n))) atTop := lintegral_liminf_le fun n => h.measurable_lem_3 _
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall fun n => hx (k n))

theorem le_of_nnreal_lem_84 (A : ℝ≥0) (x : aux_sym_6440 L) : aux_decl_350 ε (aux_decl_133 A x) ≤ aux_decl_350 ε x := lintegral_mono fun a => by
  simp only [aux_sym_7525]
  split_ifs <;> simp [h.bot, h.top]

theorem aux_lem_2182 (x : aux_sym_6440 L) {η : ℝ} (hη : 0 < η) :
    ∃ y : aux_sym_6440 L, (range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < η ∧ aux_decl_350 ε y ≤ aux_decl_350 ε x := by
  obtain ⟨n, hn⟩ := ((tendsto_nhds_lem_263 x).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(aux_sym_127 L) + 1 := by positivity
  have hδ : 0 < η / 2 / (√(aux_sym_127 L) + 1) := by positivity
  obtain ⟨θ, hθ⟩ := integral_le_of_measurable_ennreal_lem_3 (h.measurable_lem_3 x) hδ
  refine ⟨(x.aux_decl_82 _ θ hδ).aux_decl_133 n, of_nnreal_lem_439 x θ hδ n, fun a => ?_, ?_, (h.le_of_nnreal_lem_84 _ _).trans hθ⟩
  · rw [aux_sym_7525]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  have h₁ := dist_triangle x (x.aux_decl_133 n) ((x.aux_decl_82 _ θ hδ).aux_decl_133 n)
  have h₂ := (of_nnreal_lem_366 (L := L) n).dist_le_mul x (x.aux_decl_82 _ θ hδ)
  have h₃ := dist_le_lem_299 (θ := θ) hδ x
  have h₄ : η / 2 / (√(aux_sym_127 L) + 1) * √(aux_sym_127 L) ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
  rw [NNReal.coe_one, one_mul] at h₂
  linarith

end AuxNs5235
end AuxNs6445
end aux_sym_4249
