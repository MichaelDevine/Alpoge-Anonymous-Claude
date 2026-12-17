module

public import Proofs.Matrix.MatrixNnreal3
public import Proofs.Finset.NnrealFinsetSum11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

variable {A : aux_sym_279} (P : Nat.Primes)

theorem aux_le_lem_4873 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) (U : A.M.Sub Unit) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) :
    (𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 ≤ aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).aux_sym_347 p ⊓ A.red P U) := by
  obtain ⟨hfin, -, -, hle⟩ := aux_le_lem_5633 P h
  have hc : (𝔟.aux_decl_208 (AuxNs4727.const U)).AuxNs586 := h.aux_decl_208 (AuxNs4727.aux_eq_zero_lem_212 U).1
  have hd : ((auxDef_10034 P 𝔟).aux_decl_208 (AuxNs4727.const (A.red P U))).AuxNs586 := hfin.aux_decl_208 (AuxNs4727.aux_eq_zero_lem_212 _).1
  have hlg : ∀ e : ℕ, aux_sym_3844.aux_sym_6360 ((𝔟.aux_decl_208 (AuxNs4727.const U)).b e) ≤
      aux_sym_3844.aux_sym_6360 (((auxDef_10034 P 𝔟).aux_decl_208 (AuxNs4727.const (A.red P U))).b e) := by
    intro e
    rw [← A.aux_sym_9838 P ((𝔟.aux_decl_208 (AuxNs4727.const U)).b e), ← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_3844.aux_eq_lem_4150]
    apply AuxStruct315.aux_sym_5520
    show A.red P (𝔟.b e ⊓ aux_sym_10033.aux_sym_3244 fun _ : Fin e => U) ≤
      (auxDef_10034 P 𝔟).b e ⊓ aux_sym_10033.aux_sym_3244 fun _ : Fin e => A.red P U
    refine le_inf (((A.red P).monotone inf_le_left).trans (hle e)) ?_
    exact ((A.red P).monotone inf_le_right).trans (aux_sym_279.aux_eq_lem_7621 P (fun _ : Fin e => U)).le
  have key : (𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 ≤ ((auxDef_10034 P 𝔟).aux_decl_208 (AuxNs4727.const (A.red P U))).aux_sym_332 := by
    by_contra hlt
    push_neg at hlt
    have hconv := hc.tendsto_nhds_lem_8.sub hd.tendsto_nhds_lem_8
    have aux_sym_8385 : Filter.Tendsto (fun e : ℕ => (e : ℝ) * ((𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 -
        ((auxDef_10034 P 𝔟).aux_decl_208 (AuxNs4727.const (A.red P U))).aux_sym_332)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hlt)
    have h_step_34892 : Filter.Tendsto (fun e : ℕ => ((e : ℝ) * (𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 -
        aux_sym_3844.aux_sym_6360 ((𝔟.aux_decl_208 (AuxNs4727.const U)).b e)) - ((e : ℝ) * ((auxDef_10034 P 𝔟).aux_decl_208 (AuxNs4727.const (A.red P U))).aux_sym_332 -
        aux_sym_3844.aux_sym_6360 (((auxDef_10034 P 𝔟).aux_decl_208 (AuxNs4727.const (A.red P U))).b e))) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun e => by nlinarith [hlg e]) aux_sym_8385
    exact not_tendsto_nhds_of_tendsto_atTop h_step_34892 _ hconv
  calc (𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 ≤ ((auxDef_10034 P 𝔟).aux_decl_208 (AuxNs4727.const (A.red P U))).aux_sym_332 := key
    _ ≤ aux_sym_3844.aux_sym_6360 (M := (A.res P).M) ((auxDef_10034 P 𝔟).aux_sym_347 p ⊓ (AuxNs4727.const (A.red P U)).aux_sym_347 p) :=
        AuxNs4727.aux_le_lem_9253 _ _ hp
    _ = _ := by rw [AuxNs4727.aux_eq_lem_3140]

theorem measure_le_lem_16 {𝔟 : AuxNs4727 A.M} (h : 𝔟.AuxNs586) {q : ℚ × ℚ} (hq : q ≠ 0) {p : aux_sym_7243 P × aux_sym_7243 P}
    (hp : p ≠ 0) {y : A.M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (h_step_28198 : ∀ U ∈ Set.range y.step, aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.aux_sym_347 q ⊓ U) ≤ (𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 + ε) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 q)) y ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 ((auxDef_10034 P 𝔟).aux_sym_347 p)) (A.auxDef_6224 P y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := aux_le_lem_5633 P h
  have aux_sym_1515 : val (𝔟.aux_sym_347 q) = val ((auxDef_10034 P 𝔟).aux_sym_347 p) := by
    rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, AuxNs4727.aux_sym_5305 _ hq, AuxNs4727.aux_sym_5305 _ hp, hrk]
  have hf := aux_sym_6440.AuxNs820.integrable_le_lem_2 (𝔟.aux_sym_347 q) y
  have hg := aux_sym_6440.AuxNs820.integrable_le_lem_2 ((auxDef_10034 P 𝔟).aux_sym_347 p) (A.auxDef_6224 P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have aux_sym_2202 : ∀ b, (val (𝔟.aux_sym_347 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.aux_sym_347 q) else 0) ≤
      (val ((auxDef_10034 P 𝔟).aux_sym_347 p ⊓ (A.auxDef_6224 P y).step b) - if b ≤ 0 then val ((auxDef_10034 P 𝔟).aux_sym_347 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    have aux_sym_5024 : (A.auxDef_6224 P y).step b = A.red P (y.step b) := by simp [aux_sym_279.auxDef_6224]
    rw [aux_sym_5024, aux_sym_1515]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, A.aux_eq_lem_1295 P, inf_top_eq, inf_top_eq, aux_sym_1515, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, aux_sym_279.aux_eq_lem_8812 P, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_zero_lem_1398]
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := h_step_28198 (y.step b) ⟨b, rfl⟩
        have h2 := aux_le_lem_4873 P h (y.step b) hp
        simp only [aux_sym_3844.aux_eq_lem_4150]
        linarith
  rw [aux_sym_6440.AuxNs820.integral_le_lem_47, aux_sym_6440.AuxNs820.integral_le_lem_47]
  calc ∫ b, (val (𝔟.aux_sym_347 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.aux_sym_347 q) else 0)
      ≤ ∫ b, ((val ((auxDef_10034 P 𝔟).aux_sym_347 p ⊓ (A.auxDef_6224 P y).step b) -
          if b ≤ 0 then val ((auxDef_10034 P 𝔟).aux_sym_347 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) aux_sym_2202
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem sum_le_lem_101 {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) {y : A.M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (aux_sym_6016 P D.aux_sym_228 p) (A.auxDef_6224 P y) := by
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := aux_le_lem_3924 hy
  obtain ⟨a₀, ha₀⟩ := D.aux_sym_228.low
  obtain ⟨a₁, ha₁⟩ := D.aux_sym_228.high
  have htop : ∀ a ≤ a₀, D.aux_sym_228.step a = AuxNs4727.const ⊤ := fun a ha =>
    le_antisymm (aux_le_lem_9291 _) (ha₀ ▸ D.aux_sym_228.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.aux_sym_228.step a = AuxNs4727.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.aux_sym_228.anti ha) (aux_le_lem_10657 _)
  set aux_sym_7932 := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set aux_sym_5717 := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have h_step_52409 : 0 ≤ aux_sym_5717 := ENNReal.toReal_nonneg
  have h_step_33515 : 0 ≤ aux_sym_7932 := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (aux_sym_5717 * aux_sym_7932 + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have aux_sym_398 : ∀ᶠ s : OnePoint ℚ in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.aux_sym_228.step, ∀ U ∈ Set.range y.step,
      aux_sym_3844.aux_sym_6360 (M := A.M) (𝔟.aux_sym_347 (aux_sym_10033.aux_sym_283 s) ⊓ U) ≤ (𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 + ε := by
    rw [Filter.eventually_all_finite D.aux_sym_228.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := AuxNs4727.tendsto_nhds_lem_5 (D.aux_sym_228.deg a) (AuxNs4727.aux_eq_zero_lem_212 U).1
    simp only [AuxNs4727.aux_eq_lem_3140] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  haveI : Infinite (OnePoint ℚ) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := aux_sym_398.exists
  have hps := aux_ne_zero_lem_515 s
  have h_step_47938 : (A.auxDef_6224 P y).aux_sym_181 = y.aux_sym_181 := (aux_sym_4249.aux_sym_1256.aux_eq_lem_3563 P y).1
  have hf := aux_sym_6440.AuxNs820.integrable_le_lem_5 (D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s)) y
  have hg := aux_sym_6440.AuxNs820.integrable_le_lem_5 (aux_sym_6016 P D.aux_sym_228 p) (A.auxDef_6224 P y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => aux_sym_7932 * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have aux_sym_2202 : ∀ a, (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s)).step a)) y - if a ≤ 0 then y.aux_sym_181 else 0) ≤
      (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((aux_sym_6016 P D.aux_sym_228 p).step a)) (A.auxDef_6224 P y) - if a ≤ 0 then (A.auxDef_6224 P y).aux_sym_181 else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => aux_sym_7932 * ε) a := by
    intro a
    have hc : (D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s)).step a = (D.aux_sym_228.step a).aux_sym_347 (aux_sym_10033.aux_sym_283 s) := by simp [aux_sym_10033.AuxStruct209.aux_sym_347]
    rw [hc, aux_eq_lem_4367 P D.aux_sym_228 hp a, h_step_47938]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, AuxNs4727.aux_eq_lem_3140, aux_eq_lem_5837 P hp, Set.indicator_of_notMem hnot,
        aux_sym_6440.AuxNs820.aux_eq_lem_4633, aux_sym_6440.AuxNs820.aux_eq_lem_4633, h_step_47938]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, AuxNs4727.aux_eq_lem_3140, aux_eq_lem_12735 P p, Set.indicator_of_notMem hnot, aux_sym_6440.aux_eq_zero_lem_892,
          aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, aux_eq_zero_lem_1076]
        simp
      · push_neg at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := measure_le_lem_16 P (D.aux_sym_228.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have h_step_7688 : aux_sym_6129 (D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s)) y ≤ aux_sym_6129 (aux_sym_6016 P D.aux_sym_228 p) (A.auxDef_6224 P y) + aux_sym_5717 * (aux_sym_7932 * ε) := by
    rw [aux_sym_6440.AuxNs820.integral_lem_11, aux_sym_6440.AuxNs820.integral_lem_11 (aux_sym_6016 P D.aux_sym_228 p)]
    calc _ ≤ ∫ a, ((aux_sym_6129 (aux_sym_6440.aux_sym_294 ((aux_sym_6016 P D.aux_sym_228 p).step a)) (A.auxDef_6224 P y) -
            if a ≤ 0 then (A.auxDef_6224 P y).aux_sym_181 else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => aux_sym_7932 * ε) a) :=
          MeasureTheory.integral_mono hf (hg.add hi) aux_sym_2202
      _ = _ := by
          rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
          simp [MeasureTheory.Measure.real, smul_eq_mul, aux_sym_5717]
  have h_step_41736 : aux_sym_5717 * (aux_sym_7932 * ε) ≤ δ := by
    have : aux_sym_5717 * (aux_sym_7932 * ε) = δ * (aux_sym_5717 * aux_sym_7932 / (aux_sym_5717 * aux_sym_7932 + 1)) := by
      simp only [ε]; field_simp
    rw [this]
    have : aux_sym_5717 * aux_sym_7932 / (aux_sym_5717 * aux_sym_7932 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  calc ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s)) y := aux_sym_10033.aux_sym_233 D (aux_sym_10033.aux_sym_283 s) hps y
    _ ≤ _ := h_step_7688
    _ ≤ _ := by linarith

theorem sum_le_lem_154 {k : ℕ} (D : aux_sym_10033.AuxStruct29 A.M k) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) (y : A.M.F) :
    ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (aux_sym_6016 P D.aux_sym_228 p) (A.auxDef_6224 P y) := by
  have h_step_23599 : LipschitzWith 1 (A.auxDef_6224 P) :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using aux_sym_4249.aux_sym_1256.aux_lem_20003 P y z
  have hL : Continuous fun y : A.M.F => ∑ v, aux_sym_6129 (D.z v) y :=
    continuous_finset_sum _ fun v _ => (aux_lem_30101 (D.z v)).continuous
  have hR : Continuous fun y : A.M.F => aux_sym_6129 (aux_sym_6016 P D.aux_sym_228 p) (A.auxDef_6224 P y) :=
    (aux_lem_30101 _).continuous.comp h_step_23599.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : A.M.F | (Set.range y.step).Finite} ⊆
      {y : A.M.F | ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (aux_sym_6016 P D.aux_sym_228 p) (A.auxDef_6224 P y)} :=
    fun y hy => sum_le_lem_101 P D hp hy
  have aux_sym_3246 := (aux_sym_6440.aux_lem_17952.mono hsub).closure_eq
  rw [hC.closure_eq] at aux_sym_3246
  have hy : y ∈ {y : A.M.F | ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (aux_sym_6016 P D.aux_sym_228 p) (A.auxDef_6224 P y)} := by
    rw [aux_sym_3246]; exact Set.mem_univ y
  exact hy

end aux_sym_9833
