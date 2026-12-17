module
public import Proofs.Ideal.IdealRingHomFilterEq
public import Proofs.Measure.MeasurePolyMatrixDefs5
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurableMeasureIntegrable63
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Ideal.IdealRingHomDistEq
public import Proofs.Measure.MeasureIntegrableIntegralLe69
public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem aux_lem_29583 {L : Type} [aux_sym_7861 L] (x : aux_sym_6440 L) :
    LipschitzWith (Real.toNNReal (aux_sym_2804 x)) fun y : aux_sym_6440 L => aux_sym_6129 x y := by
  refine LipschitzWith.of_dist_le_mul fun y y' => ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (aux_sym_6881 x)]
  exact aux_le_lem_3977 x y y'

theorem aux_ne_zero_lem_1121 {K : Type} [Field K] (s : OnePoint K) : aux_sym_10033.aux_sym_283 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => intro h; exact one_ne_zero (congrArg Prod.fst h : (1 : K) = 0)
  | coe a => intro h; exact one_ne_zero (congrArg Prod.snd h : (1 : K) = 0)

theorem aux_le_lem_3086 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} (hy : (Set.range y.step).Finite) :
    ∃ b₀ b₁ : ℝ, (∀ b ≤ b₀, y.step b = ⊤) ∧ ∀ b, b₁ ≤ b → y.step b = ⊥ := by
  have hex : ∀ U ∈ Set.range y.step, ∃ a, y.step a = U := fun U hU => hU
  choose! f hf using hex
  set S := ∑ U ∈ hy.toFinset, |f U|
  have hle : ∀ a, |f (y.step a)| ≤ S := fun a =>
    Finset.single_le_sum (f := fun U => |f U|) (fun _ _ => abs_nonneg _) (by simp)
  refine ⟨-S, S, fun b hb => ?_, fun b hb => ?_⟩
  · refine le_antisymm le_top ?_
    rw [← y.top]
    refine iSup_le fun a => ?_
    have h1 : b ≤ f (y.step a) := by linarith [neg_abs_le (f (y.step a)), hle a]
    calc y.step a = y.step (f (y.step a)) := (hf _ ⟨a, rfl⟩).symm
      _ ≤ y.step b := y.anti h1
  · refine le_antisymm ?_ bot_le
    rw [← y.bot]
    refine le_iInf fun a => ?_
    have h1 : f (y.step a) ≤ b := by linarith [le_abs_self (f (y.step a)), hle a]
    calc y.step b ≤ y.step (f (y.step a)) := y.anti h1
      _ = y.step a := hf _ ⟨a, rfl⟩

theorem aux_eq_lem_12009 {K : Type} [Field K] {N : aux_sym_3844.{0} K} (c : AuxStruct209 N) (p : K × K) (a : ℝ) :
    (c.aux_sym_347 p).step a = (c.step a).aux_sym_347 p := by
  show (c.aux_lem_22575 p).aux_sym_4638.step a = _
  rw [AuxNs639.aux_sym_1662]

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem aux_le_lem_4873 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) (U : M.Sub Unit) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) :
    (𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 ≤ aux_sym_3844.aux_sym_6360 (M := R) ((Z.auxDef_10034 𝔟).aux_sym_347 p ⊓ Z.red U) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  have hc : (𝔟.aux_decl_208 (AuxNs4727.const U)).AuxNs586 := h.aux_decl_208 (AuxNs4727.aux_eq_zero_lem_212 U).1
  obtain ⟨-, hrk, -, -⟩ := Z.aux_le_lem_5633 hc
  have h1 : Z.auxDef_10034 (𝔟.aux_decl_208 (AuxNs4727.const U)) ≤ Z.auxDef_10034 𝔟 := Z.aux_le_lem_1163 (AuxNs4727.aux_le_lem_4915 _ _)
  have h2 : Z.auxDef_10034 (𝔟.aux_decl_208 (AuxNs4727.const U)) ≤ AuxNs4727.const (Z.red U) := by
    rw [← Z.aux_eq_lem_1563]; exact Z.aux_le_lem_1163 (AuxNs4727.aux_le_lem_290 _ _)
  rw [← hrk, ← AuxNs4727.aux_sym_5305 _ hp]
  apply aux_sym_3844.aux_le_lem_1915
  exact le_inf (AuxNs4727.aux_le_lem_53 h1 p) ((AuxNs4727.aux_le_lem_53 h2 p).trans (AuxNs4727.aux_eq_lem_3140 _ p).le)

theorem measure_le_lem_16 {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586) {q : 𝔽 × 𝔽} (hq : q ≠ 0) {p : aux_sym_7243 P × aux_sym_7243 P}
    (hp : p ≠ 0) {y : M.F} {ε b₀ b₁ : ℝ} (hb₀ : ∀ b ≤ b₀, y.step b = ⊤) (hb₁ : ∀ b, b₁ ≤ b → y.step b = ⊥)
    (h_step_28198 : ∀ U ∈ Set.range y.step, aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 q ⊓ U) ≤ (𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 + ε) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 q)) y ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 ((Z.auxDef_10034 𝔟).aux_sym_347 p)) (Z.auxDef_6224 y) + (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal * ε := by
  obtain ⟨-, hrk, -, -⟩ := Z.aux_le_lem_5633 h
  have aux_sym_1515 : val (𝔟.aux_sym_347 q) = val ((Z.auxDef_10034 𝔟).aux_sym_347 p) := by
    rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, AuxNs4727.aux_sym_5305 _ hq, AuxNs4727.aux_sym_5305 _ hp, hrk]
  have hf := aux_sym_6440.AuxNs820.integrable_le_lem_2 (𝔟.aux_sym_347 q) y
  have hg := aux_sym_6440.AuxNs820.integrable_le_lem_2 ((Z.auxDef_10034 𝔟).aux_sym_347 p) (Z.auxDef_6224 y)
  have hi : MeasureTheory.Integrable ((Set.Ioo b₀ b₁).indicator fun _ => ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have aux_sym_2202 : ∀ b, (val (𝔟.aux_sym_347 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.aux_sym_347 q) else 0) ≤
      (val ((Z.auxDef_10034 𝔟).aux_sym_347 p ⊓ (Z.auxDef_6224 y).step b) - if b ≤ 0 then val ((Z.auxDef_10034 𝔟).aux_sym_347 p) else 0) +
        (Set.Ioo b₀ b₁).indicator (fun _ => ε) b := by
    intro b
    rw [Z.aux_sym_4084, aux_sym_1515]
    by_cases hlo : b ≤ b₀
    · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hlo) hb.1
      rw [hb₀ b hlo, Z.aux_sym_8649, inf_top_eq, inf_top_eq, aux_sym_1515, Set.indicator_of_notMem hnot]
      simp
    · by_cases hhi : b₁ ≤ b
      · have hnot : b ∉ Set.Ioo b₀ b₁ := fun hb => (not_lt.2 hhi) hb.2
        rw [hb₁ b hhi, Z.aux_eq_lem_8812, inf_bot_eq, inf_bot_eq, Set.indicator_of_notMem hnot]
        simp [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_zero_lem_1398]
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show b ∈ Set.Ioo b₀ b₁ from ⟨hlo, hhi⟩)]
        have h1 := h_step_28198 (y.step b) ⟨b, rfl⟩
        have h2 := Z.aux_le_lem_4873 h (y.step b) hp
        simp only [aux_sym_3844.aux_eq_lem_4150]
        linarith
  rw [aux_sym_6440.AuxNs820.integral_le_lem_47, aux_sym_6440.AuxNs820.integral_le_lem_47]
  calc ∫ b, (val (𝔟.aux_sym_347 q ⊓ y.step b) - if b ≤ 0 then val (𝔟.aux_sym_347 q) else 0)
      ≤ ∫ b, ((val ((Z.auxDef_10034 𝔟).aux_sym_347 p ⊓ (Z.auxDef_6224 y).step b) -
          if b ≤ 0 then val ((Z.auxDef_10034 𝔟).aux_sym_347 p) else 0) + (Set.Ioo b₀ b₁).indicator (fun _ => ε) b) :=
        MeasureTheory.integral_mono hf (hg.add hi) aux_sym_2202
    _ = _ := by
        rw [MeasureTheory.integral_add hg hi, MeasureTheory.integral_indicator_const _ measurableSet_Ioo]
        simp [MeasureTheory.Measure.real, smul_eq_mul]

theorem sum_le_lem_101 {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) {y : M.F}
    (hy : (Set.range y.step).Finite) : ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (Z.aux_sym_6016 D.aux_sym_228 p) (Z.auxDef_6224 y) := by
  have : Infinite 𝔽 := CharZero.infinite 𝔽
  obtain ⟨b₀, b₁, hb₀, hb₁⟩ := aux_le_lem_3086 hy
  obtain ⟨a₀, ha₀⟩ := D.aux_sym_228.low
  obtain ⟨a₁, ha₁⟩ := D.aux_sym_228.high
  have htop : ∀ a ≤ a₀, D.aux_sym_228.step a = AuxNs4727.const ⊤ := fun a ha =>
    le_antisymm (AuxNs4727.aux_le_lem_9291 _) (ha₀ ▸ D.aux_sym_228.anti ha)
  have hbot : ∀ a, a₁ ≤ a → D.aux_sym_228.step a = AuxNs4727.const ⊥ := fun a ha =>
    le_antisymm (ha₁ ▸ D.aux_sym_228.anti ha) (AuxNs4727.aux_le_lem_10657 _)
  set aux_sym_7932 := (MeasureTheory.volume (Set.Ioo b₀ b₁)).toReal
  set aux_sym_5717 := (MeasureTheory.volume (Set.Ioo a₀ a₁)).toReal
  have h_step_52409 : 0 ≤ aux_sym_5717 := ENNReal.toReal_nonneg
  have h_step_33515 : 0 ≤ aux_sym_7932 := ENNReal.toReal_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (aux_sym_5717 * aux_sym_7932 + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have aux_sym_398 : ∀ᶠ s : OnePoint 𝔽 in Filter.cofinite, ∀ 𝔟 ∈ Set.range D.aux_sym_228.step, ∀ U ∈ Set.range y.step,
      aux_sym_3844.aux_sym_6360 (M := M) (𝔟.aux_sym_347 (aux_sym_10033.aux_sym_283 s) ⊓ U) ≤ (𝔟.aux_decl_208 (AuxNs4727.const U)).aux_sym_332 + ε := by
    rw [Filter.eventually_all_finite D.aux_sym_228.fin]
    rintro 𝔟 ⟨a, rfl⟩
    rw [Filter.eventually_all_finite hy]
    intro U _
    have ht := AuxNs4727.tendsto_nhds_lem_5 (D.aux_sym_228.deg a) (AuxNs4727.aux_eq_zero_lem_212 U).1
    simp only [AuxNs4727.aux_eq_lem_3140] at ht
    exact ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  have : Infinite (OnePoint 𝔽) := Infinite.of_injective _ OnePoint.coe_injective
  obtain ⟨s, hs⟩ := aux_sym_398.exists
  have hps := aux_ne_zero_lem_1121 s
  have h_step_47938 : (Z.auxDef_6224 y).aux_sym_181 = y.aux_sym_181 := (Z.aux_eq_lem_3563 y).1
  have hf := aux_sym_6440.AuxNs820.integrable_le_lem_5 (D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s)) y
  have hg := aux_sym_6440.AuxNs820.integrable_le_lem_5 (Z.aux_sym_6016 D.aux_sym_228 p) (Z.auxDef_6224 y)
  have hi : MeasureTheory.Integrable ((Set.Ioo a₀ a₁).indicator fun _ => aux_sym_7932 * ε) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioo).2 (MeasureTheory.integrableOn_const (by simp))
  have aux_sym_2202 : ∀ a, (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s)).step a)) y - if a ≤ 0 then y.aux_sym_181 else 0) ≤
      (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((Z.aux_sym_6016 D.aux_sym_228 p).step a)) (Z.auxDef_6224 y) - if a ≤ 0 then (Z.auxDef_6224 y).aux_sym_181 else 0) +
        (Set.Ioo a₀ a₁).indicator (fun _ => aux_sym_7932 * ε) a := by
    intro a
    have hr : (Z.aux_sym_6016 D.aux_sym_228 p).step a = (Z.auxDef_10034 (D.aux_sym_228.step a)).aux_sym_347 p := aux_eq_lem_12009 _ p a
    rw [aux_eq_lem_12009, hr, h_step_47938]
    by_cases hlo : a ≤ a₀
    · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hlo) ha.1
      rw [htop a hlo, AuxNs4727.aux_eq_lem_3140, Z.aux_eq_lem_1563, Z.aux_sym_8649, AuxNs4727.aux_eq_lem_3140, Set.indicator_of_notMem hnot,
        aux_sym_6440.AuxNs820.aux_eq_lem_4633, aux_sym_6440.AuxNs820.aux_eq_lem_4633, h_step_47938]
      simp
    · by_cases hhi : a₁ ≤ a
      · have hnot : a ∉ Set.Ioo a₀ a₁ := fun ha => (not_lt.2 hhi) ha.2
        rw [hbot a hhi, AuxNs4727.aux_eq_lem_3140, Z.aux_eq_lem_1563, Z.aux_eq_lem_8812, AuxNs4727.aux_eq_lem_3140, Set.indicator_of_notMem hnot,
          aux_sym_6440.aux_eq_zero_lem_892, aux_sym_6440.aux_eq_zero_lem_892, aux_eq_zero_lem_1076, aux_eq_zero_lem_1076]
        simp
      · push Not at hlo hhi
        rw [Set.indicator_of_mem (show a ∈ Set.Ioo a₀ a₁ from ⟨hlo, hhi⟩)]
        have := Z.measure_le_lem_16 (D.aux_sym_228.deg a) hps hp hb₀ hb₁ (hs _ ⟨a, rfl⟩)
        linarith
  have h_step_7688 : aux_sym_6129 (D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s)) y ≤ aux_sym_6129 (Z.aux_sym_6016 D.aux_sym_228 p) (Z.auxDef_6224 y) + aux_sym_5717 * (aux_sym_7932 * ε) := by
    rw [aux_sym_6440.AuxNs820.integral_lem_11, aux_sym_6440.AuxNs820.integral_lem_11 (Z.aux_sym_6016 D.aux_sym_228 p)]
    calc _ ≤ ∫ a, ((aux_sym_6129 (aux_sym_6440.aux_sym_294 ((Z.aux_sym_6016 D.aux_sym_228 p).step a)) (Z.auxDef_6224 y) -
            if a ≤ 0 then (Z.auxDef_6224 y).aux_sym_181 else 0) + (Set.Ioo a₀ a₁).indicator (fun _ => aux_sym_7932 * ε) a) :=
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

theorem sum_le_lem_154 {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) (y : M.F) :
    ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (Z.aux_sym_6016 D.aux_sym_228 p) (Z.auxDef_6224 y) := by
  have h_step_23599 : LipschitzWith 1 Z.auxDef_6224 :=
    LipschitzWith.of_dist_le_mul fun y z => by simpa using Z.dist_le_lem_162 y z
  have hL : Continuous fun y : M.F => ∑ v, aux_sym_6129 (D.z v) y :=
    continuous_finsetSum _ fun v _ => (aux_lem_29583 (D.z v)).continuous
  have hR : Continuous fun y : M.F => aux_sym_6129 (Z.aux_sym_6016 D.aux_sym_228 p) (Z.auxDef_6224 y) :=
    (aux_lem_29583 _).continuous.comp h_step_23599.continuous
  have hC := isClosed_le hL hR
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (Z.aux_sym_6016 D.aux_sym_228 p) (Z.auxDef_6224 y)} :=
    fun y hy => Z.sum_le_lem_101 D hp hy
  have aux_sym_3246 := (aux_sym_6440.aux_lem_17952.mono hsub).closure_eq
  rw [hC.closure_eq] at aux_sym_3246
  have hy : y ∈ {y : M.F | ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (Z.aux_sym_6016 D.aux_sym_228 p) (Z.auxDef_6224 y)} := by
    rw [aux_sym_3246]; exact Set.mem_univ y
  exact hy

end aux_sym_5890

end aux_sym_9833.Field
