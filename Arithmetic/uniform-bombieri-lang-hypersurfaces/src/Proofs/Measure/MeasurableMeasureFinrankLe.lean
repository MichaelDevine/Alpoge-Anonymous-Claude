import Proofs.Measure.MeasureFilterContinuousEq2
import Proofs.Measure.MeasurableMeasureIntegral44

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs1835

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

omit [TopologicalSpace X] in
private theorem aux_sym_6856 {g h : X → ℝ≥0∞} (hle : ∀ x, g x ≤ h x) : U.aux_sym_127 g ≤ U.aux_sym_127 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hle x

omit [TopologicalSpace X] in
private theorem aux_eq_lem_3022 {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.aux_sym_127 (fun x => c * g x) = c * U.aux_sym_127 g := by
  simp only [aux_sym_2191.aux_sym_127, ENNReal.tsum_mul_left]
  exact lintegral_const_mul' _ _ hc

private theorem norm_le_of_complex_lem_77 (a b : ℂ) : ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖₊ ^ 2 ≤ 2 * (‖a‖₊ ^ 2 + ‖b‖₊ ^ 2) :=
    (pow_le_pow_left₀ zero_le (nnnorm_add_le a b) 2).trans add_sq_le
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

private theorem measurable_norm_of_complex_lem_2 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) [MeasurableSpace U.Ω] [BorelSpace U.Ω]
    {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) {f : X → ℂ} (hf : U.aux_sym_8435 f) :
    Measurable (U.Ω.domRestrict fun x => ‖f x‖ₑ ^ 2 * w x) :=
  (((sh n X U hU).2.2.2.2.2.1 f hf).domRestrict.measurable.enorm.pow_const 2).mul hw.domRestrict.measurable

theorem submodule_eq_lem_29 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) {w : X → ℝ≥0∞} (hw : ContinuousOn w U.Ω) :
    (Submodule.span ℂ (U.aux_decl_58 w) : Set (X → ℂ)) = U.aux_decl_58 w := by
  borelize ↥U.Ω
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨of_complex_lem_225 0, fun _ _ => rfl, by simp [aux_sym_2191.aux_sym_127]⟩
  | add f g _ _ hf hg =>
    refine ⟨aux_lem_9683 hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx], ?_⟩
    calc U.aux_sym_127 (fun x => ‖(f + g) x‖ₑ ^ 2 * w x)
        ≤ U.aux_sym_127 (fun x => 2 * (‖f x‖ₑ ^ 2 * w x + ‖g x‖ₑ ^ 2 * w x)) := aux_sym_6856 fun x => by
          rw [← add_mul, ← mul_assoc]
          exact mul_le_mul_left (norm_le_of_complex_lem_77 _ _) _
      _ = 2 * (U.aux_sym_127 (fun x => ‖f x‖ₑ ^ 2 * w x) + U.aux_sym_127 fun x => ‖g x‖ₑ ^ 2 * w x) := by
          rw [aux_eq_lem_3022 ENNReal.ofNat_ne_top]
          simp only [aux_sym_2191.aux_sym_127, ENNReal.tsum_add]
          rw [lintegral_add_left (measurable_sum_of_ennreal_lem sh hU (measurable_norm_of_complex_lem_2 sh hU hw hf.1))]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.add_lt_top.2 ⟨hf.2.2, hg.2.2⟩)
  | smul c f _ hf =>
    refine ⟨aux_sym_8660 (of_complex_lem_225 c) hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
    simp only [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, mul_assoc]
    rw [aux_eq_lem_3022 hc]
    exact ENNReal.mul_lt_top hc.lt_top hf.2.2

theorem submodule_complex_eq_lem_7 (φ : X → ℝ) : (Submodule.span ℂ (U.aux_decl_379 φ) : Set (X → ℂ)) = U.aux_decl_379 φ := by
  refine Subset.antisymm (fun f hf => ?_) Submodule.subset_span
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf
  | zero => exact ⟨of_complex_lem_225 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨hf, aux_sym_706, C, hC⟩ := hf
    obtain ⟨hg, hg0, D, hD⟩ := hg
    refine ⟨aux_lem_9683 hf hg, fun x hx => by simp [aux_sym_706 x hx, hg0 x hx], 2 * (C + D), fun x hx => ?_⟩
    calc ‖(f + g) x‖ ^ 2 ≤ (‖f x‖ + ‖g x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := add_sq_le
      _ ≤ 2 * (C + D) * Real.exp (φ x) := by linarith [hC x hx, hD x hx]
  | smul c f _ hf =>
    obtain ⟨hf, aux_sym_706, C, hC⟩ := hf
    refine ⟨aux_sym_8660 (of_complex_lem_225 c) hf, fun x hx => by simp [aux_sym_706 x hx], ‖c‖ ^ 2 * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg _)

theorem exp_ennreal_lt_lem (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) :
    U.aux_sym_127 (fun x => ENNReal.ofReal (Real.exp (-((n + 1 : ℝ) * U.α x)))) < ⊤ := by
  have hr : (Module.finrank ℝ (AuxStruct22 n) : ℝ) < 2 * (n + 1) := by
    have : Module.finrank ℝ (AuxStruct22 n) = n * 2 := by simp [Module.finrank_pi_fintype]
    rw [this]
    push_cast
    linarith
  have hint := (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (AuxStruct22 n))) hr).lintegral_lt_top
  refine lt_of_le_of_lt (aux_sym_6856 fun x => ?_) ((integral_le_of_ennreal_nnreal_lem sh hU _).trans_lt
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hint))
  refine ENNReal.ofReal_le_ofReal ?_
  rw [aux_sym_2191.α, ← neg_mul, mul_comm, ← Real.rpow_def_of_pos (lt_of_complex_lem_25 _),
    show -(2 * (n + 1 : ℝ)) / 2 = -(n + 1) by ring]
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.2 (by positivity))
  linarith [norm_le_lem_319 (U.p x)]

end AuxNs1835

open AuxNs1835 in
theorem aux_lem_15414 : auxDef_10564 := by
  intro sh n X _ U hU
  refine ⟨⟨aux_lem_600 hU, aux_lem_161 sh hU, aux_lem_259 hU, ?_⟩,
    fun w hw => submodule_eq_lem_29 sh hU hw, submodule_complex_eq_lem_7, exp_ennreal_lt_lem sh hU⟩
  intro _ _
  obtain ⟨μ, hμ⟩ := measure_eq_lem_13 sh hU
  exact ⟨μ, of_measurable_measure_lem sh hU hμ, of_measurable_measure_lem_5 sh hU hμ,
    fun g hg => ⟨measurable_sum_of_ennreal_lem sh hU hg, hμ g hg⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
