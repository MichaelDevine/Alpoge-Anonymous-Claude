import Proofs.Convex.ConvexMeasureIntegral2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_279
open AuxNs5459 (AuxStruct22)

private lemma aux_sym_6856 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) {g h : X → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    U.aux_sym_127 g ≤ U.aux_sym_127 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

private lemma integral_le_of_measurable_ennreal_lem_2 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) {s : Set (AuxStruct22 n)}
    (hs : MeasurableSet s) (σ : AuxStruct22 n → X) (hσ : ∀ ξ ∈ s, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (g : X → ℝ≥0∞) :
    ∫⁻ ξ in s, g (σ ξ) ≤ U.aux_sym_127 g :=
  calc ∫⁻ ξ in s, g (σ ξ) ≤ ∫⁻ ξ in s, ∑' x : U.aux_sym_124 ξ, g x :=
        setLIntegral_mono' hs fun ξ hξ =>
          ENNReal.le_tsum (f := fun x : U.aux_sym_124 ξ => g x) ⟨σ ξ, (hσ ξ hξ).1, (hσ ξ hξ).2⟩
    _ ≤ U.aux_sym_127 g := setLIntegral_le_lintegral _ _

private lemma norm_ennreal_eq_of_complex_lem (a : ℂ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma norm_exp_le_of_complex_lem_8 {l : ℂ} {φ K : ℝ} (hl : l ≠ 0) (h : |φ - Real.log (‖l‖ ^ 2)| ≤ K) :
    (‖l‖ ^ 2)⁻¹ ≤ Real.exp K * Real.exp (-φ) ∧ ‖l‖ ^ 2 ≤ Real.exp K * Real.exp φ := by
  have hpos : 0 < ‖l‖ ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)

theorem aux_lem_15966 : auxDef_11342 := by
  intro aux_sym_8186 mean n X _ U T φ hU hT hφ hl
  obtain ⟨l, h_step_42921, K, hK⟩ := hl
  refine ⟨Real.exp (2 * K), (Real.exp_pos _).le, ?_⟩
  intro X' _ π e f M h_step_10285 ρ τ hπ hf hM hρ h_step_48321 aux_sym_8159 hτ h_step_18506
  obtain ⟨h_step_6588, -, hι⟩ := hT
  have hVs : T.V.mvpolyEvalDef_9 := h_step_6588.1
  have h_step_8528 : T.V.aux_sym_8435 T.J := h_step_6588.2.2.2.2.1.1
  have h_step_9750 : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := h_step_6588.2.2.2.2.2.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, h_step_54887, -⟩ := h_step_6588.2.2.1
    intro x hx
    rw [h_step_54887] at hx
    exact hx.1
  obtain ⟨-, h_step_6581, -, h_step_42243, -⟩ := (aux_sym_8186.change n X U T.V T.J hU h_step_6588).2.2.2 X' π e hπ
  set S := {ζ ∈ aux_decl_80 h_step_10285 ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0}
  have hS : S = aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94 := by
    ext ζ
    exact ⟨fun h => ⟨h.1, aux_sym_8159 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have h_step_50624 : MeasurableSet S := hS ▸ hτ.1.measurableSet
  set F : AuxStruct22 n → ℂ := fun ζ => f (τ ζ) / (T.J (T.ι ζ) * l ζ) with h_step_29193
  have hden : ∀ ζ ∈ T.aux_sym_94, T.J (T.ι ζ) * l ζ ≠ 0 := fun ζ hζ =>
    mul_ne_zero (h_step_9750 _ (hι.2.2 ζ hζ).1) (hK ζ hζ).1
  have h_step_55963 : DifferentiableOn ℂ F S := by
    rw [hS]
    have hfτ : DifferentiableOn ℂ (f ∘ τ) (aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94) := h_step_6581 f hf _ _ hτ
    have h_step_11479 : DifferentiableOn ℂ (T.J ∘ T.ι) T.aux_sym_94 := h_step_8528 _ _ hι
    refine (hfτ.mul (((h_step_11479.mono inter_subset_right).mul (h_step_42921.mono inter_subset_right)).inv
      fun ζ hζ => hden ζ hζ.2)).congr fun ζ _ => ?_
    simp [h_step_29193, div_eq_mul_inv]
  have h_step_25964 := mean n h_step_10285 ρ T.V.Δ F hρ h_step_48321.2 h_step_55963
  set g : X' → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f z / T.J (π z)‖ ^ 2 * Real.exp (-φ (π z))) with h_step_45057
  have h_step_38609 : ∀ z ∈ π ⁻¹' T.V.Ω, ContinuousAt π z := fun z hz => hπ.1.continuousAt (hVU hz)
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) :=
    (aux_sym_8186.aux_sym_8886 n X' (U.pull π) (aux_sym_8186.cover n X X' U π e hU.1 hπ).1).2.2.2.2.2.1 f hf
  have h_step_21458 : ContinuousOn T.J T.V.Ω := (aux_sym_8186.aux_sym_8886 n X T.V hVs).2.2.2.2.2.1 T.J h_step_8528
  have h_step_12807 : ContinuousOn (fun z => T.J (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (h_step_21458 (π z) hz).comp (h_step_38609 z hz).continuousWithinAt fun _ hw => hw
  have h_step_36650 : ContinuousOn (fun z => φ (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (hφ (π z) (hVU hz)).comp (h_step_38609 z hz).continuousWithinAt fun _ hw => hVU hw
  have aux_sym_8786 : ContinuousOn g (π ⁻¹' T.V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((((hfc.mono (preimage_mono hVU)).div h_step_12807 fun z hz => h_step_9750 _ hz).norm.pow 2).mul h_step_36650.neg.rexp)
  have hFg : ∀ ζ ∈ S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K) * g (τ ζ) := by
    intro ζ hζ
    have hζ' : ζ ∈ aux_decl_80 h_step_10285 ρ ∩ T.aux_sym_94 := hS ▸ hζ
    have h_step_27666 := (hK ζ hζ'.2).1
    rw [norm_ennreal_eq_of_complex_lem, h_step_45057, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simp only [h_step_29193, h_step_18506 ζ hζ']
    rw [← div_div, norm_div (f (τ ζ) / _), div_pow, div_eq_mul_inv]
    calc ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (‖l ζ‖ ^ 2)⁻¹
        ≤ ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (Real.exp K * Real.exp (-φ (T.ι ζ))) :=
          mul_le_mul_of_nonneg_left (norm_exp_le_of_complex_lem_8 h_step_27666 (hK ζ hζ'.2).2).1 (by positivity)
      _ = Real.exp K * (‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * Real.exp (-φ (T.ι ζ))) := by ring
  have h_step_56129 : (T.V.pull π).aux_sym_127 g ≤ M := by
    rw [h_step_42243 g aux_sym_8786]
    refine le_trans (aux_sym_6856 _ fun z => ?_) hM
    rw [norm_ennreal_eq_of_complex_lem, norm_ennreal_eq_of_complex_lem, h_step_45057, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h_step_35628 : T.J (π z) = 0
    · rw [h_step_35628, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [← mul_assoc, norm_div, div_pow, mul_div_cancel₀ _ (by positivity)]
  have hint : ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K * M) := by
    calc ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ∫⁻ ζ in S, ENNReal.ofReal (Real.exp K) * g (τ ζ) := setLIntegral_mono' h_step_50624 hFg
      _ = ENNReal.ofReal (Real.exp K) * ∫⁻ ζ in S, g (τ ζ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp K) * M := by
          gcongr
          exact (integral_le_of_measurable_ennreal_lem_2 (T.V.pull π) h_step_50624 τ (hS ▸ hτ.2.2) g).trans h_step_56129
      _ = ENNReal.ofReal (Real.exp K * M) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
  have hA : ‖F h_step_10285‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ Real.exp K * M :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h_step_25964.trans hint)
  have aux_sym_7560 := (norm_exp_le_of_complex_lem_8 (hK h_step_10285 h_step_48321).1 (hK h_step_10285 h_step_48321).2).2
  have hfeq : ‖f (τ h_step_10285)‖ ^ 2 = ‖F h_step_10285‖ ^ 2 * (‖T.J (T.ι h_step_10285)‖ ^ 2 * ‖l h_step_10285‖ ^ 2) := by
    have : f (τ h_step_10285) = F h_step_10285 * (T.J (T.ι h_step_10285) * l h_step_10285) := (div_mul_cancel₀ _ (hden h_step_10285 h_step_48321)).symm
    rw [this, norm_mul, norm_mul, mul_pow, mul_pow]
  calc ‖f (τ h_step_10285)‖ ^ 2 * ∏ i, ρ i ^ 2 = (‖F h_step_10285‖ ^ 2 * ∏ i, ρ i ^ 2) * (‖T.J (T.ι h_step_10285)‖ ^ 2 * ‖l h_step_10285‖ ^ 2) := by
        rw [hfeq]; ring
    _ ≤ (Real.exp K * M) * (‖T.J (T.ι h_step_10285)‖ ^ 2 * (Real.exp K * Real.exp (φ (T.ι h_step_10285)))) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left aux_sym_7560 (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (2 * K) * M * Real.exp (φ (T.ι h_step_10285)) * ‖T.J (T.ι h_step_10285)‖ ^ 2 := by
        rw [show 2 * K = K + K by ring, Real.exp_add]; ring

end aux_sym_5167.aux_sym_7962.aux_sym_279
