module

public import Proofs.Measure.MeasureIntegralTendsto6
import Proofs.Measure.MeasureIntegrableIntegralLe71

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

namespace AuxNs2646
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1} (L : AuxNs2646 M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem aux_eq_lem_6544 (s : K) (ξ : aux_sym_6440 L.S) (a : ℝ) :
    (L.aux_sym_7362 s ξ).step a = L.ev s (ξ.step a) := rfl
theorem aux_eq_lem_8088 (s : K) (x : M.F) : L.aux_sym_7362 s (L.aux_decl_623 x) = x := by
  exact aux_sym_6440.ext (funext fun a => L.fld_2068 s _)
theorem aux_eq_zero_lem_672 (x : M.F) : L.integralEnnrealNnrealDef (L.aux_decl_623 x) = 0 := by
  simp [integralEnnrealNnrealDef, aux_decl_623, L.aux_sym_6204]
private theorem aux_eq_zero_lem_1138 (s : K) : L.aux_sym_7362 s 0 = 0 := by
  exact aux_sym_6440.aux_eq_zero_lem_473 _ _ _
private theorem aux_eq_zero_lem_1213 : L.integralEnnrealNnrealDef 0 = 0 := by
  simp [integralEnnrealNnrealDef, aux_sym_6440.aux_sym_8603, apply_ite L.dg, L.aux_lem_30865.top, L.aux_lem_30865.bot]
theorem eq_of_nnreal_lem_328 (s : K) (c : ℝ≥0) (ξ : aux_sym_6440 L.S) : L.aux_sym_7362 s (c • ξ) = c • L.aux_sym_7362 s ξ := by
  exact aux_sym_6440.eq_of_nnreal_lem_495 _ _ _ c ξ
theorem aux_eq_lem_14614 (s : K) (c : ℝ) (ξ : aux_sym_6440 L.S) :
    L.aux_sym_7362 s (ξ.aux_sym_366 c) = (L.aux_sym_7362 s ξ).aux_sym_366 c := rfl
theorem aux_eq_lem_11046 (s : K) (ξ : aux_sym_6440 L.S) : aux_sym_2804 (L.aux_sym_7362 s ξ) = aux_sym_2804 ξ := by
  exact (aux_sym_6440.aux_le_lem_396 _ _ _ ξ ξ).2
private theorem aux_le_lem_4621 (s : K) (ξ ζ : aux_sym_6440 L.S) : aux_sym_6129 ξ ζ ≤ aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) := by
  exact (aux_sym_6440.aux_le_lem_396 _ _ _ ξ ζ).1
theorem dist_le_lem_216 (s : K) (ξ ζ : aux_sym_6440 L.S) : dist (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) ≤ dist ξ ζ := by
  have h := (aux_sym_6440.aux_lem_22837 (L.ev s) (L.aux_sym_4922 s) (L.aux_sym_5272 s)).dist_le_mul ξ ζ
  rw [NNReal.coe_one, one_mul] at h
  exact h
theorem aux_iff_lem_856 (s : K) {ξ : aux_sym_6440 L.S} : aux_sym_740 (L.aux_sym_7362 s ξ) R ↔ aux_sym_740 ξ R := by
  have top : ∀ x, L.ev s x = ⊤ ↔ x = ⊤ := fun x =>
    ⟨fun h => aux_sym_7861.aux_eq_lem_10454 (by
      rw [← L.aux_sym_4922 s x, h, L.fld_826, ← hM]; exact le_rfl),
      fun h => h ▸ L.aux_sym_5272 s⟩
  have bot : ∀ x, L.ev s x = ⊥ ↔ x = ⊥ := fun x =>
    ⟨fun h => aux_sym_7861.aux_eq_lem_16269 (le_of_eq (by rw [← L.aux_sym_4922 s x, h, aux_sym_7861.val_bot])),
      fun h => h ▸ L.aux_eq_lem_16295 s⟩
  simp only [aux_sym_740, aux_sym_7362, aux_sym_6440.aux_sym_824, top, bot]
theorem eq_of_nnreal_lem_61 (c : ℝ≥0) (ξ : aux_sym_6440 L.S) : L.integralEnnrealNnrealDef (c • ξ) = c * L.integralEnnrealNnrealDef ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [aux_sym_10020.zero_smul', aux_eq_zero_lem_1213, ENNReal.coe_zero, zero_mul]
  · simp only [integralEnnrealNnrealDef, aux_sym_6440.aux_sym_10291 hc, div_eq_inv_mul]
    rw [← lintegral_map (L.aux_lem_30865.measurable_lem_62 ξ) (measurable_const_mul ((c : ℝ)⁻¹)),
      Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hc)), lintegral_smul_measure,
      inv_inv, abs_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul]
theorem aux_eq_lem_5930 (c : ℝ) (ξ : aux_sym_6440 L.S) : L.integralEnnrealNnrealDef (ξ.aux_sym_366 c) = L.integralEnnrealNnrealDef ξ := by
  simp only [integralEnnrealNnrealDef, aux_sym_6440.aux_sym_3903]
  exact lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c
theorem aux_le_lem_5402 {ξ ζ : aux_sym_6440 L.S} (hξ : aux_sym_740 ξ R) (hζ : aux_sym_740 ζ R) :
    L.integralEnnrealNnrealDef (ξ ⊞₂ ζ) ≤ L.integralEnnrealNnrealDef ξ + L.integralEnnrealNnrealDef ζ := by
  exact L.aux_lem_30865.integral_le_lem_19 L.fld_826 hξ hζ
private theorem sum_le_of_finset_lem_34 {ξ : aux_sym_6440 L.S} (hR : 0 ≤ R) (hξ : aux_sym_740 ξ R) (h₁ : L.integralEnnrealNnrealDef ξ ≠ ∞)
    {y : L.S} (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (L.ev s y)) (L.aux_sym_7362 s ξ) - aux_sym_6129 (aux_sym_6440.aux_sym_294 y) ξ) ≤
      (L.integralEnnrealNnrealDef ξ).toReal + 2 * R * (L.dg y).toReal := by
  have e : ∀ s ∈ T, aux_sym_6129 (aux_sym_6440.aux_sym_294 (L.ev s y)) (L.aux_sym_7362 s ξ) - aux_sym_6129 (aux_sym_6440.aux_sym_294 y) ξ =
      ∫ a in -R..R, L.aux_sym_7170 s (ξ.step a) y := by
    intro s _
    rw [aux_sym_10020.aux_sym_876 (aux_sym_6440.aux_sym_294 (L.ev s y)), aux_sym_10020.aux_sym_876 (aux_sym_6440.aux_sym_294 y),
      ((L.aux_iff_lem_856 s).2 hξ).aux_eq_lem_11018 hR, hξ.aux_eq_lem_11018 hR, L.aux_sym_4922, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (measure_lem_11 (L.aux_sym_7362 s ξ) (L.ev s y) _ _)
        (measure_lem_11 ξ y _ _)]
    rfl
  have hl : ∀ s ∈ T, IntervalIntegrable (fun a => L.aux_sym_7170 s (ξ.step a) y) volume (-R) R :=
    fun s _ => (measure_lem_11 (L.aux_sym_7362 s ξ) (L.ev s y) _ _).sub
      (measure_lem_11 ξ y _ _)
  rw [Finset.sum_congr rfl e,
    ← intervalIntegral.integral_finset_sum (f := fun s a => L.aux_sym_7170 s (ξ.step a) y) hl]
  calc _ ≤ ∫ a in -R..R, ((L.dg (ξ.step a)).toReal + (L.dg y).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hl s hs).1,
            integrable_finset_sum T fun s hs => (hl s hs).2⟩
          ((integrable_lem_21 h₁).intervalIntegrable.add intervalIntegrable_const) ?_
        filter_upwards [aux_ne_lem_215 h₁] with a ha
        have := sum_le_of_finset_lem_36 ha hy T
        linarith [ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊔ y)),
          ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊓ y))]
    _ = _ := by
      rw [intervalIntegral.integral_add (integrable_lem_21 h₁).intervalIntegrable
        intervalIntegrable_const, integral_eq_lem_31 hξ h₁, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
theorem sum_le_of_finset_lem_31 {ξ ζ : aux_sym_6440 L.S} (hR : 0 ≤ R) (hξ : aux_sym_740 ξ R) (hζ : aux_sym_740 ζ R)
    (h₁ : L.integralEnnrealNnrealDef ξ ≠ ∞)
    (h₂ : L.integralEnnrealNnrealDef ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) - aux_sym_6129 ξ ζ) ≤
      2 * R * ((L.integralEnnrealNnrealDef ξ).toReal + (L.integralEnnrealNnrealDef ζ).toReal) := by
  have e : ∀ s ∈ T, aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) - aux_sym_6129 ξ ζ = ∫ a in -R..R,
      (aux_sym_6129 (aux_sym_6440.aux_sym_294 ((L.aux_sym_7362 s ξ).step a)) (L.aux_sym_7362 s ζ) - aux_sym_6129 (aux_sym_6440.aux_sym_294 (ξ.step a)) ζ) := by
    intro s _
    have hs := (L.aux_iff_lem_856 s).2 hξ
    rw [aux_sym_6440.integral_eq_lem_85 hR hs.1 hs.2, aux_sym_6440.integral_eq_lem_85 hR hξ.1 hξ.2,
      intervalIntegral.integral_sub (aux_sym_6440.measure_lem_19 _ _ _ _)
        (aux_sym_6440.measure_lem_19 ξ ζ _ _),
      show (L.aux_sym_7362 s ζ).aux_sym_181 = ζ.aux_sym_181 from aux_sym_6440.aux_eq_lem_4859 _ _ _ ζ]
    ring
  have hi : ∀ s ∈ T, IntervalIntegrable (fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 ((L.aux_sym_7362 s ξ).step a)) (L.aux_sym_7362 s ζ) -
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (ξ.step a)) ζ) volume (-R) R := fun s _ =>
    (aux_sym_6440.measure_lem_19 _ _ _ _).sub (aux_sym_6440.measure_lem_19 _ _ _ _)
  rw [Finset.sum_congr rfl e, ← intervalIntegral.integral_finset_sum (f := fun s a =>
    aux_sym_6129 (aux_sym_6440.aux_sym_294 ((L.aux_sym_7362 s ξ).step a)) (L.aux_sym_7362 s ζ) - aux_sym_6129 (aux_sym_6440.aux_sym_294 (ξ.step a)) ζ) hi]
  calc _ ≤ ∫ a in -R..R, ((L.integralEnnrealNnrealDef ζ).toReal + 2 * R * (L.dg (ξ.step a)).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hi s hs).1,
            integrable_finset_sum T fun s hs => (hi s hs).2⟩
          (intervalIntegrable_const.add ((integrable_lem_21 h₁).intervalIntegrable.const_mul _)) ?_
        filter_upwards [aux_ne_lem_215 h₁] with a ha using L.sum_le_of_finset_lem_34 hR hζ h₂ ha T
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((integrable_lem_21 h₁).intervalIntegrable.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_eq_lem_31 hξ h₁, smul_eq_mul]
      ring
theorem aux_le_lem_10466 {ξ ζ : aux_sym_6440 L.S} (hν : AuxNs96 ν π) (hR : 0 ≤ R) (hξ : aux_sym_740 ξ R)
    (hζ : aux_sym_740 ζ R)
    (h₁ : L.integralEnnrealNnrealDef ξ ≠ ∞) (h₂ : L.integralEnnrealNnrealDef ζ ≠ ∞) :
    (𝔼 i, (aux_sym_6129 (L.aux_sym_7362 (ν i) ξ) (L.aux_sym_7362 (ν i) ζ) - aux_sym_6129 ξ ζ)) ≤
      π * (2 * R * ((L.integralEnnrealNnrealDef ξ).toReal + (L.integralEnnrealNnrealDef ζ).toReal)) := by
  exact hν.le_of_finset_sum_lem (f := fun s => aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) - aux_sym_6129 ξ ζ)
    (fun s => sub_nonneg.2 (L.aux_le_lem_4621 s ξ ζ)) fun T => L.sum_le_of_finset_lem_31 hR hξ hζ h₁ h₂ T
theorem dist_le_lem_80 (s : K) (ξ ζ : aux_sym_6440 L.S) : dist (L.aux_sym_7362 s (ξ ⊞₂ ζ)) (L.aux_sym_7362 s ξ ⊞₂ L.aux_sym_7362 s ζ) ^ 2 ≤
    2 * (aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) - aux_sym_6129 ξ ζ) := by
  have h1 := aux_sym_10020.aux_lem_27896 (L.aux_sym_7362 s (ξ ⊞₂ ζ)) (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ)
  have h2 := L.aux_le_lem_4621 s (ξ ⊞₂ ζ) ξ
  have h3 := L.aux_le_lem_4621 s (ξ ⊞₂ ζ) ζ
  have h4 := aux_sym_10020.aux_lem_27896 ξ ξ ζ
  have h5 := aux_sym_10020.aux_lem_27896 ζ ξ ζ
  rw [aux_sym_10020.aux_sym_876 (ξ ⊞₂ ζ)] at h2 h3
  rw [aux_sym_10020.aux_sym_2604] at h4 h5
  rw [aux_sym_10020.aux_sym_876 ζ ξ] at h5
  rw [aux_sym_10020.dist_lem, L.aux_eq_lem_11046, aux_sym_10020.aux_eq_lem_15214, aux_sym_10020.aux_eq_lem_15214, L.aux_eq_lem_11046, L.aux_eq_lem_11046]
  linarith

private theorem aux_eq_lem_2675 (z : ι → M.F) (ξ : aux_sym_6440 L.S) :
    L.aux_decl_845 ν ϑ z ξ = (𝔼 i, aux_sym_2804 (z i) ^ 2) / 2 - L.auxDef_5392 ν ϑ z ξ + aux_sym_2804 ξ ^ 2 / 2 := by
  simp only [aux_decl_845, auxDef_5392, aux_sym_10020.dist_lem, aux_eq_lem_11046, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring
private theorem aux_iff_lem_57 {z : ι → M.F} {ξ : aux_sym_6440 L.S} : L.AuxNs83 ν ϑ z ξ ↔ L.integralEnnrealNnrealDef ξ ≠ ∞ ∧
    ∀ ζ, L.integralEnnrealNnrealDef ζ ≠ ∞ → L.auxDef_5392 ν ϑ z ζ - aux_sym_6129 ζ ξ ≤ L.auxDef_5392 ν ϑ z ξ - aux_sym_2804 ξ ^ 2 := by
  simp only [AuxNs83, aux_eq_lem_2675, aux_sym_10020.dist_lem]
  refine and_congr_right fun _ => forall_congr' fun ζ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith
private theorem aux_eq_lem_4633 {L : Type*} [aux_sym_7861 L] (x : aux_sym_6440 L) : aux_sym_6129 (aux_sym_6440.aux_sym_294 ⊤) x = x.aux_sym_181 := by
  rw [aux_sym_6440.aux_eq_lem_4087, aux_sym_6440.aux_eq_lem_2372, one_mul]
private theorem measure_lem_6 (s : K) (ξ : aux_sym_6440 L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => aux_sym_6129 y (aux_sym_6440.aux_sym_294 (L.ev s (ξ.step c)))) volume a b := by
  simp only [aux_sym_10020.aux_sym_876 y]
  exact aux_sym_6440.measure_lem_19 (L.aux_sym_7362 s ξ) y a b
omit [Nonempty ι] in
private theorem measure_lem_10 (z : ι → M.F) (ξ : aux_sym_6440 L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.aux_sym_5829 ν z (ξ.step c)) volume a b := by
  simp only [aux_sym_5829, Finset.expect_eq_sum_div_card]
  exact IntervalIntegrable.div_const
    ⟨integrable_finset_sum _ fun i _ => (L.measure_lem_6 (ν i) ξ (z i) a b).1,
      integrable_finset_sum _ fun i _ => (L.measure_lem_6 (ν i) ξ (z i) a b).2⟩ _
omit [Nonempty ι] in
private theorem integral_eq_lem_49 (z : ι → M.F) {ξ : aux_sym_6440 L.S} (hR : 0 ≤ R) (hξ : aux_sym_740 ξ R)
    (h : L.integralEnnrealNnrealDef ξ ≠ ∞) : L.auxDef_5392 ν ϑ z ξ = -R * L.aux_sym_5829 ν z ⊤ +
      ∫ a in -R..R, (L.aux_sym_5829 ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have e1 : ∀ i, aux_sym_6129 (z i) (L.aux_sym_7362 (ν i) ξ) = -R * aux_sym_6129 (z i) (aux_sym_6440.aux_sym_294 (L.ev (ν i) ⊤)) +
      ∫ a in -R..R, aux_sym_6129 (z i) (aux_sym_6440.aux_sym_294 (L.ev (ν i) (ξ.step a))) := fun i => by
    have hi := (L.aux_iff_lem_856 (ν i)).2 hξ
    rw [aux_sym_10020.aux_sym_876 (z i) (L.aux_sym_7362 (ν i) ξ), aux_sym_6440.integral_eq_lem_85 hR hi.1 hi.2, L.aux_sym_5272,
      aux_sym_10020.aux_sym_876 (z i) (aux_sym_6440.aux_sym_294 ⊤), aux_eq_lem_4633]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => aux_sym_10020.aux_sym_876 _ _
  have aux_sym_9320 : ∫ a in -R..R, L.aux_sym_5829 ν z (ξ.step a) =
      𝔼 i, ∫ a in -R..R, aux_sym_6129 (z i) (aux_sym_6440.aux_sym_294 (L.ev (ν i) (ξ.step a))) := by
    simp only [aux_sym_5829, Finset.expect_eq_sum_div_card, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_finset_sum fun i _ =>
      L.measure_lem_6 (ν i) ξ (z i) _ _]
  rw [intervalIntegral.integral_sub (L.measure_lem_10 z ξ _ _)
      ((integrable_lem_21 h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_eq_lem_31 hξ h, aux_sym_9320]
  simp only [auxDef_5392, aux_sym_5829, e1, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring
omit [Nonempty ι] in
private theorem le_of_nnreal_lem_154 (aux_sym_4395 : 0 ≤ ϑ) {z : ι → M.F} {h : aux_sym_6440 L.S}
    (H : ∀ (ζ : aux_sym_6440 L.S) (A : ℝ≥0), aux_sym_740 ζ A → L.integralEnnrealNnrealDef ζ ≠ ∞ → L.auxDef_5392 ν ϑ z ζ ≤ aux_sym_6129 h ζ)
    {ζ : aux_sym_6440 L.S}
    (hζ : L.integralEnnrealNnrealDef ζ ≠ ∞) : L.auxDef_5392 ν ϑ z ζ ≤ aux_sym_6129 h ζ := by
  have hc : Continuous fun x => (𝔼 i, aux_sym_6129 (z i) (L.aux_sym_7362 (ν i) x)) - aux_sym_6129 h x := by
    simp only [Finset.expect_eq_sum_div_card]
    exact ((continuous_finset_sum _ fun i _ => (continuous_lem_206 (z i)).comp
      (aux_sym_6440.aux_lem_22837 _ _ _).continuous).div_const _).sub (continuous_lem_206 h)
  have := le_of_tendsto' ((hc.tendsto ζ).comp (aux_sym_6440.tendsto_nhds_lem_256 ζ)) fun A =>
    show _ ≤ ϑ * (L.integralEnnrealNnrealDef ζ).toReal by
      have hA := H (ζ.aux_decl_133 A) A (aux_sym_740.aux_decl_133 A ζ) (ne_top_of_le_ne_top hζ (le_of_nnreal_lem_79 A ζ))
      simp only [auxDef_5392] at hA
      dsimp only [Function.comp_apply]
      nlinarith [mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (le_of_nnreal_lem_79 A ζ)) aux_sym_4395]
  simp only [auxDef_5392]
  linarith
theorem aux_lem_249 (hν : AuxNs96 ν π) (aux_sym_4395 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, aux_sym_740 (z i) R) : ∃ ξ, L.AuxNs83 ν ϑ z ξ ∧ aux_sym_740 ξ R := by
  obtain ⟨h, hR', hle, heq⟩ := L.aux_le_lem_10468 hν aux_sym_4395 hR hπ hz
  have hint : IntervalIntegrable (fun a => (L.dg (h.step a)).toReal) volume (-R) R :=
    (((L.measure_lem_10 z h _ _).sub (aux_sym_6440.measure_lem_19 h h _ _)).div_const
      ϑ).congr fun a _ => by
        rw [← (heq a).2, sub_sub_cancel, mul_div_cancel_left₀ _ aux_sym_4395.ne']
  have hfin : L.integralEnnrealNnrealDef h ≠ ∞ := ne_of_measure_lem hR' (fun a => (heq a).1) hint
  have top : L.aux_sym_5829 ν z ⊤ = h.aux_sym_181 := by
    have := (heq (-R)).2
    rwa [hR'.1, L.aux_lem_30865.top, ENNReal.toReal_zero, mul_zero, sub_zero, aux_eq_lem_4633] at this
  have self : L.auxDef_5392 ν ϑ z h = aux_sym_2804 h ^ 2 := by
    rw [L.integral_eq_lem_49 z hR hR' hfin, ← aux_sym_10020.aux_sym_2604, aux_sym_6440.integral_eq_lem_85 hR hR'.1 hR'.2, top]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => (heq a).2
  refine ⟨h, L.aux_iff_lem_57.2 ⟨hfin, fun ζ hζ => ?_⟩, hR'⟩
  rw [self, sub_self, sub_nonpos, aux_sym_10020.aux_sym_876]
  refine L.le_of_nnreal_lem_154 aux_sym_4395.le (fun ζ A hA hfA => ?_) hζ
  rw [L.integral_eq_lem_49 z A.coe_nonneg hA hfA, aux_sym_10020.aux_sym_876,
    aux_sym_6440.integral_eq_lem_85 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae (neg_le_self A.coe_nonneg)
    ((L.measure_lem_10 z ζ _ _).sub
      ((integrable_lem_21 hfA).intervalIntegrable.const_mul ϑ))
    (aux_sym_6440.measure_lem_19 ζ h _ _) ?_)
  filter_upwards [aux_ne_lem_215 hfA] with a ha using hle _ ha
variable {L} {z z' : ι → M.F} {ξ aux_sym_444 : aux_sym_6440 L.S}

theorem AuxNs83.aux_eq_lem_5323 (h : L.AuxNs83 ν ϑ z ξ) : L.auxDef_5392 ν ϑ z ξ = aux_sym_2804 ξ ^ 2 := by
  obtain ⟨hf, H⟩ := L.aux_iff_lem_57.1 h
  have h0 := H 0 (by simp [aux_eq_zero_lem_1213])
  have h2 := H ((2 : ℝ≥0) • ξ) (by simp [eq_of_nnreal_lem_61, ENNReal.mul_eq_top, hf])
  simp only [auxDef_5392, aux_eq_zero_lem_1138, eq_of_nnreal_lem_328, aux_eq_zero_lem_1213, eq_of_nnreal_lem_61, aux_sym_10020.aux_eq_zero_lem_235, aux_sym_10020.aux_eq_zero_lem_1076,
    aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.aux_sym_1725, aux_sym_10020.aux_sym_2604, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_zero, ← Finset.mul_expect, Finset.expect_const_zero, NNReal.coe_ofNat] at h0 h2 ⊢
  linarith
theorem AuxNs83.aux_le_lem_8812 (h : L.AuxNs83 ν ϑ z ξ) {ζ : aux_sym_6440 L.S} (hζ : L.integralEnnrealNnrealDef ζ ≠ ∞) :
    L.auxDef_5392 ν ϑ z ζ ≤ aux_sym_6129 ζ ξ := by
  have H := (L.aux_iff_lem_57.1 h).2 ζ hζ
  rw [h.aux_eq_lem_5323] at H
  linarith
theorem AuxNs83.aux_le_lem_1123 (h : L.AuxNs83 ν ϑ z ξ) : L.aux_decl_845 ν ϑ z ξ ≤ (𝔼 i, aux_sym_2804 (z i) ^ 2) / 2 := by
  rw [L.aux_eq_lem_2675 z ξ, h.aux_eq_lem_5323]
  linarith [sq_nonneg (aux_sym_2804 ξ)]
theorem AuxNs83.aux_sym_10973 (h : L.AuxNs83 ν ϑ z ξ) (h' : L.AuxNs83 ν ϑ z' aux_sym_444) :
    dist ξ aux_sym_444 ≤ 𝔼 i, dist (z i) (z' i) := by
  have e1 := h.aux_le_lem_8812 h'.1
  have e2 := h.aux_eq_lem_5323
  have aux_sym_7858 := h'.aux_le_lem_8812 h.1
  have aux_sym_755 := h'.aux_eq_lem_5323
  simp only [auxDef_5392] at e1 e2 aux_sym_7858 aux_sym_755
  have q := Finset.expect_le_expect (s := Finset.univ) fun i _ =>
    (aux_sym_10020.dist_le_lem_38 (z i) (z' i) (L.aux_sym_7362 (ν i) ξ) (L.aux_sym_7362 (ν i) aux_sym_444)).trans
      (mul_le_mul_of_nonneg_left (L.dist_le_lem_216 (ν i) ξ aux_sym_444) dist_nonneg)
  rw [← Finset.expect_mul] at q
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib] at q
  have d := aux_sym_10020.dist_lem ξ aux_sym_444
  rw [aux_sym_10020.aux_sym_876 aux_sym_444 ξ] at e1
  have key : dist ξ aux_sym_444 ^ 2 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ aux_sym_444 := by linarith
  rcases (dist_nonneg : 0 ≤ dist ξ aux_sym_444).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.expect_nonneg fun i _ => dist_nonneg
  · nlinarith

omit [Infinite K] in
private theorem dist_eq_lem_36 (φ : M.toAuxStruct26.Hom M.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
    (x y : M.F) : dist (aux_sym_3844.aux_decl_926 φ hφ x) (aux_sym_3844.aux_decl_926 φ hφ y) = dist x y := by
  exact (aux_sym_3844.aux_lem_16599 φ hφ).dist_eq x y
private theorem aux_lem_240 (L : AuxNs2646 M hM) (φ : M.toAuxStruct26.Hom M.toAuxStruct26)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A) :
    ∃ Ψ : aux_sym_6440 L.S → aux_sym_6440 L.S, Isometry Ψ ∧
      (∀ ζ s, L.aux_sym_7362 s (Ψ ζ) = aux_sym_3844.aux_decl_926 φ (hφ Unit) (L.aux_sym_7362 s ζ)) ∧
      (∀ ζ, L.integralEnnrealNnrealDef (Ψ ζ) ≤ L.integralEnnrealNnrealDef ζ) ∧ ∀ ζ R, aux_sym_740 ζ R → aux_sym_740 (Ψ ζ) R := by
  obtain ⟨ψ, aux_sym_6589, aux_sym_398, aux_sym_4448⟩ := L.push φ hφ
  refine ⟨aux_sym_6440.aux_decl_211 ⟨ψ, OrderHomClass.mono ψ⟩ aux_sym_6589 (map_top ψ),
    aux_sym_6440.aux_lem_12860 _ _ _ (fun a b => map_inf ψ a b), fun ζ s => ?_,
    fun ζ => lintegral_mono fun a => aux_sym_4448 (ζ.step a), fun ζ R hζ => ⟨?_, fun a ha => ?_⟩⟩
  · exact aux_sym_6440.ext (funext fun a => aux_sym_398 s _)
  · show ψ (ζ.step (-R)) = ⊤
    simp [hζ.1]
  · show ψ (ζ.step a) = ⊥
    simp [hζ.2 a ha]
theorem aux_le_lem_6265 (L : AuxNs2646 M hM) (φ φ' : M.toAuxStruct26.Hom M.toAuxStruct26)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) (φ'.app ι A) = aux_sym_3844.aux_sym_6360 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : aux_sym_6440 L.S → aux_sym_6440 L.S, Isometry Ψ ∧
      (∀ ζ s, L.aux_sym_7362 s (Ψ ζ) = aux_sym_3844.aux_decl_926 φ (hφ Unit) (L.aux_sym_7362 s ζ)) ∧
      (∀ ζ, L.integralEnnrealNnrealDef (Ψ ζ) ≤ L.integralEnnrealNnrealDef ζ) ∧ (∀ ζ R, aux_sym_740 ζ R → aux_sym_740 (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : aux_sym_6440 L.S),
        0 ≤ ϑ →
        L.AuxNs83 ν ϑ z ζ → L.AuxNs83 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, aux_sym_5923⟩ := L.aux_lem_240 φ hφ
  obtain ⟨h_step_17131, -, aux_sym_6025, aux_sym_1464, -⟩ := L.aux_lem_240 φ' hφ'
  refine ⟨Ψ, iso, ev, dg, aux_sym_5923, fun {ι} _ _ ν ϑ z ζ ζ' aux_sym_4395 hζ hζ' => ?_⟩
  have d' : ∀ x y, dist x (aux_sym_3844.aux_decl_926 φ' (hφ' Unit) y) = dist (aux_sym_3844.aux_decl_926 φ (hφ Unit) x) y :=
    fun x y => by
      rw [← dist_eq_lem_36 φ' (hφ' Unit) (aux_sym_3844.aux_decl_926 φ (hφ Unit) x), show aux_sym_3844.aux_decl_926 φ' (hφ' Unit)
        (aux_sym_3844.aux_decl_926 φ (hφ Unit) x) = x from aux_sym_6440.ext (funext fun a => inv _)]
  have h1 := hζ.2 _ (ne_top_of_le_ne_top hζ'.1 (aux_sym_1464 ζ'))
  have h2 := hζ'.2 _ (ne_top_of_le_ne_top hζ.1 (dg ζ))
  have h3 : L.aux_decl_845 ν ϑ z (h_step_17131 ζ') ≤ L.aux_decl_845 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ (hφ Unit) (z i)) ζ' := by
    simp only [aux_decl_845, aux_sym_6025, d']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ'.1 (aux_sym_1464 ζ')) aux_sym_4395)
  have h4 : L.aux_decl_845 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.aux_decl_845 ν ϑ z ζ := by
    simp only [aux_decl_845, ev, dist_eq_lem_36]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ.1 (dg ζ)) aux_sym_4395)
  exact (dist_le_zero.1 (by
    nlinarith [sq_nonneg (dist (h_step_17131 ζ') ζ), dist_nonneg (x := Ψ ζ) (y := ζ')])).symm
end AuxNs2646

end aux_sym_4249.aux_sym_1256
