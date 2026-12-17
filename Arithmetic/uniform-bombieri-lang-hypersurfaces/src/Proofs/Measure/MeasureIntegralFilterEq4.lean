module

public import Proofs.Measure.MeasureIntegralTendsto3
import Proofs.Measure.MeasureIntegrableIntegralLe21

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

namespace AuxNs2646
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {hM : M.aux_sym_127 = 1} (L : AuxNs2646 M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem aux_eq_lem_6544 (s : K) (ξ : aux_sym_6440 L.S) (a : ℝ) : (L.aux_sym_7362 s ξ).step a = L.ev s (ξ.step a) := rfl

theorem aux_eq_lem_8088 (s : K) (x : M.F) : L.aux_sym_7362 s (L.aux_decl_623 x) = x :=
  aux_sym_6440.ext (funext fun a => L.fld_2068 s (x.step a))

theorem aux_eq_zero_lem_672 (x : M.F) : L.integralEnnrealNnrealDef (L.aux_decl_623 x) = 0 :=
  (lintegral_congr fun a => L.aux_sym_6204 (x.step a)).trans lintegral_zero

private theorem aux_eq_zero_lem_1138 (s : K) : L.aux_sym_7362 s 0 = 0 := by
  ext a
  rw [aux_eq_lem_6544, aux_sym_6440.aux_sym_8603, aux_sym_6440.aux_sym_8603, apply_ite (L.ev s), L.aux_sym_5272, L.aux_eq_lem_16295]

private theorem aux_eq_zero_lem_1213 : L.integralEnnrealNnrealDef 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [aux_sym_6440.aux_sym_8603, apply_ite L.dg, L.aux_lem_30865.top, L.aux_lem_30865.bot, ite_self]

theorem eq_of_nnreal_lem_328 (s : K) (c : ℝ≥0) (ξ : aux_sym_6440 L.S) : L.aux_sym_7362 s (c • ξ) = c • L.aux_sym_7362 s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', aux_eq_zero_lem_1138]
  · ext a
    rw [aux_eq_lem_6544, aux_sym_6440.aux_sym_10291 hc, aux_sym_6440.aux_sym_10291 hc, aux_eq_lem_6544]

theorem aux_eq_lem_14614 (s : K) (c : ℝ) (ξ : aux_sym_6440 L.S) : L.aux_sym_7362 s (ξ.aux_sym_366 c) = (L.aux_sym_7362 s ξ).aux_sym_366 c := rfl

theorem aux_eq_lem_11046 (s : K) (ξ : aux_sym_6440 L.S) : aux_sym_2804 (L.aux_sym_7362 s ξ) = aux_sym_2804 ξ := (aux_sym_6440.aux_le_lem_396 _ _ _ ξ ξ).2

private theorem aux_le_lem_4621 (s : K) (ξ ζ : aux_sym_6440 L.S) : aux_sym_6129 ξ ζ ≤ aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) :=
  (aux_sym_6440.aux_le_lem_396 _ _ _ ξ ζ).1

theorem dist_le_lem_216 (s : K) (ξ ζ : aux_sym_6440 L.S) : dist (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_lem, dist_lem, aux_eq_lem_11046, aux_eq_lem_11046]
  linarith [L.aux_le_lem_4621 s ξ ζ]

theorem aux_iff_lem_856 (s : K) {ξ : aux_sym_6440 L.S} : aux_sym_740 (L.aux_sym_7362 s ξ) R ↔ aux_sym_740 ξ R := by
  refine ⟨fun h => ⟨aux_sym_7861.aux_eq_lem_4176 ?_, fun a ha => aux_sym_7861.aux_eq_lem_8696 ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [aux_sym_127, ← L.aux_sym_4922 s, ← L.aux_sym_4922 s, ← aux_eq_lem_6544, h.1, L.aux_sym_5272]
  · rw [← L.aux_sym_4922 s, ← aux_eq_lem_6544, h.2 a ha, aux_sym_7861.val_bot]
  · rw [aux_eq_lem_6544, h.1, L.aux_sym_5272]
  · rw [aux_eq_lem_6544, h.2 a ha, L.aux_eq_lem_16295]

theorem eq_of_nnreal_lem_61 (c : ℝ≥0) (ξ : aux_sym_6440 L.S) : L.integralEnnrealNnrealDef (c • ξ) = c * L.integralEnnrealNnrealDef ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', aux_eq_zero_lem_1213, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.aux_lem_30865.measurable_lem_62 ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [integralEnnrealNnrealDef, aux_sym_6440.aux_sym_10291 hc, div_eq_mul_inv, h]

theorem aux_eq_lem_5930 (c : ℝ) (ξ : aux_sym_6440 L.S) : L.integralEnnrealNnrealDef (ξ.aux_sym_366 c) = L.integralEnnrealNnrealDef ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem aux_le_lem_5402 {ξ ζ : aux_sym_6440 L.S} (hξ : aux_sym_740 ξ R) (hζ : aux_sym_740 ζ R) : L.integralEnnrealNnrealDef (ξ ⊞₂ ζ) ≤ L.integralEnnrealNnrealDef ξ + L.integralEnnrealNnrealDef ζ :=
  L.aux_lem_30865.integral_le_lem_19 L.fld_826 hξ hζ

private theorem sum_le_of_finset_lem_34 {ξ : aux_sym_6440 L.S} (hR : 0 ≤ R) (hξ : aux_sym_740 ξ R) (h₁ : L.integralEnnrealNnrealDef ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (L.ev s y)) (L.aux_sym_7362 s ξ) - aux_sym_6129 (aux_sym_6440.aux_sym_294 y) ξ) ≤
      (L.integralEnnrealNnrealDef ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.aux_sym_7170 s (ξ.step a) y) volume (-R) R := fun s =>
    (measure_lem_11 (L.aux_sym_7362 s ξ) (L.ev s y) _ _).sub (measure_lem_11 ξ y _ _)
  have aux_sym_8131 : ∀ s, aux_sym_6129 (aux_sym_6440.aux_sym_294 (L.ev s y)) (L.aux_sym_7362 s ξ) - aux_sym_6129 (aux_sym_6440.aux_sym_294 y) ξ = ∫ a in -R..R, L.aux_sym_7170 s (ξ.step a) y := by
    intro s
    rw [aux_sym_876, aux_sym_876 _ ξ, ((L.aux_iff_lem_856 s).2 hξ).aux_eq_lem_11018 hR, hξ.aux_eq_lem_11018 hR, L.aux_sym_4922, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (measure_lem_11 _ _ _ _)
        (measure_lem_11 _ _ _ _)]
    rfl
  have hD := (integrable_lem_21 h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((aux_ne_lem_215 h₁).mono fun a ha => by
      have := sum_le_of_finset_lem_36 ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    integral_eq_lem_31 hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [aux_sym_8131]
  linarith

theorem sum_le_of_finset_lem_31 {ξ ζ : aux_sym_6440 L.S} (hR : 0 ≤ R) (hξ : aux_sym_740 ξ R) (hζ : aux_sym_740 ζ R) (h₁ : L.integralEnnrealNnrealDef ξ ≠ ∞)
    (h₂ : L.integralEnnrealNnrealDef ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) - aux_sym_6129 ξ ζ) ≤ 2 * R * ((L.integralEnnrealNnrealDef ξ).toReal + (L.integralEnnrealNnrealDef ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => aux_sym_6129 (aux_sym_6440.aux_sym_294 (L.ev s (ξ.step a))) (L.aux_sym_7362 s ζ) -
      aux_sym_6129 (aux_sym_6440.aux_sym_294 (ξ.step a)) ζ) volume (-R) R := fun s =>
    (aux_sym_6440.measure_lem_19 (L.aux_sym_7362 s ξ) _ _ _).sub (aux_sym_6440.measure_lem_19 ξ _ _ _)
  have aux_sym_8131 : ∀ s, aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) - aux_sym_6129 ξ ζ =
      ∫ a in -R..R, (aux_sym_6129 (aux_sym_6440.aux_sym_294 (L.ev s (ξ.step a))) (L.aux_sym_7362 s ζ) - aux_sym_6129 (aux_sym_6440.aux_sym_294 (ξ.step a)) ζ) := by
    intro s
    have hs := (L.aux_iff_lem_856 s).2 hξ
    rw [aux_sym_6440.integral_eq_lem_85 hR hs.1 hs.2, aux_sym_6440.integral_eq_lem_85 hR hξ.1 hξ.2, aux_sym_7362, aux_sym_7362, aux_sym_6440.aux_eq_lem_4859, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (aux_sym_6440.measure_lem_19 _ _ _ _)
        (aux_sym_6440.measure_lem_19 _ _ _ _)]
    rfl
  have hD := ((integrable_lem_21 h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.integralEnnrealNnrealDef ζ).toReal)).add hD)
    (ae_restrict_of_ae ((aux_ne_lem_215 h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.sum_le_of_finset_lem_34 hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, integral_eq_lem_31 hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [aux_sym_8131]
  linarith

theorem aux_le_lem_10466 {ξ ζ : aux_sym_6440 L.S} (hν : AuxNs96 ν π) (hR : 0 ≤ R) (hξ : aux_sym_740 ξ R) (hζ : aux_sym_740 ζ R)
    (h₁ : L.integralEnnrealNnrealDef ξ ≠ ∞) (h₂ : L.integralEnnrealNnrealDef ζ ≠ ∞) :
    (𝔼 i, (aux_sym_6129 (L.aux_sym_7362 (ν i) ξ) (L.aux_sym_7362 (ν i) ζ) - aux_sym_6129 ξ ζ)) ≤
      π * (2 * R * ((L.integralEnnrealNnrealDef ξ).toReal + (L.integralEnnrealNnrealDef ζ).toReal)) :=
  hν.le_of_finset_sum_lem (f := fun s => aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) - aux_sym_6129 ξ ζ) (fun s => sub_nonneg.2 (L.aux_le_lem_4621 s ξ ζ))
    (L.sum_le_of_finset_lem_31 hR hξ hζ h₁ h₂)

theorem dist_le_lem_80 (s : K) (ξ ζ : aux_sym_6440 L.S) : dist (L.aux_sym_7362 s (ξ ⊞₂ ζ)) (L.aux_sym_7362 s ξ ⊞₂ L.aux_sym_7362 s ζ) ^ 2 ≤
    2 * (aux_sym_6129 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) - aux_sym_6129 ξ ζ) := by
  have aux_sym_8482 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := AuxNs355.dist_le_lem_306 ξ ζ ξ aux_sym_8482
  have h₂ := AuxNs355.dist_le_lem_306 ξ ζ ζ aux_sym_8482
  have cn := AuxNs355.dist_le_lem_306 (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ) (L.aux_sym_7362 s (AuxNs355.mid ξ ζ)) aux_sym_8482
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.dist_le_lem_216 s (AuxNs355.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.dist_le_lem_216 s (AuxNs355.mid ξ ζ) ζ) 2
  have e₁ := dist_lem ξ ζ
  have e₂ := dist_lem (L.aux_sym_7362 s ξ) (L.aux_sym_7362 s ζ)
  rw [aux_eq_lem_11046, aux_eq_lem_11046] at e₂
  rw [dist_self, dist_comm ξ (AuxNs355.aux_sym_3431 _ _ _), ← AuxNs355.mid] at h₁
  rw [dist_self, dist_comm ζ (AuxNs355.aux_sym_3431 _ _ _), dist_comm ζ ξ, ← AuxNs355.mid] at h₂
  rw [← AuxNs355.mid] at cn
  rw [box, box, eq_of_nnreal_lem_328, aux_sym_9889, mul_pow, NNReal.coe_ofNat]
  linarith

private theorem aux_eq_lem_2675 (z : ι → M.F) (ξ : aux_sym_6440 L.S) :
    L.aux_decl_845 ν ϑ z ξ = (𝔼 i, aux_sym_2804 (z i) ^ 2) / 2 - L.auxDef_5392 ν ϑ z ξ + aux_sym_2804 ξ ^ 2 / 2 := by
  simp only [aux_decl_845, auxDef_5392, dist_lem, aux_eq_lem_11046, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem aux_iff_lem_57 {z : ι → M.F} {ξ : aux_sym_6440 L.S} : L.AuxNs83 ν ϑ z ξ ↔ L.integralEnnrealNnrealDef ξ ≠ ∞ ∧
    ∀ ζ, L.integralEnnrealNnrealDef ζ ≠ ∞ → L.auxDef_5392 ν ϑ z ζ - aux_sym_6129 ζ ξ ≤ L.auxDef_5392 ν ϑ z ξ - aux_sym_2804 ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [aux_eq_lem_2675, aux_eq_lem_2675, dist_lem]
  constructor <;> intro h <;> linarith

private theorem aux_eq_lem_4633 {L : Type*} [aux_sym_7861 L] (x : aux_sym_6440 L) : aux_sym_6129 (aux_sym_6440.aux_sym_294 ⊤) x = x.aux_sym_181 := by
  have e : (aux_sym_6440.aux_sym_294 ⊤ : aux_sym_6440 L) = aux_sym_6440.const 1 := by
    ext a
    rw [aux_sym_6440.aux_sym_4019, aux_sym_6440.aux_sym_7735]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, aux_sym_6440.aux_eq_lem_2372, one_mul]

private theorem measure_lem_6 (s : K) (ξ : aux_sym_6440 L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => aux_sym_6129 (aux_sym_6440.aux_sym_294 (L.ev s (ξ.step c))) y) volume a b :=
  aux_sym_6440.measure_lem_19 (L.aux_sym_7362 s ξ) y a b

omit [Nonempty ι] in
private theorem measure_lem_10 (z : ι → M.F) (ξ : aux_sym_6440 L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.aux_sym_5829 ν z (ξ.step c)) volume a b := by
  simp only [aux_sym_5829, Fintype.expect_eq_sum_div_card, aux_sym_876 (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.measure_lem_6 (ν i) ξ (z i) a b

omit [Nonempty ι] in
private theorem integral_eq_lem_49 (z : ι → M.F) {ξ : aux_sym_6440 L.S} (hR : 0 ≤ R) (hξ : aux_sym_740 ξ R) (h : L.integralEnnrealNnrealDef ξ ≠ ∞) :
    L.auxDef_5392 ν ϑ z ξ = -R * L.aux_sym_5829 ν z ⊤ + ∫ a in -R..R, (L.aux_sym_5829 ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have aux_sym_8131 : ∀ i, aux_sym_6129 (z i) (L.aux_sym_7362 (ν i) ξ) =
      -R * aux_sym_6129 (z i) (aux_sym_6440.aux_sym_294 ⊤) + ∫ a in -R..R, aux_sym_6129 (aux_sym_6440.aux_sym_294 (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.aux_iff_lem_856 (ν i)).2 hξ
    rw [aux_sym_876, aux_sym_6440.integral_eq_lem_85 hR hs.1 hs.2, aux_sym_876 (z i), aux_eq_lem_4633]
    rfl
  rw [intervalIntegral.integral_sub (L.measure_lem_10 z ξ _ _)
    ((integrable_lem_21 h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_eq_lem_31 hξ h, auxDef_5392, ← add_sub_assoc]
  simp only [aux_sym_8131, aux_sym_5829, L.aux_sym_5272, Finset.expect_add_distrib, ← Finset.mul_expect, aux_sym_876 (z _) (aux_sym_6440.aux_sym_294 (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.measure_lem_6 (ν i) ξ (z i) _ _]

omit [Nonempty ι] in
private theorem le_of_nnreal_lem_154 (aux_sym_4395 : 0 ≤ ϑ) {z : ι → M.F} {h : aux_sym_6440 L.S}
    (H : ∀ (ζ : aux_sym_6440 L.S) (A : ℝ≥0), aux_sym_740 ζ A → L.integralEnnrealNnrealDef ζ ≠ ∞ → L.auxDef_5392 ν ϑ z ζ ≤ aux_sym_6129 h ζ) {ζ : aux_sym_6440 L.S}
    (hζ : L.integralEnnrealNnrealDef ζ ≠ ∞) : L.auxDef_5392 ν ϑ z ζ ≤ aux_sym_6129 h ζ := by
  have ev : ∀ s, Continuous (L.aux_sym_7362 s) := fun s =>
    (LipschitzWith.mk_one (L.dist_le_lem_216 s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, aux_sym_6129 (z i) (L.aux_sym_7362 (ν i) ξ)) - ϑ * (L.integralEnnrealNnrealDef ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (continuous_lem_206 _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (tendsto_nhds_lem_256 ζ))
    (((continuous_lem_206 h).tendsto ζ).comp (tendsto_nhds_lem_256 ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (aux_sym_740.aux_decl_133 n ζ) (ne_top_of_le_ne_top hζ (le_of_nnreal_lem_79 n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (le_of_nnreal_lem_79 n ζ)) aux_sym_4395) _

theorem aux_lem_249 (hν : AuxNs96 ν π) (aux_sym_4395 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, aux_sym_740 (z i) R) : ∃ ξ, L.AuxNs83 ν ϑ z ξ ∧ aux_sym_740 ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.aux_le_lem_10468 hν aux_sym_4395 hR hπ hz
  have top : L.aux_sym_5829 ν z ⊤ = h.aux_sym_181 := by
    have e := (heq (-R)).2
    rwa [hh.1, L.aux_lem_30865.top, ENNReal.toReal_zero, mul_zero, sub_zero, aux_eq_lem_4633] at e
  have fin : L.integralEnnrealNnrealDef h ≠ ∞ := by
    refine ne_of_measure_lem hh (fun a => (heq a).1) ?_
    have int := ((L.measure_lem_10 (ν := ν) z h (-R) R).sub
      (aux_sym_6440.measure_lem_19 h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ aux_sym_4395.ne'] using int
  have self : L.auxDef_5392 ν ϑ z h = aux_sym_2804 h ^ 2 := by
    simp only [L.integral_eq_lem_49 z hR hh fin, ← aux_sym_2604, aux_sym_6440.integral_eq_lem_85 hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.aux_iff_lem_57.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, aux_sym_876]
  refine L.le_of_nnreal_lem_154 aux_sym_4395.le (fun ζ A hA hζ => ?_) hζ
  rw [L.integral_eq_lem_49 z A.coe_nonneg hA hζ, aux_sym_876, aux_sym_6440.integral_eq_lem_85 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.measure_lem_10 z ζ _ _).sub ((integrable_lem_21 hζ).intervalIntegrable.const_mul ϑ))
    (aux_sym_6440.measure_lem_19 ζ h _ _) ?_)
  exact ae_restrict_of_ae ((aux_ne_lem_215 hζ).mono fun a ha => hle _ ha)

variable {L} {z z' : ι → M.F} {ξ aux_sym_444 : aux_sym_6440 L.S}

theorem AuxNs83.aux_eq_lem_5323 (h : L.AuxNs83 ν ϑ z ξ) : L.auxDef_5392 ν ϑ z ξ = aux_sym_2804 ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.aux_iff_lem_57.1 h
  have h₀ := h 0 (by rw [aux_eq_zero_lem_1213]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [eq_of_nnreal_lem_61]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.auxDef_5392 ν ϑ z 0 = 0 := by simp [auxDef_5392, aux_eq_zero_lem_1138, aux_eq_zero_lem_1213, aux_eq_zero_lem_235]
  have e₂ : L.auxDef_5392 ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.auxDef_5392 ν ϑ z ξ := by
    simp only [auxDef_5392, eq_of_nnreal_lem_328, eq_of_nnreal_lem_61, eq_of_nnreal_lem_359, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, aux_eq_zero_lem_1076] at h₀
  rw [e₂, aux_sym_1725, aux_sym_2604, NNReal.coe_ofNat] at h₂
  linarith

theorem AuxNs83.aux_le_lem_8812 (h : L.AuxNs83 ν ϑ z ξ) {ζ : aux_sym_6440 L.S} (hζ : L.integralEnnrealNnrealDef ζ ≠ ∞) : L.auxDef_5392 ν ϑ z ζ ≤ aux_sym_6129 ζ ξ := by
  linarith [(L.aux_iff_lem_57.1 h).2 ζ hζ, h.aux_eq_lem_5323]

theorem AuxNs83.aux_le_lem_1123 (h : L.AuxNs83 ν ϑ z ξ) : L.aux_decl_845 ν ϑ z ξ ≤ (𝔼 i, aux_sym_2804 (z i) ^ 2) / 2 := by
  rw [aux_eq_lem_2675, h.aux_eq_lem_5323]
  linarith [sq_nonneg (aux_sym_2804 ξ)]

theorem AuxNs83.aux_sym_10973 (h : L.AuxNs83 ν ϑ z ξ) (h' : L.AuxNs83 ν ϑ z' aux_sym_444) : dist ξ aux_sym_444 ≤ 𝔼 i, dist (z i) (z' i) := by
  have aux_sym_1413 : (𝔼 i, (aux_sym_6129 (z i) (L.aux_sym_7362 (ν i) ξ) - aux_sym_6129 (z' i) (L.aux_sym_7362 (ν i) ξ) - aux_sym_6129 (z i) (L.aux_sym_7362 (ν i) aux_sym_444) +
      aux_sym_6129 (z' i) (L.aux_sym_7362 (ν i) aux_sym_444))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ aux_sym_444 :=
    Finset.expect_le_expect fun i _ =>
      (dist_le_lem_38 _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.dist_le_lem_216 _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at aux_sym_1413
  have h₁ := h.aux_le_lem_8812 h'.1
  have h₂ := h'.aux_le_lem_8812 h.1
  have h₃ := h.aux_eq_lem_5323
  have h₄ := h'.aux_eq_lem_5323
  have sq : dist ξ aux_sym_444 * dist ξ aux_sym_444 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ aux_sym_444 := by
    rw [← sq, dist_lem]
    rw [aux_sym_876] at h₁
    simp only [auxDef_5392] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := aux_sym_444)).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos

omit [Infinite K] in
private theorem dist_eq_lem_36 (φ : M.toAuxStruct26.Hom M.toAuxStruct26) (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
    (x y : M.F) : dist (aux_sym_3844.aux_decl_926 φ hφ x) (aux_sym_3844.aux_decl_926 φ hφ y) = dist x y :=
  aux_sym_6440.dist_eq_lem_38 _ _ _ (map_inf (φ.app Unit)) x y

private theorem aux_lem_240 (L : AuxNs2646 M hM) (φ : M.toAuxStruct26.Hom M.toAuxStruct26)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A) :
    ∃ Ψ : aux_sym_6440 L.S → aux_sym_6440 L.S, Isometry Ψ ∧ (∀ ζ s, L.aux_sym_7362 s (Ψ ζ) = aux_sym_3844.aux_decl_926 φ (hφ Unit) (L.aux_sym_7362 s ζ)) ∧
      (∀ ζ, L.integralEnnrealNnrealDef (Ψ ζ) ≤ L.integralEnnrealNnrealDef ζ) ∧ ∀ ζ R, aux_sym_740 ζ R → aux_sym_740 (Ψ ζ) R := by
  obtain ⟨ψ, aux_sym_6589, aux_sym_398, aux_sym_4448⟩ := L.push φ hφ
  refine ⟨aux_sym_6440.aux_decl_211 (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) aux_sym_6589 ψ.map_top',
    Isometry.of_dist_eq (aux_sym_6440.dist_eq_lem_38 _ _ _ (map_inf ψ)), fun ζ s => aux_sym_6440.ext (funext fun a => aux_sym_398 s _),
    fun ζ => lintegral_mono fun a => aux_sym_4448 _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [aux_sym_6440.aux_sym_824, h.1]; exact ψ.map_top'
  · rw [aux_sym_6440.aux_sym_824, h.2 a ha]; exact ψ.map_bot'

theorem aux_le_lem_6265 (L : AuxNs2646 M hM) (φ φ' : M.toAuxStruct26.Hom M.toAuxStruct26)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) (φ.app ι A) = aux_sym_3844.aux_sym_6360 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), aux_sym_3844.aux_sym_6360 (M := M) (φ'.app ι A) = aux_sym_3844.aux_sym_6360 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : aux_sym_6440 L.S → aux_sym_6440 L.S, Isometry Ψ ∧ (∀ ζ s, L.aux_sym_7362 s (Ψ ζ) = aux_sym_3844.aux_decl_926 φ (hφ Unit) (L.aux_sym_7362 s ζ)) ∧
      (∀ ζ, L.integralEnnrealNnrealDef (Ψ ζ) ≤ L.integralEnnrealNnrealDef ζ) ∧ (∀ ζ R, aux_sym_740 ζ R → aux_sym_740 (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : aux_sym_6440 L.S), 0 ≤ ϑ →
        L.AuxNs83 ν ϑ z ζ → L.AuxNs83 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.aux_lem_240 φ hφ
  obtain ⟨h_step_17131, -, aux_sym_6025, aux_sym_1464, -⟩ := L.aux_lem_240 φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' aux_sym_4395 h h' => ?_⟩
  have back : ∀ x, aux_sym_3844.aux_decl_926 φ' (hφ' Unit) (aux_sym_3844.aux_decl_926 φ (hφ Unit) x) = x := fun x =>
    aux_sym_6440.ext (funext fun a => inv _)
  have h₁ : L.aux_decl_845 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.aux_decl_845 ν ϑ z ζ := by
    simp only [aux_decl_845, ev, dist_eq_lem_36]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.aux_decl_845 ν ϑ z (h_step_17131 ζ') ≤ L.aux_decl_845 ν ϑ (fun i => aux_sym_3844.aux_decl_926 φ (hφ Unit) (z i)) ζ' := by
    simp only [aux_decl_845, aux_sym_6025, ← dist_eq_lem_36 φ' (hφ' Unit) (aux_sym_3844.aux_decl_926 φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, aux_sym_1464 ζ']
  have h₃ := h.2 (h_step_17131 ζ') (ne_top_of_le_ne_top h'.1 (aux_sym_1464 ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (h_step_17131 ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm

end AuxNs2646

end aux_sym_4249.aux_sym_1256
