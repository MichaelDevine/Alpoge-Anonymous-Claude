module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1048
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1750

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 FilteredRingGrading ConvexMeasureNs2062

variable {K : Type}

theorem CoreArithmeticNs48.convex_measure_le_of_sum_lem {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : CoreArithmeticNs48 ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)

namespace ConvexMeasureNs832
variable [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM)

theorem convex_measure_prop_lem_1690 : ConvexMeasureNs1048 L.dg where
  bot := by rw [← map_bot L.IsAbelianHeightsLePred24, L.convex_measure_eq_zero_lem_658]
  top := by rw [← TopHomClass.map_top L.IsAbelianHeightsLePred24, L.convex_measure_eq_zero_lem_658]
  sub x y := by simpa using L.drop x y ∅
  matrix_linear_eventually_lem_52 := L.core_arithmetic_le_of_tendsto_lem_14

theorem convex_measure_eq_lem_7528 (s : K) : L.ev s ⊥ = ⊥ := CoreArithmeticExtendNs4.core_arithmetic_le_lem_3648 (by rw [L.core_arithmetic_eq_lem_11058, CoreArithmeticExtendNs4.val_bot])

def IsLogPrimeEqPred (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem core_arithmetic_le_lem_6446 (s : K) (x y : L.S) : 0 ≤ L.IsLogPrimeEqPred s x y := by
  rw [IsLogPrimeEqPred, ← L.core_arithmetic_eq_lem_11058 s, sub_nonneg]
  exact ConvexMeasureNs2062.convex_measure_le_lem_2072 ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem convex_measure_ne_lem_84 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.convex_measure_prop_lem_1690.sub x y))

variable {L} in
theorem sum_le_lem_446 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.IsLogPrimeEqPred s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := convex_measure_ne_lem_84 hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← IsLogPrimeEqPred.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.core_arithmetic_le_lem_6446 s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.core_arithmetic_le_lem_6446 s x y)] at h
  linarith

section CoreArithmeticNs908
variable {L} {ξ : FilteredRingGrading L.S} {R : ℝ}

theorem integrable_ne_lem (h : L.integralDef_50 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.convex_measure_prop_lem_1690.integrable_measurable_eq_lem_6 ξ) h).mono fun _ h => h.ne

theorem integrable_supp_subset_lem (h : L.integralDef_50 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.convex_measure_prop_lem_1690.integrable_measurable_eq_lem_6 ξ).aemeasurable h

private theorem supp_subset_lem_8 (hξ : ConvexMeasureExactNs ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.convex_measure_le_lem_3640 h, L.convex_measure_prop_lem_1690.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.convex_measure_prop_lem_1690.bot, ENNReal.toReal_zero]

theorem integral_eq_lem_116 (hξ : ConvexMeasureExactNs ξ R) (h : L.integralDef_50 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.integralDef_50 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (supp_subset_lem_8 hξ),
    integral_toReal (L.convex_measure_prop_lem_1690.integrable_measurable_eq_lem_6 ξ).aemeasurable ((integrable_ne_lem h).mono fun _ h => h.lt_top), integralDef_50]

theorem convex_measure_ne_of_integrable_lem (hξ : ConvexMeasureExactNs ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.integralDef_50 ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (supp_subset_lem_8 hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [integralDef_50, ← e]
  exact ENNReal.ofReal_ne_top

theorem convex_measure_le_lem_1860 (A : ℝ≥0) (ξ : FilteredRingGrading L.S) : L.integralDef_50 (ξ.convex_measure_le_lem_8 A) ≤ L.integralDef_50 ξ := by
  refine lintegral_mono fun a => ?_
  rw [convex_measure_le_lem_2954]
  split_ifs
  exacts [L.convex_measure_prop_lem_1690.top.le.trans zero_le, le_rfl, L.convex_measure_prop_lem_1690.bot.le.trans zero_le]

end CoreArithmeticNs908

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def convexMeasureDef_462 (x : L.S) : ℝ := 𝔼 i, tensorLiouvilleDef_126 (z i) (propIndicator (L.ev (ν i) x))

def IsConvexMeasureLePred60 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.convexMeasureDef_462 ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem convex_measure_prop_lem_1420 (hR : 0 ≤ R) (hz : ∀ i, ConvexMeasureExactNs (z i) R) : ConvexMeasureNs1750 R (L.convexMeasureDef_462 ν z) where
  bot := by simp only [convexMeasureDef_462, L.convex_measure_eq_lem_7528, ((hz _).convex_measure_eq_lem_368 hR).bot, Finset.expect_const_zero]
  abs_le {V W} h := by
    rw [convexMeasureDef_462, convexMeasureDef_462, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.core_arithmetic_eq_lem_11058] using ((hz i).convex_measure_eq_lem_368 hR).abs_le ((L.ev (ν i)).mono h)

private theorem convex_measure_le_lem_3586 {y : M.F} (hR : 0 ≤ R) (hy : ConvexMeasureExactNs y R) (s : K) (x x' : L.S) :
    tensorLiouvilleDef_126 y (propIndicator (L.ev s x)) + tensorLiouvilleDef_126 y (propIndicator (L.ev s x')) ≤
      tensorLiouvilleDef_126 y (propIndicator (L.ev s (x ⊔ x'))) + tensorLiouvilleDef_126 y (propIndicator (L.ev s (x ⊓ x'))) + 2 * R * L.IsLogPrimeEqPred s x x' := by
  have h₁ := convex_measure_le_lem_316 y (L.ev s x) (L.ev s x')
  simp only [convex_measure_eq_lem_500 _ y] at h₁
  have h₂ := (abs_le.1 ((hy.convex_measure_eq_lem_368 hR).abs_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.convex_measure_eq_lem_368 hR).abs_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.IsLogPrimeEqPred s x x' := by
    have m₁ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 x x'
    have m₂ := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (L.ev s x) (L.ev s x')
    rw [L.core_arithmetic_eq_lem_11058, L.core_arithmetic_eq_lem_11058] at m₂
    rw [IsLogPrimeEqPred, L.core_arithmetic_eq_lem_11058]
    linarith
  rw [e] at h₂
  rw [L.core_arithmetic_eq_lem_11058, ← IsLogPrimeEqPred] at h₃
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem convex_measure_eq_lem_1758 {x : L.S} (h : L.dg x ≠ ∞) :
    L.IsConvexMeasureLePred60 ν ϑ z x = (L.convexMeasureDef_462 ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem convex_measure_le_lem_2302 : L.IsConvexMeasureLePred60 ν ϑ z ⊤ = L.convexMeasureDef_462 ν z ⊤ := by
  rw [L.convex_measure_eq_lem_1758 (by simp [L.convex_measure_prop_lem_1690.top]), L.convex_measure_prop_lem_1690.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem convex_measure_le_lem_710 (val_fld_2606 : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.IsConvexMeasureLePred60 ν ϑ z x ≤ (L.convexMeasureDef_462 ν z x - ϑ * (IsConvexMeasureLePred112 L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [IsConvexMeasureLePred60, ite_eq_left h]; exact bot_le
  · rw [L.convex_measure_eq_lem_1758 h, EReal.coe_le_coe_iff]
    gcongr
    exact mono_le_lem_18 _ N x

omit [Nonempty ι] in
theorem convex_measure_le_lem_2078 (val_fld_2606 : 0 ≤ ϑ) (x : L.S) : L.IsConvexMeasureLePred60 ν ϑ z x ≤ L.convexMeasureDef_462 ν z x :=
  (L.convex_measure_le_lem_710 val_fld_2606 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg val_fld_2606 ENNReal.toReal_nonneg)))

private theorem convex_measure_le_lem_582 (hν : CoreArithmeticNs48 ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, ConvexMeasureExactNs (z i) R)
    (x y : L.S) : L.IsConvexMeasureLePred60 ν ϑ z x + L.IsConvexMeasureLePred60 ν ϑ z y ≤ L.IsConvexMeasureLePred60 ν ϑ z (x ⊔ y) + L.IsConvexMeasureLePred60 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [IsConvexMeasureLePred60, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, IsConvexMeasureLePred60, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := convex_measure_ne_lem_84 hx hy
  rw [L.convex_measure_eq_lem_1758 hx, L.convex_measure_eq_lem_1758 hy, L.convex_measure_eq_lem_1758 h₁, L.convex_measure_eq_lem_1758 h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have h_le_hyp_4902 : L.convexMeasureDef_462 ν z x + L.convexMeasureDef_462 ν z y ≤
      L.convexMeasureDef_462 ν z (x ⊔ y) + L.convexMeasureDef_462 ν z (x ⊓ y) + 2 * R * 𝔼 i, L.IsLogPrimeEqPred (ν i) x y := by
    simp only [convexMeasureDef_462, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.convex_measure_le_lem_3586 hR (hz i) (ν i) x y
  have mean := hν.convex_measure_le_of_sum_lem (fun s => L.core_arithmetic_le_lem_6446 s x y) (sum_le_lem_446 hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using sum_le_lem_446 hx hy ∅)
  linarith

private theorem convex_measure_prop_lem_354 (val_fld_2606 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, ConvexMeasureExactNs (z i) R) :
    @UpperSemicontinuous L.S _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.IsConvexMeasureLePred60 ν ϑ z) := by
  let := ConvexMeasureNs2062.convexMeasureDef_22 (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.convexMeasureDef_462 ν z x - ϑ * (IsConvexMeasureLePred112 L.dg N x).toReal < r := by
    by_contra! hN
    have IsMvpolyPolyCardExistsPred10 : L.dg x ≤ ENNReal.ofReal ((L.convexMeasureDef_462 ν z x - r) / ϑ) := by
      rw [← L.convex_measure_prop_lem_1690.abs_eq_lem_474]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.convex_measure_prop_lem_1690.convex_measure_ne_lem_18 N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ val_fld_2606).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.convexMeasureDef_462 ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg val_fld_2606.le (ENNReal.toReal_nonneg (a := IsConvexMeasureLePred112 L.dg 0 x))]) val_fld_2606.le
    rw [L.convex_measure_eq_lem_1758 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top IsMvpolyPolyCardExistsPred10), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ val_fld_2606).1 (ENNReal.toReal_le_of_le_ofReal pos IsMvpolyPolyCardExistsPred10)
    linarith
  have c₁ : Continuous (L.convexMeasureDef_462 ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.convex_measure_prop_lem_1420 ν hR hz).abs_le_lem_660 x y).continuous
  have c₂ : Continuous fun x => (IsConvexMeasureLePred112 L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.convex_measure_prop_lem_1690.convex_measure_eq_lem_3998 N).IsSumZmodLePred8 x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.convex_measure_le_lem_710 val_fld_2606.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc

private theorem sum_le_lem_182 {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem convex_measure_ne_lem_130 (hν : CoreArithmeticNs48 ν π) (val_fld_2606 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, ConvexMeasureExactNs (z i) R) :
    ∃ h : FilteredRingGrading L.S, ConvexMeasureExactNs h R ∧
      (∀ x, L.dg x ≠ ∞ → L.convexMeasureDef_462 ν z x - ϑ * (L.dg x).toReal ≤ tensorLiouvilleDef_126 (propIndicator x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.convexMeasureDef_462 ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = tensorLiouvilleDef_126 (propIndicator (h.step a)) h := by
  have convex_measure_eq_lem_368 := L.convex_measure_prop_lem_1420 ν hR hz
  obtain ⟨h, hle, heq⟩ := abs_le_lem_860 (L.IsConvexMeasureLePred60 ν ϑ z)
    (by rw [L.convex_measure_eq_lem_1758 (by simp [L.convex_measure_prop_lem_1690.bot])]; simp [convex_measure_eq_lem_368.bot, L.convex_measure_prop_lem_1690.bot])
    (by rw [L.convex_measure_le_lem_2302]; exact EReal.coe_ne_bot _)
    (fun x => ((L.convex_measure_le_lem_2078 val_fld_2606.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.convex_measure_le_lem_582 hν hR hπ hz) (L.convex_measure_prop_lem_354 val_fld_2606 hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (convex_measure_eq_lem_368.bound hR L.prop_fld_610 hS w c x hx))
      rw [L.convex_measure_le_lem_2302, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact sum_le_lem_182 _ w fun i => L.convex_measure_le_lem_2078 val_fld_2606.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [IsConvexMeasureLePred60, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, convex_measure_eq_lem_368.convex_measure_prop_lem_858 ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.convex_measure_le_lem_2302, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.convex_measure_le_lem_2078 (ν := ν) (z := z) val_fld_2606.le (h.step a)
  · simpa only [L.convex_measure_eq_lem_1758 hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.convex_measure_eq_lem_1758 (fin a), EReal.coe_eq_coe_iff] using heq a

end ConvexMeasureNs832

end PlacedTensorLiouville.MatrixLinearNs370
