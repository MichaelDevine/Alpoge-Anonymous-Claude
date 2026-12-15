module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1048Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1750Part2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 FilteredRingGrading ConvexMeasureNs2062

variable {K : Type}

theorem CoreArithmeticNs48.convex_measure_le_of_sum_lem {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ}
    (hν : CoreArithmeticNs48 ν π) {f : K → ℝ} (hf : ∀ s, 0 ≤ f s) {B : ℝ}
    (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hc : ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι :=
    fun c => by convert hν c
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hp : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hc (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hn, Finset.sum_comp]
  calc _ ≤ ∑ c ∈ Finset.univ.image ν, π * Fintype.card ι * f c :=
        Finset.sum_le_sum fun c _ => by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hc c) (hf c)
    _ ≤ π * B * Fintype.card ι := by
        rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left (hB _) hp).trans_eq (by ring)

namespace ConvexMeasureNs832
variable [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {hM : M.mass_2 = 1} (L : ConvexMeasureNs832 M hM)

theorem convex_measure_prop_lem_1690 : ConvexMeasureNs1048 L.dg where
  bot := by rw [← map_bot L.IsAbelianHeightsLePred24, L.convex_measure_eq_zero_lem_658]
  top := by rw [← TopHomClass.map_top L.IsAbelianHeightsLePred24, L.convex_measure_eq_zero_lem_658]
  sub x y := by simpa using L.drop x y ∅
  matrix_linear_eventually_lem_52 := L.core_arithmetic_le_of_tendsto_lem_14

theorem convex_measure_eq_lem_7528 (s : K) : L.ev s ⊥ = ⊥ := by
  rw [← map_bot L.IsAbelianHeightsLePred24, L.prop_fld_1636]

def IsLogPrimeEqPred (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem core_arithmetic_le_lem_6446 (s : K) (x y : L.S) : 0 ≤ L.IsLogPrimeEqPred s x y := by
  rw [IsLogPrimeEqPred, sub_nonneg, ← L.core_arithmetic_eq_lem_11058 s (x ⊓ y)]
  exact ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_inf ((L.ev s).monotone inf_le_left) ((L.ev s).monotone inf_le_right))

variable {L} in
theorem convex_measure_ne_lem_84 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) :
    L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ := by
  have h := L.drop x y ∅
  rw [Finset.sum_empty, add_zero] at h
  exact ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) h)

variable {L} in
theorem sum_le_lem_446 {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, L.IsLogPrimeEqPred s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := convex_measure_ne_lem_84 hx hy
  have h : L.dg (x ⊔ y) + L.dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (L.IsLogPrimeEqPred s x y) ≤ L.dg x + L.dg y :=
    L.drop x y T
  rw [← ENNReal.toReal_le_toReal (by simp [*]) (by simp [*]),
    ENNReal.toReal_add (by simp [*]) (by simp),
    ENNReal.toReal_add h₁ h₂, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hx hy] at h
  simp only [ENNReal.toReal_ofReal (L.core_arithmetic_le_lem_6446 _ x y)] at h
  linarith

section CoreArithmeticNs908
variable {L} {ξ : FilteredRingGrading L.S} {R : ℝ}

theorem integrable_ne_lem (h : L.integralDef_50 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top ((convex_measure_prop_lem_1690 L).integrable_measurable_eq_lem_6 ξ) h).mono fun _ h => h.ne

theorem integrable_supp_subset_lem (h : L.integralDef_50 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top ((convex_measure_prop_lem_1690 L).integrable_measurable_eq_lem_6 ξ).aemeasurable h

private theorem supp_subset_lem_8 (hξ : ConvexMeasureExactNs ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp [hξ.convex_measure_le_lem_3640 h, (convex_measure_prop_lem_1690 L).top]
  · simp [hξ.2 a h, (convex_measure_prop_lem_1690 L).bot]

theorem integral_eq_lem_116 (hξ : ConvexMeasureExactNs ξ R) (h : L.integralDef_50 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.integralDef_50 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (supp_subset_lem_8 hξ), integralDef_50,
    integral_toReal ((convex_measure_prop_lem_1690 L).integrable_measurable_eq_lem_6 ξ).aemeasurable
      ((integrable_ne_lem h).mono fun _ h => h.lt_top)]

theorem convex_measure_ne_of_integrable_lem (hξ : ConvexMeasureExactNs ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) :
    L.integralDef_50 ξ ≠ ∞ := by
  have e : L.integralDef_50 ξ = ∫⁻ a, ENNReal.ofReal (L.dg (ξ.step a)).toReal :=
    lintegral_congr fun a => (ENNReal.ofReal_toReal (fin a)).symm
  rw [e]; exact ((integrableOn_iff_integrable_of_support_subset (supp_subset_lem_8 hξ)).1
    int.1).lintegral_lt_top.ne

theorem convex_measure_le_lem_1860 (A : ℝ≥0) (ξ : FilteredRingGrading L.S) : L.integralDef_50 (ξ.convex_measure_le_lem_8 A) ≤ L.integralDef_50 ξ :=
  lintegral_mono fun a => by
    rw [convex_measure_le_lem_2954]
    split_ifs <;> simp [(convex_measure_prop_lem_1690 L).top, (convex_measure_prop_lem_1690 L).bot]

end CoreArithmeticNs908

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def convexMeasureDef_462 (x : L.S) : ℝ := 𝔼 i, tensorLiouvilleDef_126 (z i) (propIndicator (L.ev (ν i) x))

def IsConvexMeasureLePred60 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.convexMeasureDef_462 ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem convex_measure_prop_lem_1420 (hR : 0 ≤ R) (hz : ∀ i, ConvexMeasureExactNs (z i) R) : ConvexMeasureNs1750 R (L.convexMeasureDef_462 ν z) where
  bot := by
    have h0 : ∀ i, tensorLiouvilleDef_126 (z i) (propIndicator (⊥ : M.Sub Unit)) = 0 := fun i => ((hz i).convex_measure_eq_lem_368 hR).bot
    simp [convexMeasureDef_462, L.convex_measure_eq_lem_7528, h0]
  abs_le {V W} h := by
    have b : ∀ i, |tensorLiouvilleDef_126 (z i) (propIndicator (L.ev (ν i) W)) - tensorLiouvilleDef_126 (z i) (propIndicator (L.ev (ν i) V))| ≤
        R * (val W - val V) := fun i => by
      simpa only [L.core_arithmetic_eq_lem_11058] using ((hz i).convex_measure_eq_lem_368 hR).abs_le ((L.ev (ν i)).monotone h)
    rw [convexMeasureDef_462, convexMeasureDef_462, ← Finset.expect_sub_distrib, abs_le]
    constructor
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).1
    · simpa using Finset.expect_le_expect (s := Finset.univ) fun i _ => (abs_le.1 (b i)).2

private theorem convex_measure_le_lem_3586 {y : M.F} (hR : 0 ≤ R) (hy : ConvexMeasureExactNs y R) (s : K) (x x' : L.S) :
    tensorLiouvilleDef_126 y (propIndicator (L.ev s x)) + tensorLiouvilleDef_126 y (propIndicator (L.ev s x')) ≤
      tensorLiouvilleDef_126 y (propIndicator (L.ev s (x ⊔ x'))) + tensorLiouvilleDef_126 y (propIndicator (L.ev s (x ⊓ x'))) + 2 * R * L.IsLogPrimeEqPred s x x' := by
  set a := L.ev s x
  set b := L.ev s x'
  have hi := fun V => integrable_eq_lem_118 y V (-R) R
  have hs := intervalIntegral.integral_mono_on (by linarith : -R ≤ R) ((hi a).add (hi b))
    ((hi (a ⊔ b)).add (hi (a ⊓ b))) fun c _ => core_arithmetic_le_lem_6748 (y.step c) a b
  rw [intervalIntegral.integral_add (hi a) (hi b),
    intervalIntegral.integral_add (hi _) (hi _)] at hs
  have hm : tensorLiouvilleDef_126 y (propIndicator a) + tensorLiouvilleDef_126 y (propIndicator b) ≤ tensorLiouvilleDef_126 y (propIndicator (a ⊔ b)) + tensorLiouvilleDef_126 y (propIndicator (a ⊓ b)) := by
    simp only [hy.sum_mem_lem_1380 hR]
    nlinarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a b]
  have h₁ := (abs_le.1 ((hy.convex_measure_eq_lem_368 hR).abs_le ((L.ev s).monotone.le_map_sup x x'))).1
  have h₂ := (abs_le.1 ((hy.convex_measure_eq_lem_368 hR).abs_le ((L.ev s).monotone.map_inf_le x x'))).2
  have e₁ : val (L.ev s (x ⊔ x')) - val (a ⊔ b) = L.IsLogPrimeEqPred s x x' := by
    rw [IsLogPrimeEqPred, L.core_arithmetic_eq_lem_11058]
    linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 a b, ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 x x', L.core_arithmetic_eq_lem_11058 s x, L.core_arithmetic_eq_lem_11058 s x']
  have e₂ : val (a ⊓ b) - val (L.ev s (x ⊓ x')) = L.IsLogPrimeEqPred s x x' := by rw [IsLogPrimeEqPred, L.core_arithmetic_eq_lem_11058]
  rw [e₁] at h₁
  rw [e₂] at h₂
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem convex_measure_eq_lem_1758 {x : L.S} (h : L.dg x ≠ ∞) :
    L.IsConvexMeasureLePred60 ν ϑ z x = (L.convexMeasureDef_462 ν z x - ϑ * (L.dg x).toReal : ℝ) := by
  simp [IsConvexMeasureLePred60, h]

omit [Nonempty ι] in
theorem convex_measure_le_lem_2302 : L.IsConvexMeasureLePred60 ν ϑ z ⊤ = L.convexMeasureDef_462 ν z ⊤ := by
  simp [IsConvexMeasureLePred60, (convex_measure_prop_lem_1690 L).top]

omit [Nonempty ι] in
theorem convex_measure_le_lem_2078 (val_fld_2606 : 0 ≤ ϑ) (x : L.S) : L.IsConvexMeasureLePred60 ν ϑ z x ≤ L.convexMeasureDef_462 ν z x := by
  unfold IsConvexMeasureLePred60
  split_ifs
  · exact bot_le
  · exact EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg val_fld_2606 ENNReal.toReal_nonneg))

private theorem convex_measure_le_lem_582 (hν : CoreArithmeticNs48 ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, ConvexMeasureExactNs (z i) R) (x y : L.S) :
    L.IsConvexMeasureLePred60 ν ϑ z x + L.IsConvexMeasureLePred60 ν ϑ z y ≤ L.IsConvexMeasureLePred60 ν ϑ z (x ⊔ y) + L.IsConvexMeasureLePred60 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · simp [IsConvexMeasureLePred60, hx]
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · simp [IsConvexMeasureLePred60, hy]
  obtain ⟨h₁, h₂⟩ := convex_measure_ne_lem_84 hx hy
  rw [L.convex_measure_eq_lem_1758 hx, L.convex_measure_eq_lem_1758 hy, L.convex_measure_eq_lem_1758 h₁, L.convex_measure_eq_lem_1758 h₂, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hl : L.convexMeasureDef_462 ν z x + L.convexMeasureDef_462 ν z y ≤
      L.convexMeasureDef_462 ν z (x ⊔ y) + L.convexMeasureDef_462 ν z (x ⊓ y) + 2 * R * 𝔼 i, L.IsLogPrimeEqPred (ν i) x y := by
    simp only [convexMeasureDef_462, ← Finset.expect_add_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun i _ => L.convex_measure_le_lem_3586 hR (hz i) (ν i) x y
  have hD := hν.convex_measure_le_of_sum_lem (f := fun s => L.IsLogPrimeEqPred s x y) (L.core_arithmetic_le_lem_6446 · x y) (sum_le_lem_446 hx hy)
  have h0 := sum_le_lem_446 hx hy ∅
  rw [Finset.sum_empty] at h0
  nlinarith [mul_le_mul_of_nonneg_left hD (by linarith : 0 ≤ 2 * R),
    mul_le_mul_of_nonneg_right hπ h0]

private theorem convex_measure_prop_lem_354 (val_fld_2606 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, ConvexMeasureExactNs (z i) R) :
    @UpperSemicontinuous L.S _ (ConvexMeasureNs2062.convexMeasureDef_22 (L := L.S)).toUniformSpace.toTopologicalSpace _
      (L.IsConvexMeasureLePred60 ν ϑ z) := by
  let _ := ConvexMeasureNs2062.convexMeasureDef_22 (L := L.S)
  have e : L.IsConvexMeasureLePred60 ν ϑ z =
      fun x => ⨅ N : ℕ, ((L.convexMeasureDef_462 ν z x - ϑ * (IsConvexMeasureLePred112 L.dg N x).toReal : ℝ) : EReal) := by
    funext x
    refine le_antisymm (le_iInf fun N => by
      unfold IsConvexMeasureLePred60
      split_ifs with h
      exacts [bot_le, EReal.coe_le_coe_iff.2 (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono h (mono_le_lem_18 _ N x)) val_fld_2606.le) _)])
      (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
    obtain ⟨t, ht, htc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (L.convexMeasureDef_462 ν z x - t) / ϑ < (IsConvexMeasureLePred112 L.dg N x).toReal := by
      rcases lt_or_ge ((L.convexMeasureDef_462 ν z x - t) / ϑ) 0 with hs | hs
      · exact ⟨0, hs.trans_le ENNReal.toReal_nonneg⟩
      have : ENNReal.ofReal ((L.convexMeasureDef_462 ν z x - t) / ϑ) < L.dg x := by
        rcases eq_or_ne (L.dg x) ∞ with h | h
        · rw [h]; exact ENNReal.ofReal_lt_top
        rw [L.convex_measure_eq_lem_1758 h, EReal.coe_lt_coe_iff] at ht
        rw [ENNReal.ofReal_lt_iff_lt_toReal hs h, div_lt_iff₀ val_fld_2606]
        linarith
      rw [← (convex_measure_prop_lem_1690 L).abs_eq_lem_474 x, lt_iSup_iff] at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, (ENNReal.ofReal_lt_iff_lt_toReal hs ((convex_measure_prop_lem_1690 L).convex_measure_ne_lem_18 N x)).1 hN⟩
    rw [div_lt_iff₀ val_fld_2606] at hN
    exact (iInf_le _ N).trans (le_trans (EReal.coe_le_coe_iff.2 (by linarith)) htc.le)
  rw [e]
  refine upperSemicontinuous_iInf fun N => (continuous_coe_real_ereal.comp ?_).upperSemicontinuous
  refine LipschitzWith.continuous (K := ⟨R + ϑ * N, add_nonneg hR (mul_nonneg val_fld_2606.le N.cast_nonneg)⟩)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)
  have a := (L.convex_measure_prop_lem_1420 ν hR hz).abs_le_lem_660 x y
  have b := ((convex_measure_prop_lem_1690 L).convex_measure_eq_lem_3998 N).IsSumZmodLePred8 x y
  have c := ((convex_measure_prop_lem_1690 L).convex_measure_eq_lem_3998 N).IsSumZmodLePred8 y x
  rw [convex_measure_le_lem_2826] at c
  change |_ - _| ≤ (R + ϑ * N) * convexMeasureDef_34 x y
  rw [abs_le] at a ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left b val_fld_2606.le, mul_le_mul_of_nonneg_left c val_fld_2606.le]

private theorem sum_le_lem_182 {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal}
    {g : κ → ℝ} (h : ∀ i, d i ≤ g i) :
    ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem convex_measure_ne_lem_130 (hν : CoreArithmeticNs48 ν π) (val_fld_2606 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ)
    (hz : ∀ i, ConvexMeasureExactNs (z i) R) :
    ∃ h : FilteredRingGrading L.S, ConvexMeasureExactNs h R ∧
      (∀ x, L.dg x ≠ ∞ → L.convexMeasureDef_462 ν z x - ϑ * (L.dg x).toReal ≤ tensorLiouvilleDef_126 (propIndicator x) h) ∧
      ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.convexMeasureDef_462 ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = tensorLiouvilleDef_126 (propIndicator (h.step a)) h := by
  have hg := L.convex_measure_prop_lem_1420 ν hR hz
  have hb : L.IsConvexMeasureLePred60 ν ϑ z ⊥ = 0 := by simp [IsConvexMeasureLePred60, (convex_measure_prop_lem_1690 L).bot, hg.bot]
  obtain ⟨h, hle, heq⟩ := abs_le_lem_860 (L.IsConvexMeasureLePred60 ν ϑ z) hb (by rw [L.convex_measure_le_lem_2302]; exact EReal.coe_ne_bot _)
    (fun a => ne_top_of_le_ne_top (EReal.coe_ne_top _) (L.convex_measure_le_lem_2078 val_fld_2606.le a))
    (L.convex_measure_le_lem_582 hν hR hπ hz) (L.convex_measure_prop_lem_354 val_fld_2606 hR hz) (3 * R) fun n S w c x hS hx => by
      refine (EReal.sub_le_sub (sum_le_lem_182 _ w fun i => L.convex_measure_le_lem_2078 val_fld_2606.le (S i))
        le_rfl).trans ?_
      rw [L.convex_measure_le_lem_2302, ← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hg.bound hR L.prop_fld_610 hS w c x hx
  refine ⟨h, hg.convex_measure_prop_lem_858 ?_ fun a => ?_, fun x hx => ?_, fun a => ?_⟩
  · simpa [L.convex_measure_le_lem_2302] using hle ⊤
  · exact EReal.coe_le_coe_iff.1 ((heq a).symm.le.trans (L.convex_measure_le_lem_2078 val_fld_2606.le _))
  · exact EReal.coe_le_coe_iff.1 ((L.convex_measure_eq_lem_1758 hx).symm.trans_le (hle x))
  · have hd : L.dg (h.step a) ≠ ∞ := fun hd => by simpa [IsConvexMeasureLePred60, hd] using heq a
    exact ⟨hd, EReal.coe_eq_coe_iff.1 ((L.convex_measure_eq_lem_1758  hd).symm.trans (heq a))⟩

end ConvexMeasureNs832

end PlacedTensorLiouville.MatrixLinearNs370
