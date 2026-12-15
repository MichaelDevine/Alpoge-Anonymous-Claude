module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart21
public import Proofs.CoreArithmetic.ConvexMeasureNs60SumZmodZmod
public import Proofs.ConvexMeasure.MatrixLinearNs370PolynomialRings12Part4
public import Proofs.ConvexMeasure.ConvexMeasureFrameNsIntegrableEqZero
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs1870
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime]

def IsAbsLePred164 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}.indicator f

def IsMeasurableAbsLePred (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ.indicator f

theorem measurable_abs_le_lem_28 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    MeasurableSet {μ : ℝ | 2 * μ ≤ k * (f μ : ℝ)} :=
  measurableSet_le (measurable_const.mul measurable_id) (measurable_const.mul hf.coe_nnreal_real)

theorem convex_measure_eq_lem_5390 (k : ℕ) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) : ConvexMeasureNs1140 p (IsAbsLePred164 k f) :=
  hf.convex_measure_prop_of_measurable_lem_4 (measurable_abs_le_lem_28 k hf.1)

theorem convex_measure_eq_lem_7572 (k : ℕ) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) : ConvexMeasureNs1140 p (IsMeasurableAbsLePred k f) :=
  hf.convex_measure_prop_of_measurable_lem_4 (measurable_abs_le_lem_28 k hf.1).compl

theorem convex_measure_eq_zero_lem_292 (k : ℕ) (f : ℝ → ℝ≥0) : IsAbsLePred164 k f + IsMeasurableAbsLePred k f = f := by
  funext μ
  simp only [Pi.add_apply, IsAbsLePred164, IsMeasurableAbsLePred]
  exact Set.indicator_self_add_compl_apply _ _ _

theorem convex_measure_eq_zero_lem_922 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : IsAbsLePred164 k f μ * IsMeasurableAbsLePred k f μ = 0 := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [IsAbsLePred164, IsMeasurableAbsLePred, h]

theorem convex_measure_eq_lem_1354 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    convex_measure_eq_lem_5644 k f μ = convex_measure_eq_lem_5644 k (IsAbsLePred164 k f) μ + convex_measure_eq_lem_5644 k (IsMeasurableAbsLePred k f) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [IsAbsLePred164, IsMeasurableAbsLePred, h, convex_measure_eq_lem_5644]

theorem convex_measure_eq_lem_482 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f - convex_measure_eq_lem_5644 k f) μ = (IsAbsLePred164 k f - convex_measure_eq_lem_5644 k (IsAbsLePred164 k f)) μ + (IsMeasurableAbsLePred k f - convex_measure_eq_lem_5644 k (IsMeasurableAbsLePred k f)) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [IsAbsLePred164, IsMeasurableAbsLePred, h, convex_measure_eq_lem_5644]


theorem integral_le_lem_66 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {g : ℝ → ℝ} {C : ℝ} (h0 : ∀ μ, 0 ≤ g μ)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ C) : ∫ μ, g μ ∂B.m ≤ C * B.m.real Set.univ := by
  have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (integrable_const C)
    ((integrable_prime_eq_zero_lem_2 (ConvexMeasureNs198.convex_measure_eq_zero_lem_168 B)).mono fun μ hμ => h μ hμ)
  simpa [integral_const, mul_comm] using hle

theorem convex_measure_le_lem_966 {X' : Type*} [MetricSpace X'] [Zero X'] {x : X'} {X L : ℝ} (hX : 0 ≤ X)
    (h : dist x 0 ^ 2 ≤ X ^ 2 * L) : dist x 0 ≤ X * √L := by
  calc dist x 0 = √(dist x 0 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(X ^ 2 * L) := Real.sqrt_le_sqrt h
    _ = X * √L := by rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX]

section ConvexMeasureNs198
variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M)

theorem lin_indep_zmod_lt_lem : absZmodDef_44 p (e p 0) (e p 1) = absZmodDef_34 := by
  funext v
  cases v <;> rfl

theorem lin_indep_zmod_eq_lem : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  have h := lin_indep_zmod_eq_lem_14 (p := p) (s := ((0 : ZMod p) : OnePoint (ZMod p))) (t := OnePoint.infty)
    (OnePoint.coe_ne_infty 0)
  simpa [absZmodDef_34] using h

theorem card_eq_of_zmod_lem_16 (N : Finset (OnePoint (ZMod p))) (hk : N.card ≠ 0) (s : ZMod p) {f : ℝ → ℝ≥0}
    (hf : ConvexMeasureNs1140 p f) (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) :
    zmodDef_6 p N (matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsAbsLePred164 N.card f)) s = (N.card : ℝ≥0) • (matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 N.card (IsAbsLePred164 N.card f)) s ⊞₂
      matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsAbsLePred164 N.card f - convex_measure_eq_lem_5644 N.card (IsAbsLePred164 N.card f)) OnePoint.infty) := by
  set k := N.card with h_step_hyp_5224
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h_lt_hyp_660 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hd := lin_indep_zmod_eq_lem (p := p)
  have h1 := convex_measure_eq_lem_5390 k hf
  have he1 := convex_measure_eq_lem_2158 k h1
  have hr1 := convex_measure_lt_lem_112 k h1
  have h_diff_on_diff_eventually_hyp : ∀ μ ∈ Set.Ico (1 : ℝ) p, IsAbsLePred164 k f μ = 0 ∨
      2 * μ ≤ k * (IsAbsLePred164 k f μ : ℝ) ∧ (IsAbsLePred164 k f μ : ℝ) ≤ μ := by
    intro μ hμ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · right
      have hb : IsAbsLePred164 k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
      rw [hb]
      exact ⟨h, hfμ μ hμ⟩
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  have hc := ConvexMeasureNs198.card_abs_ne_zero_of_zmod_lem B hd h1 N h_diff_on_diff_eventually_hyp (s := (s : OnePoint (ZMod p)))
    (t := OnePoint.infty) (OnePoint.coe_ne_infty s)
  rw [lin_indep_zmod_lt_lem] at hc
  refine hc.trans ?_
  rw [convex_measure_eq_lem_5054, ← ConvexMeasureNs198.convex_measure_eq_lem_2454 B he1 _ (matrix_linear_ne_zero_of_zmod_lem_20 _), ← ConvexMeasureNs198.convex_measure_eq_lem_2454 B hr1 _ (matrix_linear_ne_zero_of_zmod_lem_20 _)]
  have h_eq_hyp_6070 : ∀ μ, 0 < μ → 2 * μ ≤ k * (f μ : ℝ) →
      IsAbsLePred164 k f μ = f μ ∧ (convex_measure_eq_lem_5644 k (IsAbsLePred164 k f) μ : ℝ) = f μ - μ / k ∧ (μ : ℝ) ≤ k * (f μ : ℝ) := by
    intro μ hμ h
    have hb : IsAbsLePred164 k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
    refine ⟨hb, ?_, by linarith⟩
    have h2 : μ / k ≤ (f μ : ℝ) / 2 := by
      rw [div_le_div_iff₀ h_lt_hyp_660 two_pos]
      linarith
    have hle : Real.toNNReal μ / k ≤ f μ := by
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ hμ.le]
      linarith [(f μ).2]
    simp only [convex_measure_eq_lem_5644, hb]
    rw [NNReal.coe_max, NNReal.coe_sub hle]
    push_cast [Real.coe_toNNReal _ hμ.le]
    exact max_eq_left (by linarith)
  have h_step_hyp_47216 : ∀ μ, ¬ 2 * μ ≤ k * (f μ : ℝ) → IsAbsLePred164 k f μ = 0 :=
    fun μ h => Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  congr 1
  · refine convex_measure_eq_zero_lem_586 B (h1.smul _ |>.core_arithmetic_prop_lem_12 measurable_real_toNNReal) (he1.smul _) (matrix_linear_ne_zero_of_zmod_lem_20 _) fun μ hμ => ?_
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := h_eq_hyp_6070 μ hμ0 h
      apply NNReal.eq
      have hle : Real.toNNReal μ ≤ (k : ℝ≥0) * IsAbsLePred164 k f μ := by
        rw [← NNReal.coe_le_coe, hb]
        push_cast [Real.coe_toNNReal _ hμ0.le]
        exact hl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [NNReal.coe_sub hle]
      push_cast [Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
    · have hb := h_step_hyp_47216 μ h
      simp [hb, convex_measure_eq_lem_5644]
  · refine convex_measure_eq_zero_lem_586 B ((ConvexMeasureNs1140.polynomial_rings_eq_lem_6).convex_measure_prop_of_measurable_lem_4 ?_) (hr1.smul _) (matrix_linear_ne_zero_of_zmod_lem_20 _) fun μ hμ => ?_
    · exact (h1.1 (measurableSet_singleton 0)).compl
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := h_eq_hyp_6070 μ hμ0 h
      have core_arithmetic_eq_zero_lem_46 : IsAbsLePred164 k f μ ≠ 0 := by
        rw [hb]
        intro h0
        rw [h0] at h
        simp at h
        linarith
      apply NNReal.eq
      have hle : convex_measure_eq_lem_5644 k (IsAbsLePred164 k f) μ ≤ IsAbsLePred164 k f μ := convex_measure_eq_zero_lem_1002 k _ μ
      rw [Set.indicator_of_mem (show μ ∈ {μ | IsAbsLePred164 k f μ ≠ 0} from core_arithmetic_eq_zero_lem_46)]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast [NNReal.coe_sub hle, Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
      ring
    · have hb := h_step_hyp_47216 μ h
      simp [hb, convex_measure_eq_lem_5644]

theorem log_card_le_lem_240 (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_mem_hyp_2180 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (zmodDef_6 p N (matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsMeasurableAbsLePred N.card f)) s) ((N.card : ℝ≥0) • (matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 N.card (IsMeasurableAbsLePred N.card f)) s ⊞₂
      matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsMeasurableAbsLePred N.card f - convex_measure_eq_lem_5644 N.card (IsMeasurableAbsLePred N.card f)) OnePoint.infty)) ≤
      2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with h_step_hyp_5224
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by omega
  have h_lt_hyp_660 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero core_arithmetic_exists_lem_758)
  have h2 : ConvexMeasureNs1140 p (IsMeasurableAbsLePred k f) := convex_measure_eq_lem_7572 k hf
  set f₂ := IsMeasurableAbsLePred k f with h_step_hyp_6442
  have h_step_hyp_20162 := convex_measure_eq_zero_lem_160 N (s : OnePoint (ZMod p)) h2
  set σ := derivDef_6 N (s : OnePoint (ZMod p)) f₂
  set a := hom (ArtinGaloisStruct12 N) f₂ with h_step_hyp_44200
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => hom (abelian_heights_eq_lem_3072 N (s : OnePoint (ZMod p)) t) f₂ with h_step_hyp_54758
  set h₂ : ℝ → ℝ≥0 := (1 / 2 : ℝ≥0) • f₂ with h_step_hyp_44166
  have hh₂ : ConvexMeasureNs1140 p h₂ := h2.smul _
  set g₂ : ℝ → ℝ≥0 := (k : ℝ≥0) • h₂ with h_step_hyp_10514
  have hg₂ : ConvexMeasureNs1140 p g₂ := hh₂.smul _
  set D : ℝ → ℝ≥0 := fun μ => zmodZmodDef_264 N (f₂ μ / Real.toNNReal μ) with h_step_hyp_8568
  set X : ℝ := hi * k / p with h_step_hyp_53260
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hX : 0 ≤ X := by positivity
  have coeff_ne_zero_of_val_lem : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ μ, f₂ μ = 0 ∨ (f₂ μ = f μ ∧ (k : ℝ) * f μ < 2 * μ) := by
    intro μ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) (by simpa using h) f
    · right
      exact ⟨Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) h f, by linarith [not_le.1 h]⟩
  have h_prod_le_hyp_10 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ * (D μ : ℝ) ≤ X := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases hz : f₂ μ = 0
    · simp [h_step_hyp_8568, hz, card_abs_eq_zero_lem_6, hX]
    obtain ⟨hfe, hlt⟩ := (polynomial_rings_eq_of_mvpoly_poly_lem_560 μ).resolve_left hz
    have h_le_hyp_6454 : μ ≤ hi := by
      by_contra hc
      exact hz (hfe.trans (h_mem_hyp_2180 μ hμ (lt_of_not_ge hc)))
    have h_card_le_hyp_30 : (N.card : ℝ) * ((f₂ μ / Real.toNNReal μ : ℝ≥0) : ℝ) ≤ 2 := by
      rw [convex_measure_eq_zero_lem_240 hμ0.le, hfe, ← mul_div_assoc, div_le_iff₀ hμ0]
      linarith
    have hD := AnalyticZeroFree.ConvexMeasureNs60.card_le_lem_746 N hk h_card_le_hyp_30
    calc μ * (D μ : ℝ) ≤ hi * ((N.card : ℝ) / p) :=
          mul_le_mul h_le_hyp_6454 hD (D μ).2 hhi
      _ = X := by rw [h_step_hyp_53260]; ring
  have h_log_abs_le_hyp_18 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 0 ≤ μ * (D μ : ℝ) := fun μ hμ =>
    mul_nonneg (zero_le_one.trans hμ.1) (D μ).2
  have hale : ∀ μ, a μ ≤ g₂ μ := by
    intro μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [h_step_hyp_44200, hom, Real.toNNReal_of_nonpos hμ]
    rw [← NNReal.coe_le_coe, h_step_hyp_44200, convex_measure_le_lem_1304 hμ.le, card_eq_lem_176, convex_measure_eq_zero_lem_240 hμ.le]
    simp only [h_step_hyp_10514, h_step_hyp_44166, Pi.smul_apply, smul_eq_mul]
    push_cast
    have hD0 : (0 : ℝ) ≤ zmodZmodDef_264 N (f₂ μ / Real.toNNReal μ) := (zmodZmodDef_264 N _).2
    have : μ * (((k : ℝ) * (f₂ μ / μ) - zmodZmodDef_264 N (f₂ μ / Real.toNNReal μ)) / 2) =
        (k * f₂ μ - μ * zmodZmodDef_264 N (f₂ μ / Real.toNNReal μ)) / 2 := by field_simp
    rw [this]
    nlinarith [hμ]
  set c : ℝ → ℝ≥0 := g₂ - a with h_step_hyp_53444
  have hc : ConvexMeasureNs1140 p c := hg₂.core_arithmetic_prop_lem_12 h_step_hyp_20162.base.1
  have hac : a + c = g₂ := funext fun μ => add_tsub_cancel_of_le (hale μ)
  have h_eq_hyp_6084 : ∀ μ ∈ Set.Ico (1 : ℝ) p, (c μ : ℝ) = μ * D μ / 2 := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    simp only [h_step_hyp_53444, Pi.sub_apply]
    rw [NNReal.coe_sub (hale μ), h_step_hyp_44200, convex_measure_le_lem_1304 hμ0.le, card_eq_lem_176, convex_measure_eq_zero_lem_240 hμ0.le]
    simp only [h_step_hyp_10514, h_step_hyp_44166, h_step_hyp_8568, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h_step_hyp_32288 : MatrixLinearNs364 σ a (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨h_step_hyp_20162.base, fun _ => ConvexMeasureNs1140.const 0, fun t μ h => (h rfl).elim⟩
  have h_step_hyp_25384 : MatrixLinearNs364 σ (0 : ℝ → ℝ≥0) b := ⟨ConvexMeasureNs1140.const 0, h_step_hyp_20162.abelian_heights_eq_lem_3072, h_step_hyp_20162.supp⟩
  have h_ne_zero_hyp_718 : MatrixLinearNs364 σ c (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨hc, fun _ => ConvexMeasureNs1140.const 0, fun t μ h => (h rfl).elim⟩
  have h_step_hyp_43884 : field B a b = field B a 0 ⊞₂ field B 0 b := by
    have h := MatrixLinearNs364.convex_measure_eq_lem_6656 B h_step_hyp_32288 h_step_hyp_25384
    simpa using h
  have h_step_hyp_62810 : field B g₂ 0 = field B a 0 ⊞₂ field B c 0 := by
    have h := MatrixLinearNs364.convex_measure_eq_lem_6656 B h_step_hyp_32288 h_ne_zero_hyp_718
    rwa [hac, add_zero] at h
  have hV : field B g₂ 0 = V B g₂ := by
    unfold field
    have hz : (core_arithmetic_prop_lem_1546 Finset.univ fun t => matrix_linear_prop_of_mvpoly_poly_lem_16 B ((0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t) t) = 0 :=
      ConvexMeasureNs878.convex_measure_eq_zero_lem_176 fun t _ => abs_eq_zero_lem_248 B (ConvexMeasureNs1140.const 0) (matrix_linear_ne_zero_of_zmod_lem_20 t) (fun _ _ => rfl)
    rw [hz, convex_measure_eq_lem_2852]
  have hT : (k : ℝ≥0) • (matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 k f₂) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (f₂ - convex_measure_eq_lem_5644 k f₂) OnePoint.infty) = V B g₂ := by
    have zmodDef_48 : ∀ μ, convex_measure_eq_lem_5644 k f₂ μ = h₂ μ ∧ (f₂ - convex_measure_eq_lem_5644 k f₂) μ = h₂ μ := by
      intro μ
      rcases polynomial_rings_eq_of_mvpoly_poly_lem_560 μ with h0 | ⟨hfe, hlt⟩
      · simp [convex_measure_eq_lem_5644, h0, h_step_hyp_44166]
      have hμ0 : 0 ≤ μ := by
        by_contra hn
        push_neg at hn
        nlinarith [mul_nonneg h_lt_hyp_660.le (f μ).2]
      have hle : f₂ μ - Real.toNNReal μ / k ≤ f₂ μ / 2 := by
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
        push_cast [Real.coe_toNNReal _ hμ0]
        rw [hfe]
        have : (f μ : ℝ) / 2 ≤ μ / k := by
          rw [div_le_div_iff₀ two_pos h_lt_hyp_660]
          linarith
        linarith
      have he : convex_measure_eq_lem_5644 k f₂ μ = f₂ μ / 2 := by
        simp only [convex_measure_eq_lem_5644]
        exact max_eq_right hle
      refine ⟨by rw [he]; simp [h_step_hyp_44166, div_eq_inv_mul], ?_⟩
      rw [Pi.sub_apply, he]
      apply NNReal.eq
      rw [NNReal.coe_sub (half_le_self (f₂ μ).2)]
      simp [h_step_hyp_44166]
      ring
    have e1 : matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 k f₂) s = matrix_linear_prop_of_mvpoly_poly_lem_16 B h₂ s :=
      convex_measure_eq_zero_lem_586 B (convex_measure_eq_lem_2158 k h2) hh₂ (matrix_linear_ne_zero_of_zmod_lem_20 _) fun μ _ => (zmodDef_48 μ).1
    have e2 : matrix_linear_prop_of_mvpoly_poly_lem_16 B (f₂ - convex_measure_eq_lem_5644 k f₂) OnePoint.infty = matrix_linear_prop_of_mvpoly_poly_lem_16 B h₂ OnePoint.infty :=
      convex_measure_eq_zero_lem_586 B (convex_measure_lt_lem_112 k h2) hh₂ (matrix_linear_ne_zero_of_zmod_lem_20 _) fun μ _ => (zmodDef_48 μ).2
    rw [e1, e2, convex_measure_eq_lem_5054, ← ConvexMeasureNs198.convex_measure_eq_lem_2454 B hh₂ _ (matrix_linear_ne_zero_of_zmod_lem_20 _),
      ← ConvexMeasureNs198.convex_measure_eq_lem_2454 B hh₂ _ (matrix_linear_ne_zero_of_zmod_lem_20 _)]
    exact ((matrix_linear_eq_zero_lem_1516 B hg₂ coeff_ne_zero_of_val_lem).1).symm
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hn1 : dist (field B 0 b) 0 ≤ X * √(Real.log p) := by
    apply convex_measure_le_lem_966 hX
    have hsq := MatrixLinearNs364.integral_eq_lem_198 B h_step_hyp_25384
    unfold norm_integral_eq_of_measurable_lem at hsq
    rw [hsq, ← hm]
    refine integral_le_lem_66 B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [sumZmodZmodDef]
      positivity
    · classical
      have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
      have hsum : sumZmodZmodDef ((0 : ℝ → ℝ≥0) μ) (fun t => b t μ) = (μ * D μ) ^ 2 := by
        have ht : ∀ t, ((b t μ : ℝ≥0) : ℝ) * b t μ =
            if val_exists_lem N (f₂ μ / Real.toNNReal μ) (s : OnePoint (ZMod p)) = t then (μ * D μ) ^ 2 else 0 := by
          intro t
          simp only [h_step_hyp_54758, hom, abelian_heights_eq_lem_3072, h_step_hyp_8568]
          split_ifs <;> push_cast [Real.coe_toNNReal _ hμ0.le] <;> ring
        simp only [sumZmodZmodDef, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_add]
        simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hsum]
      exact pow_le_pow_left₀ (h_log_abs_le_hyp_18 μ hμ) (h_prod_le_hyp_10 μ hμ) 2
  have hn2 : dist (field B c 0) 0 ≤ X * √(Real.log p) := by
    apply convex_measure_le_lem_966 hX
    have hsq := MatrixLinearNs364.integral_eq_lem_198 B h_ne_zero_hyp_718
    unfold norm_integral_eq_of_measurable_lem at hsq
    rw [hsq, ← hm]
    refine integral_le_lem_66 B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [sumZmodZmodDef]
      positivity
    · have hden : sumZmodZmodDef (c μ) (fun t => (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t μ) = 2 * (c μ : ℝ) ^ 2 := by
        simp [sumZmodZmodDef, sq]
      rw [hden, h_eq_hyp_6084 μ hμ]
      have h1 := h_log_abs_le_hyp_18 μ hμ
      have h2' := h_prod_le_hyp_10 μ hμ
      nlinarith
  rw [convex_measure_eq_lem_5394 B N _ h2, hT]
  show dist (field B a b) (V B g₂) ≤ _
  rw [h_step_hyp_43884, ← hV, h_step_hyp_62810]
  calc dist (field B a 0 ⊞₂ field B 0 b) (field B a 0 ⊞₂ field B c 0)
      ≤ dist (field B a 0) (field B a 0) + dist (field B 0 b) (field B c 0) := convex_measure_eq_lem_7224 _ _ _ _
    _ = dist (field B 0 b) (field B c 0) := by rw [dist_self, zero_add]
    _ ≤ dist (field B 0 b) 0 + dist (field B c 0) 0 := dist_triangle_right _ _ 0
    _ ≤ X * √(Real.log p) + X * √(Real.log p) := add_le_add hn1 hn2
    _ = 2 * N.card * hi * √(Real.log p) / p := by rw [h_step_hyp_53260]; ring

theorem log_card_le_lem_76 (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : ConvexMeasureNs1140 p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_mem_hyp_2180 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (zmodDef_6 p N (matrix_linear_prop_of_mvpoly_poly_lem_16 B f) s) ((N.card : ℝ≥0) • (matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 N.card f) s ⊞₂
      matrix_linear_prop_of_mvpoly_poly_lem_16 B (f - convex_measure_eq_lem_5644 N.card f) OnePoint.infty)) ≤ 2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with h_step_hyp_5224
  have hd := lin_indep_zmod_eq_lem (p := p)
  have h1 := convex_measure_eq_lem_5390 k hf
  have h2 := convex_measure_eq_lem_7572 k hf
  have hsplit : zmodDef_6 p N (matrix_linear_prop_of_mvpoly_poly_lem_16 B f) s = zmodDef_6 p N (matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsAbsLePred164 k f)) s ⊞₂ zmodDef_6 p N (matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsMeasurableAbsLePred k f)) s := by
    have h := ConvexMeasureNs198.convex_measure_eq_of_zmod_lem_384 B hd h1 h2 (convex_measure_eq_zero_lem_922 k f) N s
    rw [convex_measure_eq_zero_lem_292, lin_indep_zmod_lt_lem] at h
    exact h
  have he1 := convex_measure_eq_lem_2158 k h1
  have matrix_linear_eq_lem_6442 := convex_measure_eq_lem_2158 k h2
  have hr1 := convex_measure_lt_lem_112 k h1
  have norm_le_lem_480 := convex_measure_lt_lem_112 k h2
  have coeff_ne_zero_of_val_lem : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have htarget : matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 k f) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (f - convex_measure_eq_lem_5644 k f) OnePoint.infty =
      (matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 k (IsAbsLePred164 k f)) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsAbsLePred164 k f - convex_measure_eq_lem_5644 k (IsAbsLePred164 k f)) OnePoint.infty) ⊞₂
        (matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 k (IsMeasurableAbsLePred k f)) s ⊞₂ matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsMeasurableAbsLePred k f - convex_measure_eq_lem_5644 k (IsMeasurableAbsLePred k f)) OnePoint.infty) := by
    rw [convex_measure_eq_lem_6634 B he1 hr1 matrix_linear_eq_lem_6442 norm_le_lem_480 coeff_ne_zero_of_val_lem]
    congr 1
    · exact convex_measure_eq_zero_lem_586 B (convex_measure_eq_lem_2158 k hf) (he1.add matrix_linear_eq_lem_6442) (matrix_linear_ne_zero_of_zmod_lem_20 _)
        fun μ _ => convex_measure_eq_lem_1354 k f μ
    · exact convex_measure_eq_zero_lem_586 B (convex_measure_lt_lem_112 k hf) (hr1.add norm_le_lem_480) (matrix_linear_ne_zero_of_zmod_lem_20 _)
        fun μ _ => convex_measure_eq_lem_482 k f μ
  rw [hsplit, htarget, convex_measure_eq_lem_5054, card_eq_of_zmod_lem_16 B N (by omega) s hf hfμ]
  calc _ ≤ dist ((k : ℝ≥0) • (matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 k (IsAbsLePred164 k f)) s ⊞₂
          matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsAbsLePred164 k f - convex_measure_eq_lem_5644 k (IsAbsLePred164 k f)) OnePoint.infty))
        ((k : ℝ≥0) • (matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 k (IsAbsLePred164 k f)) s ⊞₂
          matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsAbsLePred164 k f - convex_measure_eq_lem_5644 k (IsAbsLePred164 k f)) OnePoint.infty)) +
        dist (zmodDef_6 p N (matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsMeasurableAbsLePred k f)) s) ((k : ℝ≥0) • (matrix_linear_prop_of_mvpoly_poly_lem_16 B (convex_measure_eq_lem_5644 k (IsMeasurableAbsLePred k f)) s ⊞₂
          matrix_linear_prop_of_mvpoly_poly_lem_16 B (IsMeasurableAbsLePred k f - convex_measure_eq_lem_5644 k (IsMeasurableAbsLePred k f)) OnePoint.infty)) := convex_measure_eq_lem_7224 _ _ _ _
    _ ≤ _ := by
      rw [dist_self, zero_add]
      exact log_card_le_lem_240 B N hk s hm hf hhi h_mem_hyp_2180

end ConvexMeasureNs198

end AnalyticZeroFree.ConvexMeasureNs1870
