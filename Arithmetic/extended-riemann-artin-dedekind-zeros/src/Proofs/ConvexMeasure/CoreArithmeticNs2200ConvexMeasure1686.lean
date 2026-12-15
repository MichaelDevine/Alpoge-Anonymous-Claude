module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure650
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CoreArithmetic.CoreArithmeticNs2200ConvexMeasureNs1330
public import Proofs.ConvexMeasure.CoreArithmeticNs2200CardLe874
public import Proofs.ConvexMeasure.CoreArithmeticNs2200CardLe892
public import Proofs.ConvexMeasure.CoreArithmeticNs2200CardLe166
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureInj
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

namespace ConvexMeasureNs1214

private theorem convex_measure_prop_lem_1686 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' y'' : ConvexMeasureNs1988 w Γ} {d d' : ℝ} (h : MatrixLinearExpansionNs y y' d)
    (h' : MatrixLinearExpansionNs y' y'' d') : MatrixLinearExpansionNs y y'' (d + d') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem convex_measure_prop_lem_680 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {d d' : ℝ} (h : MatrixLinearExpansionNs y y' d)
    (hd : d ≤ d') : MatrixLinearExpansionNs y y' d' :=
  fun X hX => (h X hX).trans hd

private theorem convex_measure_prop_lem_42 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R R' o o' : ℝ} (h : WittSubspaceNs982 y R o)
    (hR : R ≤ R') (ho : o ≤ o') : WittSubspaceNs982 y R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd.trans ho⟩

private theorem convex_measure_le_lem_2668 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q : σ → ℕ} (deriv_coeff_nat_deg_le_lem_6 : ∀ α, ∃ j : ℕ, q α = 2 ^ j) [∀ α, NeZero (e.matrix_linear_prop_lem_860 2 q α)] (α : σ) :
    (q α : ℝ) ≤ 2 * (e.matrix_linear_prop_lem_860 2 q α : ℝ) ∧ (e.matrix_linear_prop_lem_860 2 q α : ℝ) ≤ 2 * (q α : ℝ) := by
  have coeff_ne_zero_of_val_lem := NeZero.ne (e.matrix_linear_prop_lem_860 2 q α)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
  rcases hs : e.symm α with ⟨π, i⟩ | i
  · simp only [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, hs] at coeff_ne_zero_of_val_lem ⊢
    split_ifs at coeff_ne_zero_of_val_lem ⊢ with hi
    · push_cast
      constructor <;> linarith
    · obtain ⟨j, hj⟩ := deriv_coeff_nat_deg_le_lem_6 α
      have h2 : 2 ∣ q α := by
        rcases j with _ | j
        · simp [hj] at coeff_ne_zero_of_val_lem
        · exact ⟨2 ^ j, by rw [hj, pow_succ]; ring⟩
      obtain ⟨r, hr⟩ := h2
      rw [hr, Nat.mul_div_cancel_left r (by norm_num)]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      push_cast
      constructor <;> linarith
  · simp only [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, hs]
    constructor <;> linarith

private theorem log_le_lem_928 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (deriv_coeff_nat_deg_le_lem_6 : ∀ α, ∃ j : ℕ, q α = 2 ^ j)
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 2 q α)] (α : σ) :
    Real.log (q α) ≤ Real.log (e.matrix_linear_prop_lem_860 2 q α) + Real.log 2 ∧
      Real.log (e.matrix_linear_prop_lem_860 2 q α) ≤ Real.log (q α) + Real.log 2 := by
  obtain ⟨h1, h2⟩ := convex_measure_le_lem_2668 e deriv_coeff_nat_deg_le_lem_6 α
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hqa : (0 : ℝ) < e.matrix_linear_prop_lem_860 2 q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.matrix_linear_prop_lem_860 2 q α))
  constructor
  · have := Real.log_le_log hq h1
    rw [Real.log_mul two_ne_zero hqa.ne'] at this
    linarith
  · have := Real.log_le_log hqa h2
    rw [Real.log_mul two_ne_zero hq.ne'] at this
    linarith

private theorem convex_measure_le_lem_2424 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [Fintype Pl] {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ}
    {k₀ k₁ : ℤ} {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {k c : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0}
    (h_step_hyp_52800 : ∀ π j, f (e.lo π) j ≤ f (e.up π) j) (hη : 0 < η) (hh : 0 ≤ h) (hΘ : 0 ≤ Θ) (val_fld_4140 : 0 ≤ lam)
    (hε : 0 ≤ ε) (hT : 0 ≤ sc.T) : 0 ≤ convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t := by
  unfold convexMeasureDef_124
  have hwt : 0 ≤ ∑ π, ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.up π))).wt η m k₀ k₁ - (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold AbelianHeightsNs136.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    have matrix_linear_eq_lem_5150 : 0 ≤ Real.exp ((i + 1) * η) - Real.exp (i * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
    refine mul_le_mul_of_nonneg_right ?_ matrix_linear_eq_lem_5150
    unfold AbelianHeightsNs136.IsCoreArithmeticLtPred22
    have := h_step_hyp_52800 π i
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  have h_log_eq_hyp_6 : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ (A : ℝ) * h * (∑ π, ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.up π))).wt η m k₀ k₁ -
      (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (f (e.lo π))).wt η m k₀ k₁)) * Real.log ((2 : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hwt) h_log_eq_hyp_6
  have hb : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + (t : ℝ) +
      Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
    have := mul_nonneg val_fld_4140 (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ))
      (Real.rpow_nonneg hη.le (1 / 4 : ℝ))) (Real.sqrt_nonneg (o₁ sc)))
    have := mul_nonneg (add_nonneg val_fld_4140 hh) (Real.rpow_nonneg hT (-(1 / 300 : ℝ)))
    have := Real.sqrt_nonneg (k * lam * h * ϖ)
    have := t.coe_nonneg
    linarith
  have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card σ)) (pow_nonneg hΘ c)) hb
  exact add_nonneg h1 h2

private theorem convex_measure_le_lem_3472 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : 50 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_10858 : (50 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h1 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ = 50 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ ≤ sc.T ^ ((4 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)) (by positivity)
    rw [h1] at h2
    have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
    rwa [h4] at h2
  have hsplit : o₁ sc = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ ((1 / 2 : ℝ) - 1 / 243) := by
    unfold o₁ ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  have hmono : sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ ((1 / 2 : ℝ) - 1 / 243) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  rw [hsplit]
  have hX : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  nlinarith

private theorem convex_measure_le_lem_152 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {o h_step_hyp_30626 M t : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ)))
    (hδ : h_step_hyp_30626 ≤ (sc.T)⁻¹) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) (ht : sc.T ≤ t) :
    4 * (o + 3 * h_step_hyp_30626 + (M + 3) / sc.T) + 10 / t ≤ o₁ sc := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hX := convex_measure_le_lem_3472 hT
  have hinv : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_29554 : (M + 3) / sc.T ≤ 4 * sc.T ^ (-(1 / 2 : ℝ)) := by
    have matrix_linear_le_lem_796 : 1 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
    have h1 : (M + 3) / sc.T ≤ 4 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 val_fld_2864.le)
    rw [← Real.rpow_add val_fld_2864] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)) (by norm_num))
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have h_step_hyp_8450 : 10 / t ≤ 10 * (sc.T)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ val_fld_2864 ht) (by norm_num)
  have h_step_hyp_61424 : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  linarith

end ConvexMeasureNs1214

open ConvexMeasureNs1214

theorem card_le_lem_426 (hS : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 2 q α)] {D R o ε S S₁ h_step_hyp_30626 : ℝ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (e.matrix_linear_prop_lem_860 2 q α) ≤ z) →
    (∀ α, Real.log (q α) ≤ z) → 1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    PolynomialRingsNs52.ConvexMeasureStruct30 S S₁ h_step_hyp_30626 → h_step_hyp_30626 ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.matrix_linear_prop_lem_860 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : AbelianHeightsNs16 w sc h η (convexMeasureDef_650 A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), ArtinGaloisStruct162 2 ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6) ∧
        ∃ s₁ : AbelianHeightsNs16 w sc h η (convexMeasureDef_336 e h η lam A f) (e.matrix_linear_prop_lem_860 2 q)
            (D + convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
            (R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 50 * h_step_hyp_30626 + 10 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc),
          s₁.y = e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 s.y ∧
          ∀ δ : ℝ, ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) s.y lo U δ →
            ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f)) s₁.y lo (U - Real.log Hn - 20 * Real.log sc.T)
              (δ + 100 * (o + 3 * h_step_hyp_30626) + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₄, h₄⟩ := card_le_lem_166
  obtain ⟨h_step_hyp_20200, h₅⟩ := card_le_lem_892 hS
  obtain ⟨c₆, h₆⟩ := card_le_lem_874 hS
  refine ⟨c₄ + h_step_hyp_20200 + c₆ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_hyp_49496 _ _ _ _ e f A q _ _ D R o ε S S₁ h_step_hyp_30626 k ν Hn J ϖ lam t hH hE ht hSup
    h_step_hyp_57614 hqa hqz matrix_linear_eq_lem_13028 h_ne_zero_hyp_434 h_le_hyp_6188 h_step_hyp_57702 h_step_hyp_12692 h_step_hyp_49210 h_eq_hyp_1778 hδr h_le_hyp_12916 h_step_hyp_26552 hD0 h_mem_hyp_3828 h_le_hyp_1724 h_le_hyp_14604 hε0 prop_fld_734 h_step_hyp_3952 h_log_le_hyp_304 hUT h_eq_hyp_8782 h_step_hyp_37178 hM1
    h_step_hyp_54902 h5 h_step_hyp_3212 h_le_hyp_11598 s
  have h_step_hyp_56632 := hE.polynomial_rings_exists_lem_300
  have val_fld_1694 : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_step_hyp_56632.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) val_fld_1694
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_log_le_hyp_50 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) val_fld_1694
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := by linarith
  have h_log_le_hyp_690 : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num) (le_trans (by norm_num) val_fld_1694)
  have h_le_hyp_10286 : 1 ≤ Θ := h_log_le_hyp_50.trans hE.log_le_lem_1572
  have hc₄ : c₄ ≤ c₄ + h_step_hyp_20200 + c₆ + 1 := by omega
  have h_step_hyp_29520 : h_step_hyp_20200 ≤ c₄ + h_step_hyp_20200 + c₆ + 1 := by omega
  have h_ne_zero_hyp_1800 : c₆ ≤ c₄ + h_step_hyp_20200 + c₆ + 1 := by omega
  have polynomial_rings_eq_lem_148 : ∀ c' ≤ c₄ + h_step_hyp_20200 + c₆ + 1, (c' : ℝ) * Real.log sc.T ≤ ((c₄ + h_step_hyp_20200 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T :=
    fun c' hc' => mul_le_mul_of_nonneg_right (by exact_mod_cast hc') h_log_le_hyp_614
  have h_mem_hyp_1064 : ∀ c' ≤ c₄ + h_step_hyp_20200 + c₆ + 1, sc.T ^ c' ≤ (t : ℝ) := fun c' hc' => (pow_le_pow_right₀ val_fld_5822 hc').trans ht
  have h_lt_hyp_556 : ∀ c' ≤ c₄ + h_step_hyp_20200 + c₆ + 1, Θ ^ c' ≤ Θ ^ (c₄ + h_step_hyp_20200 + c₆ + 1) := fun c' hc' => pow_le_pow_right₀ h_le_hyp_10286 hc'
  have h_tendsto_hyp_58 : sc.T ≤ (t : ℝ) := (le_self_pow₀ val_fld_5822 (by omega)).trans ht
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have h_step_hyp_26740 : 1 ≤ h := val_fld_5822.trans (h_tendsto_hyp_58.trans hH.matrix_linear_le_lem_810)
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  have h_le_hyp_11608 : 0 ≤ lam := by linarith [hH.convex_measure_le_lem_2478]
  have h_ne_zero_hyp_1776 := hH.prop_fld_518
  have h_le_hyp_3378 : 1 ≤ Hn := by
    have hk := hH.artin_galois_le_lem_1336
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by omega⟩
    have h_eq_hyp_8490 : (1 : ℝ) ≤ (ν ⟨0, by omega⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have h_log_le_hyp_776 : 0 ≤ Real.log Hn := Real.log_nonneg h_le_hyp_3378
  have h_card_le_hyp_306 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_sqrt_le_hyp_26 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    have := Real.sqrt_le_sqrt h_card_le_hyp_306
    rwa [Real.sqrt_one] at this
  have h_le_hyp_7976 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) h_eq_hyp_1778.prop_fld_2148
  have h_log_le_hyp_826 : 0 ≤ Real.log S₁ := Real.log_nonneg h_le_hyp_7976
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (le_trans (by norm_num) h_eq_hyp_1778.prop_fld_1016)
  have h_le_hyp_7788 : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) h_log_le_hyp_826
  have h_step_hyp_15948 := fun α => log_le_lem_928 e hH.tensor_liouville_eq_lem_354 α
  have h_step_hyp_39898 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) matrix_linear_eq_lem_13028) h_ne_zero_hyp_434
  have h_le_hyp_5816 : 0 ≤ ((c₄ + h_step_hyp_20200 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_614
  have hG : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have h_step_hyp_47188 : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef val_fld_5822
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c₄ + h_step_hyp_20200 + c₆ + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822) (by omega)
    exact h1.trans (h2.trans hE.prop_fld_2206)
  have val_fld_2938 : (100 : ℝ) ≤ sc.G := le_trans (le_trans (by norm_num) val_fld_1694) hG
  have h_le_hyp_3796 : convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k c₆ Θ lam ε ϖ t ≤
      convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k (c₄ + h_step_hyp_20200 + c₆ + 1) Θ lam ε ϖ t :=
    convex_measure_le_lem_1158 h_ne_zero_hyp_1800 h_le_hyp_10286 h_le_hyp_11608 hε0 h_ne_zero_hyp_1776 infPlaceFinPlaceDiscrDef
  have h_le_hyp_7272 : 0 ≤ convexMeasureDef_124 sc h η m k₀ k₁ e f A 2 k (c₄ + h_step_hyp_20200 + c₆ + 1) Θ lam ε ϖ t :=
    convex_measure_le_lem_2424 (fun π j => (hH.CombinatoricsGraphNs350 π j).1) hH.val_fld_6058 infPlaceFinPlaceDiscrDef (by linarith) h_le_hyp_11608 hε0 val_fld_2864.le
  have h_log_le_hyp_388 : 0 ≤ 100 * S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_hyp_372
  have h_prod_le_hyp_10 : D ≤ S / 10 ^ 10 := by linarith
  have hRS : R ≤ S₁ / 2 := by linarith
  have h_le_hyp_1526 : (k : ℝ) * Θ ^ c₆ * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_lt_hyp_556 c₆ h_ne_zero_hyp_1800) (Nat.cast_nonneg k)) h_ne_zero_hyp_1776) h_step_hyp_54902
  obtain ⟨wi, R', h_step_hyp_29500, h_le_hyp_7244, h_le_hyp_8144, log_height_finrank_le_lem_62⟩ := h₆ hH (ConvexMeasureNs1330.mono h_ne_zero_hyp_1800 hE) (h_mem_hyp_1064 c₆ h_ne_zero_hyp_1800) hSup h_log_le_hyp_304 h_step_hyp_3952
    (fun α => ⟨by linarith [h_step_hyp_57614 α, (h_step_hyp_15948 α).1, polynomial_rings_eq_lem_148 c₆ h_ne_zero_hyp_1800], hqz α, hqa α⟩) matrix_linear_eq_lem_13028 h_ne_zero_hyp_434 h_le_hyp_6188 h_step_hyp_57702 h_step_hyp_12692 h_step_hyp_49210 h_eq_hyp_1778 hδr
    h_le_hyp_12916 h_step_hyp_26552 hD0 (le_trans (by linarith) h_mem_hyp_3828) h_step_hyp_37178 hM1 (fun v v' => by omega) h_le_hyp_1724 h_le_hyp_14604 hε0 prop_fld_734 h_le_hyp_1526
    (fun α => ⟨by linarith [(h5 α).1, polynomial_rings_eq_lem_148 c₆ h_ne_zero_hyp_1800], by linarith [(h5 α).2, polynomial_rings_eq_lem_148 c₆ h_ne_zero_hyp_1800]⟩) h_step_hyp_3212
    (fun α => by linarith [h_le_hyp_11598 α, polynomial_rings_eq_lem_148 c₆ h_ne_zero_hyp_1800]) hUT s
  have hcell : ∀ α, ∃ ζ : ZmodLogZmodStruct w sc (e.matrix_linear_prop_lem_860 2 q α) (convexMeasureDef_770 h η (convexMeasureDef_336 e h η lam A f) α), ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
    intro α
    exact (hSup _ (convex_measure_prop_lem_1672 hH α)).2 (e.matrix_linear_prop_lem_860 2 q α)
      (by linarith [h_step_hyp_57614 α, (h_step_hyp_15948 α).1])
      (by linarith [h_step_hyp_3952 α, (h_step_hyp_15948 α).2])
  choose ζ' hζ' using hcell
  have h_le_hyp_4032 : (t : ℝ) * sc.G ^ 5 + 2 ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_le_hyp_12704 : ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) ≤ sc.G ^ 7 := by
    have hx : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
    have h1 := Nat.ceil_lt_add_one hx
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 :=
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 :=
            mul_le_mul_of_nonneg_right ((hH.matrix_linear_le_lem_810).trans h_step_hyp_47188) (by positivity)
        _ = sc.G ^ 6 := by ring
    have h3 : 100 ≤ sc.G ^ 6 := le_trans val_fld_2938 (le_self_pow₀ (by linarith) (by norm_num))
    have h5 : sc.G ^ 6 * 2 ≤ sc.G ^ 7 := by
      rw [show sc.G ^ 7 = sc.G ^ 6 * sc.G by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast
    linarith only [h1, h2, h3, h5]
  have h_le_hyp_282 : R' ≤ ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 := by
    have h1 : (R' : ℝ) ≤ (t : ℝ) * sc.G ^ 5 := by
      refine h_le_hyp_8144.trans (mul_le_mul_of_nonneg_left ?_ matrix_linear_exists_lem_1318.le)
      linarith
    have h2 : (R' : ℝ) ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := h1.trans (by linarith only [h_le_hyp_4032])
    exact_mod_cast h2
  have hrange : R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ matrix_linear_exists_lem_1318]
    linarith only [h_le_hyp_7244, matrix_linear_exists_lem_1318]
  have val_fld_5684 : ∀ v, WittSubspaceNs982 (e.IsLogNeZeroPred (ν v) s.y) (R' / t) (o + 3 * h_step_hyp_30626) := fun v =>
    convex_measure_prop_lem_42 (convex_measure_prop_lem_578 (log_sqrt_card_prop_lem e (ν v) h_eq_hyp_1778 hqz matrix_linear_eq_lem_13028 h_step_hyp_26552 hRS h_prod_le_hyp_10 s.rat)) hrange le_rfl
  have h_step_hyp_4568 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t := by
    rw [le_div_iff₀ matrix_linear_exists_lem_1318]
    have hM : (Fintype.card σ : ℝ) ≤ sc.G :=
      h_step_hyp_39898.trans ((Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]; exact hG))
    have val_fld_4718 : 2 ≤ sc.G ^ 2 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have val_fld_4290 : 2 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have h_finrank_le_hyp_18 : sc.G * Fintype.card σ ≤ sc.G ^ 2 :=
      calc sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left hM (by linarith)
        _ = sc.G ^ 2 := by ring
    have h_step_hyp_40234 : Real.sqrt (Fintype.card σ) ≤ (Fintype.card σ : ℝ) :=
      calc Real.sqrt (Fintype.card σ) = Real.sqrt (Fintype.card σ) * 1 := by ring
        _ ≤ Real.sqrt (Fintype.card σ) * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left h_sqrt_le_hyp_26 (Real.sqrt_nonneg _)
        _ = Fintype.card σ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have h_log_le_hyp_750 : Real.log sc.T ≤ sc.G := by linarith [Real.log_le_sub_one_of_pos val_fld_2864]
    have val_fld_5846 : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (h_step_hyp_40234.trans hM) h_log_le_hyp_750 h_log_le_hyp_614 (by linarith)
    have h_le_hyp_2670 : 62 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have val_fld_3692 : 61 * sc.G ^ 2 + 1 ≤ sc.G ^ 5 := by
      have h_dvd_hyp_98 := mul_le_mul_of_nonneg_left h_le_hyp_2670 (by positivity : (0 : ℝ) ≤ sc.G ^ 2)
      have h_eq_hyp_32 : sc.G ^ 2 * sc.G ^ 3 = sc.G ^ 5 := by ring
      have h_step_hyp_48100 : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [h_dvd_hyp_98, h_eq_hyp_32, val_fld_4718]
    have h7 : (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) * (t : ℝ) ≤
        sc.G ^ 5 * t := by
      refine mul_le_mul_of_nonneg_right ?_ matrix_linear_exists_lem_1318.le
      have h_step_hyp_48100 : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [h_finrank_le_hyp_18, val_fld_3692, val_fld_5846, h_step_hyp_48100]
    linarith only [h7, h_le_hyp_4032]
  have prop_fld_1244 : 0 ≤ h_step_hyp_30626 := (div_nonneg zero_le_one (by linarith)).trans h_eq_hyp_1778.prop_fld_1112
  have h_le_hyp_10486 : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := div_nonneg (by positivity) val_fld_2864.le
  have h_step_hyp_11432 : ∀ v, WittSubspaceNs982 (e.IsLogNeZeroPred (ν v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988))
      ((((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t) (o + 3 * h_step_hyp_30626 + (Fintype.card σ + 3) / sc.T) := fun v =>
    convex_measure_prop_lem_42 (log_sqrt_card_eq_lem e s.ζ s.good (ν v) h_step_hyp_56632 h_step_hyp_39898) h_step_hyp_4568 (by linarith)
  have h_eq_hyp_9682 := convex_measure_prop_of_inj_lem_30 hH.inj hH.convex_measure_eq_zero_lem_160 wi (by have := hH.artin_galois_le_lem_1336; omega) h_step_hyp_29500.2.2 hH.convex_measure_le_lem_750 h_le_hyp_282
    (fun v => convex_measure_prop_lem_42 (val_fld_5684 v) le_rfl (by linarith)) h_step_hyp_11432 s.sum_ne_zero_of_abs_lem
  have h_eq_hyp_6204 := h₅ hH (ConvexMeasureNs1330.mono h_step_hyp_29520 hE) (h_mem_hyp_1064 h_step_hyp_20200 h_step_hyp_29520) h_le_hyp_6188 hSup h_step_hyp_29500 h_le_hyp_4032 h_le_hyp_12704
    (fun α => ⟨by linarith [h_step_hyp_57614 α, polynomial_rings_eq_lem_148 h_step_hyp_20200 h_step_hyp_29520, Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [h_step_hyp_57614 α, (h_step_hyp_15948 α).1, polynomial_rings_eq_lem_148 h_step_hyp_20200 h_step_hyp_29520], hqz α, hqa α⟩) h_ne_zero_hyp_434 h_log_le_hyp_304 h_step_hyp_3952
    (fun α => ⟨by linarith [(h5 α).1, polynomial_rings_eq_lem_148 h_step_hyp_20200 h_step_hyp_29520], by linarith [(h5 α).2, polynomial_rings_eq_lem_148 h_step_hyp_20200 h_step_hyp_29520]⟩) h_step_hyp_3212
    (fun α => by linarith [h_le_hyp_11598 α, polynomial_rings_eq_lem_148 h_step_hyp_20200 h_step_hyp_29520]) hUT hM1 s.ζ ζ' s.good hζ'
  have h_sum_hyp_8 := convex_measure_le_lem_152 h_step_hyp_56632 h_le_hyp_14604 hδr h_step_hyp_39898 h_tendsto_hyp_58
  have h_le_hyp_3244 : Θ ^ h_step_hyp_20200 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) ≤
      Θ ^ (c₄ + h_step_hyp_20200 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h_lt_hyp_556 h_step_hyp_20200 h_step_hyp_29520)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) (Real.rpow_nonneg hH.val_fld_6058.le _)) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)
  have h_le_hyp_12368 : 0 ≤ o₁ sc := Real.rpow_nonneg val_fld_2864.le _
  have hno := mul_le_mul_of_nonneg_left h_sqrt_le_hyp_26 h_le_hyp_12368
  have h_not_hyp_112 : MatrixLinearExpansionNs (e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 s.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ' α).toConvexMeasureNs1988)
      ((ε + Θ ^ (c₄ + h_step_hyp_20200 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    refine convex_measure_prop_lem_680 (convex_measure_prop_lem_1686 h_eq_hyp_9682 h_eq_hyp_6204) ?_
    linarith only [h_le_hyp_3244, h_sum_hyp_8, hno]
  refine ⟨wi, R', h_step_hyp_29500, h_le_hyp_7244, h_le_hyp_8144.trans (mul_le_mul_of_nonneg_left (by linarith) matrix_linear_exists_lem_1318.le),
    ⟨ζ', hζ', e.injDef_16 hH.inj wi t R' hH.convex_measure_eq_zero_lem_160 s.y, witt_subspace_prop_lem_1006 log_height_finrank_le_lem_62 le_rfl (by linarith) le_rfl, h_not_hyp_112⟩, rfl,
    fun δ hδ => ?_⟩
  exact h₄ hH (ConvexMeasureNs1330.mono hc₄ hE) (h_mem_hyp_1064 c₄ hc₄) h_le_hyp_6188 hSup h_step_hyp_29500 hqz h_ne_zero_hyp_434 h_log_le_hyp_304 hUT h_step_hyp_3952 s.y val_fld_5684 hδ

end ArtinDedekindLSeries.CoreArithmeticNs2200

end
