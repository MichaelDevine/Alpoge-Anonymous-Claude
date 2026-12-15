module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.FullConvexMeasure1686
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2072CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2072CoreArithmeticEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3296LogLe940

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1188

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter

open Classical

open ArtinDedekindLSeries.ConvexMeasureNs188 (Node2)

theorem combinatorics_graph_prop_lem_1564 {Γ : Type} [Fintype Γ] {w : CombinatoricsGraphNs232} {y y' y'' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e)
    (h' : MatrixLinearExpansionNs y' y'' e') : MatrixLinearExpansionNs y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem combinatorics_graph_prop_lem_1370 {Γ : Type} [Fintype Γ] {w : CombinatoricsGraphNs232} {y y' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e)
    (he : e ≤ e') : MatrixLinearExpansionNs y y' e' := fun X hX => (h X hX).trans he

theorem combinatorics_graph_lt_lem_560 : IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩

theorem combinatorics_graph_prop_lem_102 {Γ : Type} [Fintype Γ] {w : CombinatoricsGraphNs232} {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ)
    {z z' : Node2 → ConvexMeasureNs1988 w Γ} (h : ∀ v, MatrixLinearExpansionNs (z v) (z' v) 0) :
    MatrixLinearExpansionNs (convexMeasureDef_876 ϖ R z) (convexMeasureDef_876 ϖ R z') (6 * (ϖ : ℝ)⁻¹) := by
  have h1 := MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 combinatorics_graph_lt_lem_560 (by norm_num) hϖ R
    (z := fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (z (injAbsDef_2 i)))
    (z' := fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (z' (injAbsDef_2 i))) (e := 0)
    (fun i => by
      have := MatrixLinearExpansionNs.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (h (injAbsDef_2 i))
      rw [mul_zero] at this
      exact this)
  intro X hX
  have h2 := MatrixLinearExpansionNs.smul 3 h1 X hX
  unfold convexMeasureDef_876
  refine h2.trans (le_of_eq ?_)
  push_cast
  ring

theorem combinatorics_graph_prop_lem_676 {Γ : Type} [Fintype Γ] {w : CombinatoricsGraphNs232} {c : ℝ≥0} (hc : c ≠ 0) {Z P : ConvexMeasureNs1988 w Γ}
    (h : MatrixLinearExpansionNs (ConvexMeasureNs1988.smul c⁻¹ Z) P 0) : MatrixLinearExpansionNs Z (ConvexMeasureNs1988.smul c P) 0 := by
  intro X hX
  have e0 : c⁻¹ • Z.Y X = P.Y X := dist_le_zero.1 (h X hX)
  show dist (Z.Y X) (c • P.Y X) ≤ 0
  rw [← e0, smul_smul, mul_inv_cancel₀ hc, one_smul, dist_self]

theorem combinatorics_graph_le_lem_1436 {Y T τ h Q : ℝ} {n c : ℕ} (h_le_hyp_11368 : 1 ≤ Y) (h_le_hyp_13692 : 100 ≤ T) (h_step_hyp_26740 : 100 * T ≤ h) (hc : 2 ≤ c)
    (hτ : T * h⁻¹ ≤ τ) (hQ : Y ^ (3 * n) * (h * T) ^ c ≤ Q) : 10 * Y ^ n * T ≤ τ * Q := by
  have val_fld_2864 : 0 < T := by linarith
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have h_le_hyp_8702 : 0 ≤ τ := le_trans (by positivity) hτ
  have e1 : Y ^ n ≤ Y ^ (3 * n) := pow_le_pow_right₀ h_le_hyp_11368 (by omega)
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * T := by nlinarith
  have e2 : (h * T) ^ 2 ≤ (h * T) ^ c := pow_le_pow_right₀ h_le_hyp_4734 hc
  have matrix_linear_eq_lem_9940 : 10 * h ≤ (h * T) ^ 2 := by nlinarith
  have h_lt_hyp_922 : 0 < Y ^ n := by positivity
  have key : 10 * h * Y ^ n ≤ Y ^ (3 * n) * (h * T) ^ c := by
    calc 10 * h * Y ^ n ≤ (h * T) ^ c * Y ^ (3 * n) := mul_le_mul (matrix_linear_eq_lem_9940.trans e2) e1 h_lt_hyp_922.le (by positivity)
      _ = _ := by ring
  calc 10 * Y ^ n * T = (T * h⁻¹) * (10 * h * Y ^ n) := by
        rw [show (T * h⁻¹) * (10 * h * Y ^ n) = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ infPlaceFinPlaceDiscrDef.ne',
          mul_one]
    _ ≤ τ * (Y ^ (3 * n) * (h * T) ^ c) := mul_le_mul hτ key (by positivity) h_le_hyp_8702
    _ ≤ τ * Q := mul_le_mul_of_nonneg_left hQ h_le_hyp_8702

set_option maxHeartbeats 800000 in
theorem card_le_lem_108 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → ConvexMeasureNs1482.IsTendstoEqPred20 sc → Nonempty σ₀ →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : ∀ a : σ₀, w.ConvexMeasureNs1206 sc Q₁ ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).convex_measure_eq_lem_2594 h η))
      (J₀ : ∀ α : σ₀ × Fin (r + 1), w.ConvexMeasureNs1206 sc Q₀ ((IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η)),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      MatrixLinearExpansionNs (convexMeasureDef_876 (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J a).toArtinGaloisNs814.toConvexMeasureNs1988)))
        (ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_hyp_12234, hN⟩ := CoreArithmeticNs3296.log_le_lem_940 hH hT
  refine ⟨h_step_hyp_12234, fun ce hce A => ?_⟩
  obtain ⟨c1, hN⟩ := hN ce hce (A + 1)
  refine ⟨max c1 (⌈729 * (|A| + 3)⌉₊ + 2000), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have norm_le_lem_26 : ⌈729 * (|A| + 3)⌉₊ + 2000 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η m r σ₀ _ _ g h_step_hyp_62178 h_step_hyp_55878 h1r hrm hmn h_step_hyp_33998 h_step_hyp_56632 coeff_ne_zero_of_val_lem Q₁ Q₀ _ _ hQ diff_on_diff_exists_lem_8 h_step_hyp_43780 J J₀ R' h_le_hyp_4870 h_le_hyp_972
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_4388 : (100 : ℝ) ≤ Θ := h_step_hyp_55878.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_2590 : 2000 ≤ c := by omega
  have prop_fld_1586 : Θ ^ c ≤ sc.T := h_step_hyp_55878.pow_le
  have h_le_hyp_13918 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_hyp_10286 (by omega)) prop_fld_1586
  have h_le_hyp_8220 : sc.T ^ 2 ≤ h := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_62178.prop_fld_1688
  have h_step_hyp_26740 : 100 * sc.T ≤ h := by nlinarith
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have val_fld_2938 : h ≤ sc.G := by
    have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le val_fld_5822
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ h_mem_hyp_2814 (by omega)
      _ ≤ sc.G := h_step_hyp_62178.prop_fld_2206
  set ϖ : ℝ≥0 := Real.toNNReal (2 / 5 * h) with h_step_hyp_1674
  have h_eq_hyp_7222 : (ϖ : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have h_ne_zero_hyp_1776 : 0 < ϖ := by rw [← NNReal.coe_pos, h_eq_hyp_7222]; positivity
  have h_le_hyp_1090 : sc.T ≤ ϖ := by rw [h_eq_hyp_7222]; nlinarith
  have h_le_hyp_7598 : (ϖ : ℝ) ≤ sc.G := by rw [h_eq_hyp_7222]; nlinarith
  have h_step_hyp_49394 : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have h_lt_hyp_774 : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [h_step_hyp_49394]; nlinarith
  have h_mem_hyp_2508 : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by rw [h_step_hyp_49394]; nlinarith
  have h_card_le_hyp_364 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := h_step_hyp_55878.names
  have h_step_hyp_45820 : (Fintype.card σ₀ : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_mem_hyp_2508) h_card_le_hyp_364
  have h_le_hyp_2382 : (r : ℝ) + 1 ≤ Θ := le_trans (by exact_mod_cast hrM) h_card_le_hyp_364
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ (1000 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans prop_fld_1586
    have e : ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    calc Θ ^ 2 = ((Θ ^ 2) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := e.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h_le_hyp_5096 : Θ + 3 ≤ Θ ^ 2 := by nlinarith
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have artin_galois_eq_lem_782 : (r : ℝ) + ((0 : ℕ) : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Nat.cast_zero, add_zero]; linarith
  have h_nonempty_hyp_44 : sc.ω.S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun hS => by
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := h_nonempty_hyp_44
  have h_step_hyp_11512 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.prop_fld_2172 P hP) (sc.computable_exists_lem_38 P hP).2
  have hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ :=
    combinatorics_graph_le_lem_1436 (by linarith) h_le_hyp_13692 h_step_hyp_26740 (by omega) h_step_hyp_62178.prop_fld_2040 h_step_hyp_43780
  have hQ' : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 ≤ Q₁ := by
    have : 3 ^ r * ((r : ℝ) + 1) * (Q₀ : ℝ) * sc.T ^ 10 = (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
    rw [this]; exact hQ
  have h_le_hyp_14768 : (ϖ : ℝ) * sc.G ^ 2 ≤ R' := by rw [h_eq_hyp_7222]; exact h_le_hyp_4870
  have hB := Full.convex_measure_prop_of_log_card_lem_14 h_step_hyp_56632 (fun a => (J a).convex_measure_eq_lem_2594) (fun a => (J a).le_one) J artin_galois_eq_lem_782 hnm hQ'
    diff_on_diff_exists_lem_8 hq' h_le_hyp_1090 h_le_hyp_7598 h_le_hyp_14768 (le_refl (Fintype.card σ₀ * R'))
  have hρ : ∀ v, Full.zmodAbsDef 0 v = 0 := by intro v; cases v <;> simp [Full.zmodAbsDef]
  have hA := combinatorics_graph_prop_lem_102 h_ne_zero_hyp_1776 (Fintype.card σ₀ * R')
    (z := fun v => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
      (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J a).toArtinGaloisNs814.toConvexMeasureNs1988)))
    (z' := fun v => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => Q₀) v (Full.zmodAbsDef 0 v)
      (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : σ₀ × Fin (r + 1) => Q₁) (Full.zmodAbsDef 0 v) fun α => J α.1))
    (fun v => by
      dsimp only
      rw [hρ v]
      exact CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 v 0 (CoreArithmeticNs2072.core_arithmetic_eq_lem_12242 w r J))
  have h_step_hyp_49442 : ∀ a, MatrixLinearExpansionNs (Full.zmodDef_10 r 0 (J a) Q₀ ϖ R')
      (ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun β : Unit × Fin (r + 1) => (J₀ (a, β.2)).toArtinGaloisNs814.toConvexMeasureNs1988))
      (Θ ^ (-(A + 1))) := fun a =>
    hN c hc1 Θ B x w sc h η m r (Fintype.card (σ₀ × Fin (r + 1))) (g a) h_step_hyp_62178 h_step_hyp_55878 hrM h1r hrm hmn
      ⟨fun _ k => h_step_hyp_33998.1 a k, fun _ k => h_step_hyp_33998.2 a k⟩ h_step_hyp_56632 Q₁ Q₀ hQ diff_on_diff_exists_lem_8 h_step_hyp_43780 (J a) (fun l => J₀ (a, l)) R'
      h_le_hyp_4870 h_le_hyp_972
  have h_ne_zero_hyp_562 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have hE := combinatorics_graph_prop_lem_676 h_ne_zero_hyp_562
    (CoreArithmeticNs2072.core_arithmetic_eq_of_zmod_lem_210 w r h1r (q' := Q₀) fun a l => (J₀ (a, l)).toArtinGaloisNs814.toConvexMeasureNs1988)
  set ε : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ 6)) with h_step_hyp_16728
  have h_exp_le_hyp_48 : ConvexMeasureNs1482.tendstoDef sc 6 = ε := rfl
  have hu : (ϖ : ℝ)⁻¹ ≤ ε := by
    have h1 : (ϖ : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ val_fld_2864 h_le_hyp_1090
    have h2 : sc.T⁻¹ ≤ ε := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith
  have h_sum_le_hyp_16 : ε * 10 ^ 6 ≤ Θ ^ (-A) := by
    have h1 : ε ≤ (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) prop_fld_1586 (by norm_num)
    have h2 : (Θ ^ c) ^ (-((1 / 3 : ℝ) ^ 6)) = Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660.le]; ring_nf
    have h_step_hyp_61688 : (729 * (|A| + 3) : ℝ) ≤ c :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈729 * (|A| + 3)⌉₊ ≤ c by omega))
    have h3 : Θ ^ (-((c : ℝ) * (1 / 3) ^ 6)) ≤ Θ ^ (-(A + 3)) :=
      Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by have := le_abs_self A; nlinarith)
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 3)) * Θ ^ ((3 : ℕ) : ℝ) := by
      rw [← Real.rpow_add h_le_hyp_6660]; congr 1; push_cast; ring
    rw [Real.rpow_natCast] at hsplit
    have h_le_hyp_2042 : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
      calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
        _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_hyp_4388 3
    have hp : 0 ≤ Θ ^ (-(A + 3)) := (Real.rpow_pos_of_pos h_le_hyp_6660 _).le
    rw [h2] at h1
    nlinarith
  have hxA : Θ ^ (-(A + 1)) * 100 ≤ Θ ^ (-A) := by
    have hsplit : Θ ^ (-A) = Θ ^ (-(A + 1)) * Θ ^ ((1 : ℕ) : ℝ) := by
      rw [← Real.rpow_add h_le_hyp_6660]; congr 1; push_cast; ring
    rw [Real.rpow_natCast, pow_one] at hsplit
    have hp : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_le_hyp_6660 _).le
    nlinarith
  have hsq : Real.sqrt (∑ _a : σ₀, (Θ ^ (-(A + 1))) ^ 2) = Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (Real.rpow_pos_of_pos h_le_hyp_6660 _).le]
  have hD := MatrixLinearExpansionNs.tensorLiouvilleDef_10 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : σ₀ × Fin (r + 1) => Q₀))
    (combinatorics_graph_prop_lem_1370 (MatrixLinearExpansionNs.coreArithmeticDef_34 h_step_hyp_49442) (le_of_eq hsq))
  have h_sqrt_hyp_56 : Real.sqrt (Fintype.card σ₀) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.sqrt_le_sqrt (by exact_mod_cast h_mem_hyp_2508)
  have h_lt_hyp_2078 : 1 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    Real.one_le_sqrt.2 (by exact_mod_cast (le_trans (by omega) hrM))
  have hx0 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_le_hyp_6660 _).le
  have h_ne_zero_hyp_1368 : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos h_le_hyp_6660 _).le
  have hε0 : 0 ≤ ε := (Real.rpow_pos_of_pos val_fld_2864 _).le
  have linear_recurrence_eq_lem_486 : Real.sqrt (Fintype.card σ₀) * Θ ^ (-(A + 1)) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (Θ ^ (-A) / 100) :=
    mul_le_mul h_sqrt_hyp_56 (by linarith) hx0 (by positivity)
  have linear_recurrence_eq_lem_500 : Θ ^ (-A) ≤ Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    le_mul_of_one_le_right h_ne_zero_hyp_1368 h_lt_hyp_2078
  have core_arithmetic_eq_lem_7230 := combinatorics_graph_prop_lem_1564 (combinatorics_graph_prop_lem_1564 (combinatorics_graph_prop_lem_1564 hA hB.1) hD) hE
  intro X hX
  refine (core_arithmetic_eq_lem_7230 X hX).trans ?_
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1188
