module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists12
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
import Proofs.CoreArithmetic.CoreArithmeticNs24ArtinGaloisNs38Part3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1688

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_exists_of_log_lem_6 {S ε PolynomialRingsNs1156 ComplexAnalyticNs18 δ K : ℝ} (ω : ConvexMeasureNs10) (hS : 100 ≤ S) (hε : 1 / S ≤ ε)
    (hε₁ : ε ≤ 1) (hΛ : S ^ 10 ≤ ω.Λ) (h_lt_hyp_906 : 0 ≤ PolynomialRingsNs1156) (h_le_hyp_7732 : 0 ≤ ComplexAnalyticNs18) (hK0 : 0 ≤ K) (hRs : PolynomialRingsNs1156 ≤ S)
    (hBs : ComplexAnalyticNs18 ≤ S) (l : List w.A.M.F) (hl : ∀ x ∈ l, ∃ s, IsRat w.d s PolynomialRingsNs1156 ComplexAnalyticNs18 ∧ dist s x ≤ δ)
    (h_eq_hyp_6198 : (l.length : ℝ) * (PolynomialRingsNs1156 + ε) ≤ S) (h_log_le_hyp_1098 : (l.length : ℝ) * (ComplexAnalyticNs18 + K) ≤ S)
    (hK : 10 ^ 4 * ((l.length : ℝ) * (PolynomialRingsNs1156 + ε) + 1) * Real.log S ≤ K) :
    ∃ u, IsRat w.d u (l.length * (PolynomialRingsNs1156 + ε)) (l.length * (ComplexAnalyticNs18 + K)) ∧
      dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * (δ + ε) := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  induction l with
  | nil => exact ⟨0, by simpa using IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350, by simp⟩
  | cons x t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h_eq_hyp_6198 h_log_le_hyp_1098 hK ⊢
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t.length := Nat.cast_nonneg _
    obtain ⟨s, hs, artin_galois_eq_lem_3870⟩ := hl x (by simp)
    have h_step_hyp_13734 : 10 ^ 4 * ((t.length : ℝ) * (PolynomialRingsNs1156 + ε) + 1) * Real.log S ≤ K :=
      le_trans (by gcongr; nlinarith) hK
    obtain ⟨u', hu', hud⟩ := ih (fun y hy => hl y (by simp [hy])) (by nlinarith) (by nlinarith) h_step_hyp_13734
    obtain ⟨u, hu, hd, -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS hε hε₁ hRs (by nlinarith) hBs (by nlinarith) hΛ
      hs hu'
    refine ⟨u, hu.mono (by nlinarith) ?_, ?_⟩
    · have : 10 ^ 4 * (PolynomialRingsNs1156 + (t.length : ℝ) * (PolynomialRingsNs1156 + ε) + 1) * Real.log S ≤ K :=
        le_trans (by gcongr; nlinarith) hK
      nlinarith
    · simp only [List.foldr_cons]
      have h1 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 s u' x (t.foldr (· ⊞₂ ·) 0)
      have h2 := dist_triangle u (s ⊞₂ u') (x ⊞₂ t.foldr (· ⊞₂ ·) 0)
      nlinarith

private theorem zmod_eq_lem_946 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : Node2) :
    CoreArithmeticNs118 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => IsZmodZmodEqPred2 a.2 (polynomial_rings_eq_lem_6924 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // IsZmodZmodEqPred2 a.2 (polynomial_rings_eq_lem_6924 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((polynomial_rings_eq_lem_6924 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [IsZmodZmodEqPred2]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [IsZmodZmodEqPred2] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem convex_measure_prop_of_log_prod_lem_8 {S S₁ δ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (v : Node2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {R D o : ℝ}
    (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1 ≤ S₁)
    (hD : D + (r + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : WittSubspaceNs42 Y R D o) :
    WittSubspaceNs42 (IsZmodZmodPropPred44 (q' := q') v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1)
      (D + (r + 1) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 1) * δ) := by
  intro X hX
  show w.ConvexMeasureNs14 (zmodDef_268 v ρ₀ Y X) _ _ _
  obtain ⟨ω, hΛ⟩ := hr.coeff_nat_deg_sum_iff_lem
  have hS := hr.prop_fld_1016
  have hS₁ := hr.prop_fld_2148
  have h_eq_hyp_6340 := hr.prop_fld_396
  have h_eq_hyp_6786 := hr.prop_fld_560
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hr.prop_fld_1112
  have hδ1 := hr.prop_fld_2226
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg ρ₀
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_hyp_12680 : (0 : ℝ) ≤ S₁ := by linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have h_le_hyp_10570 : S₁ ^ 2 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_eq_hyp_6786
  have h_le_hyp_2310 : S₁ ≤ S₁ ^ 2 := by nlinarith
  have h_le_hyp_11148 : S ≤ S ^ 2 := by nlinarith
  have val_fld_3972 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  have h_le_hyp_1592 : (10 : ℝ) ^ 6 ≤ S₁ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hS₁ 4
    norm_num at this ⊢; linarith
  have h_log_le_hyp_388 : 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_1592 (pow_nonneg h_le_hyp_12680 2)
    calc 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 4 * S₁ ^ 2 := this
      _ = S₁ ^ 6 := by ring
  have val_fld_5668 : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h_le_hyp_4022 : 0 ≤ Real.log S := by linarith
  have h_finrank_le_hyp_28 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_le_hyp_11230 : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ prop_fld_1244]
    have : 1 ≤ S₁ * δ := by
      have h_le_hyp_9148 := hr.prop_fld_1112
      rw [div_le_iff₀ (by linarith)] at h_le_hyp_9148
      linarith
    have h2 := mul_le_mul_of_nonneg_left this h_le_hyp_12680
    calc σ ≤ S₁ * 1 := by linarith
      _ ≤ S₁ * (S₁ * δ) := h2
      _ = S₁ ^ 2 * δ := by ring
  have h_log_le_hyp_190 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ prop_fld_1244]; linarith)
  set PolynomialRingsNs1156 := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  set ComplexAnalyticNs18 := 2000 * (σ + 1) with hBs
  have h_lt_hyp_906 : 0 ≤ PolynomialRingsNs1156 := by rw [hRs]; positivity
  have h_le_hyp_7732 : 0 ≤ ComplexAnalyticNs18 := by rw [hBs]; linarith
  have h_le_hyp_13844 : ComplexAnalyticNs18 ≤ 4000 * S₁ := by rw [hBs]; linarith
  set T := S ^ 5 with hT
  set ε := 1 / T with hε
  have val_fld_1524 : 10 ^ 6 * S ^ 2 ≤ T := by
    have := mul_le_mul_of_nonneg_right val_fld_3972 (pow_nonneg hS0 2)
    calc 10 ^ 6 * S ^ 2 ≤ S ^ 3 * S ^ 2 := this
      _ = T := by rw [hT]; ring
  have h_le_hyp_13692 : 100 ≤ T := by linarith
  have h_eq_hyp_8132 : T ^ 10 ≤ ω.Λ := by
    rw [hT, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεδ : 2 * ε ≤ δ := by
    have h1 : 2 * ε ≤ 1 / S := by
      rw [hε, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact h1.trans ((one_div_le_one_div_of_le (by linarith) h_eq_hyp_6340).trans hr.prop_fld_1112)
  have prop_fld_734 : ε ≤ 1 := by linarith
  have h_ne_zero_hyp_832 : Real.log T = 5 * Real.log S := by rw [hT, Real.log_pow]; norm_num
  set K := 10 ^ 4 * (S₁ + 1) * Real.log T with hK
  have h_eq_hyp_2764 : S₁ * Real.log S ≤ S₁ ^ 2 * Real.log S := mul_le_mul_of_nonneg_right h_le_hyp_2310 h_le_hyp_4022
  have hK0 : 0 ≤ K := by rw [hK, h_ne_zero_hyp_832]; positivity
  have h_le_hyp_1374 : K ≤ 10 ^ 5 * (S₁ * Real.log S) := by
    have h1 : Real.log S ≤ S₁ * Real.log S := le_mul_of_one_le_left h_le_hyp_4022 (by linarith)
    rw [hK, h_ne_zero_hyp_832]; linarith
  have h_step_hyp_52528 : K ≤ 10 ^ 5 * S ^ 2 := by
    have h1 : S₁ * Real.log S ≤ S * S := mul_le_mul (by linarith) h_finrank_le_hyp_28 h_le_hyp_4022 hS0
    have h2 : S * S = S ^ 2 := by ring
    linarith
  have hu : MatrixLinearNs1134 fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1)) := hX.comp (zmod_eq_lem_946 v)
  obtain ⟨y₀, hy₀, hd₀⟩ := h _ hu
  have h_step_hyp_14068 : 0 ≤ R := CoreArithmeticNs24.IsRat.core_arithmetic_eventually_lem_16 hy₀
  have hrR : (0 : ℝ) ≤ r * PolynomialRingsNs1156 := mul_nonneg hr0 h_lt_hyp_906
  have h_le_hyp_13792 : (0 : ℝ) ≤ ρ₀ * PolynomialRingsNs1156 := mul_nonneg h_lt_hyp_894 h_lt_hyp_906
  have h_step_hyp_4724 : R + (r * PolynomialRingsNs1156 + ρ₀ * PolynomialRingsNs1156 + PolynomialRingsNs1156) + r + 1 ≤ S₁ := by
    have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * PolynomialRingsNs1156 + ρ₀ * PolynomialRingsNs1156 + PolynomialRingsNs1156 := by rw [hRs]; ring
    linarith
  have hrε : r * ε ≤ r := mul_le_of_le_one_right hr0 prop_fld_734
  have h_eq_hyp_9748 : (r : ℝ) * (PolynomialRingsNs1156 + ε) = r * PolynomialRingsNs1156 + r * ε := by ring
  have h_le_hyp_3864 : (r : ℝ) ≤ S₁ := by linarith
  have h_le_hyp_13680 : (ρ₀ : ℝ) ≤ S₁ := by linarith
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h_step_hyp_49376 : H (fun o => (X o).2) ≤ σ ^ 2 := by
    refine (AnalyticZeroFree.log_card_sum_le_lem_20 hL2).trans (le_trans (le_of_eq ?_) hH)
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rfl
  have h_step_hyp_58324 : ∀ i, H (fun o => IsZmodZmodLePred6 i (X o).2) ≤ σ ^ 2 := fun i =>
    (log_card_sum_le_lem_82 hL2 (fun a b hab => by simp only [hab])).trans h_step_hyp_49376
  obtain ⟨s₀, hs₀, h_step_hyp_7592, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 hL2 hσ prop_fld_1244 hδ1 h_step_hyp_49376
  have val_fld_5392 : (r : ℝ) * (ComplexAnalyticNs18 + K) ≤ 2 * 10 ^ 5 * S ^ 2 := by
    have h1 : ComplexAnalyticNs18 + K ≤ 2 * 10 ^ 5 * (S₁ * S) := by
      have h2 : S₁ * Real.log S ≤ S₁ * S := mul_le_mul_of_nonneg_left h_finrank_le_hyp_28 h_le_hyp_12680
      have h3 : S₁ ≤ S₁ * S := le_mul_of_one_le_right h_le_hyp_12680 (by linarith)
      linarith
    calc (r : ℝ) * (ComplexAnalyticNs18 + K) ≤ S₁ * (2 * 10 ^ 5 * (S₁ * S)) :=
          mul_le_mul h_le_hyp_3864 h1 (by positivity) h_le_hyp_12680
      _ = 2 * 10 ^ 5 * (S₁ ^ 2 * S) := by ring
      _ ≤ 2 * 10 ^ 5 * (S * S) := by gcongr
      _ = 2 * 10 ^ 5 * S ^ 2 := by ring
  have h_log_le_hyp_1098 : (r : ℝ) * (ComplexAnalyticNs18 + K) ≤ T := by linarith
  have hlen : ((((Finset.range r).toList.map
      (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2)).length : ℕ) : ℝ) = r := by
    rw [List.length_map, Finset.length_toList, Finset.card_range]
  have h_step_hyp_26984 := convex_measure_exists_of_log_lem_6 (w := w) (δ := δ) (K := K) ω h_le_hyp_13692 (le_of_eq hε.symm) prop_fld_734 h_eq_hyp_8132
    h_lt_hyp_906 h_le_hyp_7732 hK0 (by linarith) (by linarith)
    ((Finset.range r).toList.map (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2))
    (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨s, hs, artin_galois_eq_lem_3870, -⟩ := prime_le_of_log_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 (hX.1.comp fun a => IsZmodZmodLePred6 i a.2) hσ prop_fld_1244 hδ1 (h_step_hyp_58324 i)
      exact ⟨s, hs, artin_galois_eq_lem_3870⟩)
    (by rw [hlen]; linarith) (by rw [hlen]; exact h_log_le_hyp_1098)
    (by rw [hlen, hK]; gcongr; all_goals linarith)
  rw [hlen] at h_step_hyp_26984
  obtain ⟨u₁, hu₁, h_step_hyp_21192⟩ := h_step_hyp_26984
  have h_eq_hyp_9780 := IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 hs₀ ρ₀
  have h_eq_hyp_7468 : (ρ₀ : ℝ) * ComplexAnalyticNs18 ≤ 4000 * S := by
    have h1 := mul_le_mul h_le_hyp_13680 h_le_hyp_13844 h_le_hyp_7732 h_le_hyp_12680
    have h2 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
    linarith
  obtain ⟨tensorLiouvilleDef_56, hu₂, h_step_hyp_11414, -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω h_le_hyp_13692 (le_of_eq hε.symm) prop_fld_734 (by linarith)
    (by linarith) h_log_le_hyp_1098 (by linarith) h_eq_hyp_8132 hu₁ h_eq_hyp_9780
  have hb1 : 10 ^ 4 * (r * (PolynomialRingsNs1156 + ε) + ρ₀ * PolynomialRingsNs1156 + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have hb2 : 10 ^ 4 * (R + (r * (PolynomialRingsNs1156 + ε) + ρ₀ * PolynomialRingsNs1156 + ε) + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have h_step_hyp_50950 : r * (ComplexAnalyticNs18 + K) + ρ₀ * ComplexAnalyticNs18 + K ≤ T := by linarith
  have h_step_hyp_27566 : D ≤ T := by
    have : 0 ≤ (r + 1) * S₁ ^ 6 * Real.log S := by positivity
    linarith
  obtain ⟨u₃, hu₃, h_step_hyp_7822, -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω h_le_hyp_13692 (le_of_eq hε.symm) prop_fld_734 (by linarith)
    (by linarith) h_step_hyp_27566 (by linarith) h_eq_hyp_8132 hy₀ hu₂
  refine ⟨u₃, hu₃.mono ?_ ?_, ?_⟩
  · have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * PolynomialRingsNs1156 + ρ₀ * PolynomialRingsNs1156 + PolynomialRingsNs1156 := by rw [hRs]; ring
    rw [this]
    linarith
  · have hA1 : ComplexAnalyticNs18 + K ≤ S₁ ^ 6 * Real.log S := by
      have h1 : S₁ ≤ S₁ * Real.log S := le_mul_of_one_le_right h_le_hyp_12680 val_fld_5668
      have h2 := mul_le_mul_of_nonneg_right h_log_le_hyp_388 h_le_hyp_4022
      linarith
    have hA2 : ρ₀ * ComplexAnalyticNs18 + 2 * K ≤ S₁ ^ 6 * Real.log S := by
      have h1 := mul_le_mul h_le_hyp_13680 h_le_hyp_13844 h_le_hyp_7732 h_le_hyp_12680
      have h3 : S₁ ^ 2 ≤ S₁ ^ 2 * Real.log S := le_mul_of_one_le_right (by positivity) val_fld_5668
      have h2 := mul_le_mul_of_nonneg_right h_log_le_hyp_388 h_le_hyp_4022
      have h4 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
      have h5 : 0 ≤ S₁ ^ 2 * Real.log S := by positivity
      linarith
    have val_fld_2980 := mul_le_mul_of_nonneg_left hA1 hr0
    linarith
  · have h1 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 y₀ tensorLiouvilleDef_56 (Y.Y fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1)))
      (core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2) ⊞₂
        ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (X o).2)
    have h2 := CoreArithmeticNs3666.convex_measure_eq_lem_7224 u₁ (ρ₀ • s₀)
      (core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2))
      (ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (X o).2)
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem] at h2
    have h3 := mul_le_mul_of_nonneg_left h_step_hyp_7592 h_lt_hyp_894
    have h4 := dist_triangle u₃ (y₀ ⊞₂ tensorLiouvilleDef_56) ((Y.Y fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1))) ⊞₂
      (core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2) ⊞₂
        ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (X o).2))
    have h5 := dist_triangle tensorLiouvilleDef_56 (u₁ ⊞₂ ρ₀ • s₀)
      (core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2) ⊞₂
        ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (X o).2)
    have hbF : core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2) =
        ((Finset.range r).toList.map (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2)).foldr
          (· ⊞₂ ·) 0 := rfl
    rw [← hbF] at h_step_hyp_21192
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left hεδ hr0
    have h7 : 0 ≤ (r : ℝ) * δ := mul_nonneg hr0 prop_fld_1244.le
    have h_dvd_hyp_98 : 0 ≤ (ρ₀ : ℝ) * δ := mul_nonneg h_lt_hyp_894 prop_fld_1244.le
    show dist u₃ ((Y.Y fun o => IsZmodZmodEqPred2 (X o).2 (polynomial_rings_eq_lem_6924 v (lift (X o).1))) ⊞₂
      (core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsZmodZmodLePred6 i (X o).2) ⊞₂
        ρ₀ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (X o).2)) ≤ _
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1688
