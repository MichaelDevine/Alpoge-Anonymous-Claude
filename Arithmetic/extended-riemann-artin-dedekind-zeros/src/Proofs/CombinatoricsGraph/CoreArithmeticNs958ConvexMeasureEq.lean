module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CoreArithmetic.ConvexMeasureNs440LogLePred60
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.FilterAbsLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs958

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28 ArtinDedekindLSeries.CoreArithmeticNs130 ArtinDedekindLSeries.ConvexMeasureNs188

namespace CombinatoricsGraphNs142

theorem convex_measure_eq_lem_4564 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {ξ ζ : ConvexMeasureNs1988 w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  cases h
  rfl

theorem card_le_of_inj_abs_lem {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N e : ℕ) [NeZero N]
    (hinj : Function.Injective (convexMeasureDef_790 𝓔 N)) (hb : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ 2 ^ e) :
    Fintype.card (MatrixLinearNs2330 𝓔 N) ≤ (2 ^ (e + 2)) ^ Fintype.card (MatrixLinearNs1586 κ m) := by
  classical
  have hmem : ∀ x, convexMeasureDef_790 𝓔 N x ∈ Fintype.piFinset fun _ : MatrixLinearNs1586 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h := abs_le.1 (hb x α)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h1 := Fintype.card_le_of_injective
    (fun x => (⟨convexMeasureDef_790 𝓔 N x, hmem x⟩ : Fintype.piFinset fun _ : MatrixLinearNs1586 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e)))
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
  rw [Fintype.card_coe, Fintype.card_piFinset] at h1
  refine h1.trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun _ _ => ?_
  rw [Int.card_Icc, Int.toNat_le]
  have h2 : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℤ) ^ (e + 2) = 2 ^ e * 4 := by rw [pow_add]; norm_num
  push_cast
  rw [h3]
  linarith

end CombinatoricsGraphNs142

open CombinatoricsGraphNs142 in
theorem combinatorics_graph_le_lem_3190 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N],
    ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, AnalyticZeroFree.sumIntegralDef sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.ConvexMeasureNs1206 sc q (a φ),
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N →
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : Node2, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (zmodZmodDef_238 𝓔 N (2 ^ e)) (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : MatrixLinearNs1586 κ m => 2 ^ e) v 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : MatrixLinearNs1586 κ m => q) 0 fun α => J₀ α.1)))
        (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N))) (4 * ConvexMeasureNs1482.tendstoDef sc 5) := by
  refine ⟨0, fun _ _ LinearRecurrenceNs138 => ⟨0, fun _ _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS e q _ he1 matrix_linear_eq_lem_6442 h_step_hyp_43328 h_step_hyp_21664 a _ J₀ 𝓔 h_eq_hyp_9522 hB v _
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.polynomial_rings_exists_lem_300.1
  have val_fld_2864 : 0 < sc.T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  set u := sc.T ^ (1 / 1000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg val_fld_2864.le _
  have h_eq_hyp_1932 : u ^ 1000 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_coeff_hyp_12 : sc.T ^ (1 / 100 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h_step_hyp_36694 : Θ ^ 3 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hu0 ?_
    rw [h_eq_hyp_1932, ← pow_mul]
    exact (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans hS.prop_fld_1952
  have h_le_hyp_2042 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_step_hyp_4510 : u ≤ sc.T := by
    rw [← h_eq_hyp_1932]
    exact le_self_pow₀ hu1 (by norm_num)
  have h_step_hyp_24928 : u * u ≤ u ^ 10 := by
    calc u * u = u ^ 2 := by ring
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have hK : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ u := by
    show (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ u
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hS.prop_fld_1410 (by linarith [hS.prop_fld_2256]) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ))
          (by linarith [hS.core_arithmetic_le_lem_686] : (0 : ℝ) ≤ Θ - 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ - 1)]
    linarith
  have h_le_hyp_10496 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| * sc.T ^ 4 ≤ 2 ^ e := fun x α =>
    (mul_le_mul_of_nonneg_right (h_eq_hyp_9522.2.2 x α) (by positivity)).trans hB
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ 2 ^ e := fun x α =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ val_fld_5822)).trans (h_le_hyp_10496 x α)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have h_log_le_hyp_884 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΓ : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hpos : 0 < Fintype.card (MatrixLinearNs2330 𝓔 N) := by
      obtain ⟨y, hy⟩ := h_eq_hyp_9522.1
      exact Fintype.card_pos_iff.2 ⟨(⟨y, hy⟩, 0)⟩
    have hcR : (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ ((2 : ℝ) ^ (e + 2)) ^ Fintype.card (MatrixLinearNs1586 κ m) := by
      exact_mod_cast card_le_of_inj_abs_lem 𝓔 N e h_eq_hyp_9522.2.1 supp_coeff_le_of_mvpoly_poly_lem_80
    have diff_on_diff_exists_lem_8 := Real.log_le_log (by exact_mod_cast hpos) hcR
    rw [Real.log_pow, Real.log_pow] at diff_on_diff_exists_lem_8
    have hE : ((e + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
      push_cast
      rw [add_mul]
      linarith [hS.core_arithmetic_le_lem_686]
    calc Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (((e + 2 : ℕ) : ℝ) * Real.log 2) := diff_on_diff_exists_lem_8
      _ ≤ u * u := mul_le_mul hK hE (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_884.le) hu0
      _ ≤ u ^ 10 := h_step_hyp_24928
      _ = sc.T ^ (1 / 100 : ℝ) := h_coeff_hyp_12.symm
  have hq : Real.log (∏ _α : MatrixLinearNs1586 κ m, (q : ℝ)) + Real.log (∏ _α : MatrixLinearNs1586 κ m, ((2 ^ e : ℕ) : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
    have polynomial_rings_eq_lem_1442 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h1 : Real.log q + e * Real.log 2 ≤ u := by linarith
    have key : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (Real.log q + e * Real.log 2) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [h_coeff_hyp_12]
      exact (mul_le_mul hK h1 (by positivity) hu0).trans h_step_hyp_24928
    rw [mul_add] at key
    linarith
  have hF : CoreArithmeticNs32.convexMeasureDef_520 (w := w) (m := m) v 0 (convexMeasureDef_790 𝓔 N) = convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N) :=
    convex_measure_eq_lem_4564 (funext fun X => by simp only [CoreArithmeticNs32.convexMeasureDef_520, CoreArithmeticNs32.convexMeasureDef_784, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852])
  have h1 := CoreArithmeticNs32.convex_measure_eq_of_log_card_lem_12 (w := w) (Φ := Fin κ) (r := m) (q := fun _ => q) (q' := fun _ => 2 ^ e)
    (Γ := MatrixLinearNs2330 𝓔 N) hS.polynomial_rings_exists_lem_300 v 0 (by simp only [NNReal.coe_zero, add_zero]; linarith [hS.prop_fld_2256])
    (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : MatrixLinearNs1586 κ m => q) 0 fun α => J₀ α.1) (convexMeasureDef_790 𝓔 N)
    (fun γ α => by push_cast; exact h_le_hyp_10496 γ α) hq hΓ hK
  rw [hF] at h1
  have h2 := PolynomialRingsNs52.convex_measure_eq_lem_1682 h1 (mvpolyPolyDef_574 v)
  have h_step_hyp_22396 : (mvpolyPolyDef_574 v : ℝ) ≤ 4 := by rcases v with _ | k <;> norm_num [mvpolyPolyDef_574]
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg val_fld_2864.le _
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h2 (mul_le_mul_of_nonneg_right h_step_hyp_22396 h_sum_hyp_8)

end ArtinDedekindLSeries.Base.CoreArithmeticNs958
