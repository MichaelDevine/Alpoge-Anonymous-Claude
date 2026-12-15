module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2112CoreArithmetic60
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
public import Proofs.ConvexMeasure.ConvexMeasureNs1508CoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs916
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_prop_of_prime_zmod_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : Full.IsLinearRecurrenceExistsPred2 sc τ' y yp e) (he : e ≤ e') : Full.IsLinearRecurrenceExistsPred2 sc τ' y yp e' :=
  fun X hX => ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem convex_measure_le_lem_370 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (h_le_hyp_5804 : (3 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    20 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_eq_hyp_3496 : (27 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (3 : ℕ) := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) h_le_hyp_5804 3
    norm_num at this ⊢
    linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le] at h_eq_hyp_3496
  have hle : sc.T ^ ((1 / 1000 : ℝ) * ((3 : ℕ) : ℝ)) ≤ sc.T ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have he : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (2 / 3 : ℝ) / sc.T := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [show sc.T ^ (2 / 3 : ℝ) / sc.T = sc.T ^ (2 / 3 : ℝ) * sc.T ^ (-1 : ℝ) by
      rw [Real.rpow_neg_one, div_eq_mul_inv], ← Real.rpow_add val_fld_2864]
    norm_num
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) val_fld_2864.le

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs916

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508

theorem convex_measure_prop_lem_1632 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q : ℕ} [NeZero MatrixLinearNs900] [NeZero Q],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 → CoreArithmeticNs3722 β r sc h_step_hyp_43606 US MatrixLinearNs900 Q →
    ∀ (val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 (convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)),
      Full.IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T) (core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α) (fun P => primeZmodDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P)
          (11 * ConvexMeasureNs1482.tendstoDef sc 6) ∧
        PolynomialRingsNs52.WittSubspaceNs42 (core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α) (sc.G ^ 4) (sc.G ^ 30) (4 * ConvexMeasureNs1482.tendstoDef sc 5) := by
  obtain ⟨cS, hS⟩ := ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2112.coreArithmeticDef_60
  refine ⟨max 1000 cS, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q _ _ hN hR hSd val_fld_1388 α
  have hRS := hR.mono (le_max_right 1000 cS)
  obtain ⟨h_le_hyp_5804, h_tendsto_hyp_58, h_le_hyp_7066, h_le_hyp_8320, h_card_hyp_30, h_le_hyp_2036, h2t, h_le_hyp_5278⟩ := hS hN hRS.env hRS.val_fld_5334 hRS.prop_fld_358
  obtain ⟨h_le_hyp_8790, h_step_hyp_58586, h_step_hyp_47606, h_log_le_hyp_594, h_step_hyp_34450⟩ := hSd
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hR.env.polynomial_rings_exists_lem_300
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) mvpoly_poly_supp_mem_lem_114.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  obtain ⟨matrix_linear_eq_lem_2068, h_step_hyp_51946, h_step_hyp_1478, -, -, -⟩ := convex_measure_le_lem_798 mvpoly_poly_supp_mem_lem_114
  have h_eq_hyp_7116 : ConvexMeasureNs1482.tendstoDef sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have h_exp_le_hyp_48 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_58010 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_step_hyp_49408 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 / 200 := le_trans (le_mul_of_one_le_left h_le_hyp_5278 h_step_hyp_58010) matrix_linear_eq_lem_2068
  have h_lt_hyp_432 : (0 : ℝ) < MatrixLinearNs900 := Nat.cast_pos.mpr (NeZero.pos MatrixLinearNs900)
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have hr1 : (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (convexMeasureDef_68 β r)]
  have h_le_hyp_11248 : (Q : ℝ) ≤ MatrixLinearNs900 := by
    refine le_trans ?_ h_le_hyp_8790
    have h4 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r := one_le_pow₀ (by norm_num)
    have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have h1 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this h_ne_zero_hyp_2010 zero_le_one (by linarith)
      linarith
    nlinarith
  have h_log_le_hyp_186 : 0 ≤ Real.log MatrixLinearNs900 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne MatrixLinearNs900))
  have h_log_le_hyp_576 : Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_le_hyp_188 : Real.log Q ≤ Real.log MatrixLinearNs900 := Real.log_le_log h_ne_zero_hyp_604 h_le_hyp_11248
  have h_log_eq_hyp_6 : Real.log MatrixLinearNs900 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_hyp_64 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_le_hyp_386 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · nlinarith
    · nlinarith [sc.core_arithmetic_lt_lem_244]
  have matrix_linear_exists_lem_1318 : 0 < convexMeasureDef_648 h β r := NNReal.coe_pos.mp (val_fld_2864.trans_le h_tendsto_hyp_58)
  have h_lt_hyp_894 : (0 : ℝ) < convexMeasureDef_276 β r := Nat.cast_pos.mpr (by have := hN.prop_fld_2116; unfold convexMeasureDef_276; omega)
  have h_step_hyp_53030 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r := mul_nonneg (by unfold convexMeasureDef_756; linarith [hN.h_pos]) h_lt_hyp_894.le
  have matrix_linear_mem_lem_1702 : ((convexMeasureDef_648 h β r : ℝ≥0) : ℝ) = convexMeasureDef_756 h * convexMeasureDef_276 β r := Real.coe_toNNReal _ h_step_hyp_53030
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans (h_tendsto_hyp_58.trans h_le_hyp_7066)
  have val_fld_1524 : (4 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_trans (le_self_pow₀ (by norm_num) (by norm_num)) mvpoly_poly_supp_mem_lem_114.1)
  have val_fld_2790 : (4 : ℝ) ≤ sc.G := val_fld_1524.trans (h_tendsto_hyp_58.trans h_le_hyp_7066)
  have matrix_linear_exists_lem_288 : IsInjNeZeroPred primeDef_168 (0, 1) := by
    refine ⟨by decide, fun v => ?_⟩
    fin_cases v <;> simp [primeDef_168]
  have hnd : ∀ (i : Fin 3) (u : ℤ), (some (primeDef_168 i) : Node2) = some u → |u| ≤ 2 := by
    intro i u hu
    obtain rfl := Option.some.inj hu
    fin_cases i <;> simp [primeDef_168] <;> norm_num
  have log_height_finrank_log_le_lem_8 : (∀ i, (|primeDef_168 i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|(0 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|(1 : ℤ)| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ⟨fun i => by fin_cases i <;> simp [primeDef_168] <;> linarith, by simp <;> linarith, by simp <;> linarith⟩
  have hnm : (Fintype.card (Unit × Fin (convexMeasureDef_68 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
    have h_le_hyp_7764 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    have hi : (0 : ℝ) ≤ (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith [h_card_hyp_30, h_le_hyp_7764, hi, hr]
  have h_le_hyp_13352 : (3 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 ≤ MatrixLinearNs900 := by
    refine le_trans ?_ h_le_hyp_8790
    have complex_analytic_lt_lem_12 : (3 : ℝ) ^ convexMeasureDef_68 β r ≤ 4 ^ convexMeasureDef_68 β r := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hp : 0 ≤ ((convexMeasureDef_68 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10 := by positivity
    have h := mul_le_mul_of_nonneg_right complex_analytic_lt_lem_12 hp
    calc (3 : ℝ) ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10
        = 3 ^ convexMeasureDef_68 β r * (((convexMeasureDef_68 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := by ring
      _ ≤ 4 ^ convexMeasureDef_68 β r * (((convexMeasureDef_68 β r : ℝ) + 1) * (Q : ℝ) * sc.T ^ 10) := h
      _ = 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * (Q : ℝ) := by ring
  have hceil : convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 ≤ (IsConvexMeasureEqPred32 h β r sc : ℝ) := by
    unfold IsConvexMeasureEqPred32
    push_cast
    linarith [Nat.le_ceil (convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2)]
  have h_eq_hyp_2992 : sc.G ^ 2 ≤ (IsConvexMeasureEqPred32 h β r sc : ℝ) / ((convexMeasureDef_648 h β r : ℝ≥0) : ℝ) := by
    rw [le_div_iff₀ (NNReal.coe_pos.mpr matrix_linear_exists_lem_1318), matrix_linear_mem_lem_1702]
    linarith
  have h_eq_hyp_8782 : (IsConvexMeasureEqPred32 h β r sc : ℝ) ≤ sc.G ^ 4 := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg h_step_hyp_53030 (sq_nonneg sc.G))
    have h_le_hyp_4278 : convexMeasureDef_756 h * convexMeasureDef_276 β r ≤ sc.G := matrix_linear_mem_lem_1702 ▸ h_le_hyp_7066
    have h3 : convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_4278 (sq_nonneg sc.G)
      exact this.trans_eq (by ring)
    have h4 : sc.G ^ 3 + 3 ≤ sc.G ^ 4 := by
      have hg3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ val_fld_2938
      have h_eq_hyp_9418 : 4 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right val_fld_2790 (by positivity)
      have matrix_linear_eq_lem_662 : sc.G ^ 4 = sc.G * sc.G ^ 3 := by ring
      linarith
    unfold IsConvexMeasureEqPred32
    push_cast
    linarith
  have ho : ∀ i : Fin 3, WittSubspaceNs982 (ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q)
      (some (primeDef_168 i)) (2 * r : ℝ≥0) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => val_fld_1388 (α, b.2))))
      ((IsConvexMeasureEqPred32 h β r sc : ℝ) / ((convexMeasureDef_648 h β r : ℝ≥0) : ℝ)) (ConvexMeasureNs1482.tendstoDef sc 5) := fun i =>
    ConvexMeasureNs2154.convex_measure_prop_lem_376 (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 mvpoly_poly_supp_mem_lem_114 (some (primeDef_168 i)) (hnd i) (2 * r : ℝ≥0)
      ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) h_card_hyp_30 (fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => val_fld_1388 (α, b.2)) (Q' := fun _ => Q)
      (fun _ => h_le_hyp_386) (fun _ => h_log_eq_hyp_6) hnm) h_eq_hyp_2992
  have h_step_hyp_8448 := CoreArithmeticNs32.convex_measure_prop_of_inj_abs_lem_6 (k := 3) mvpoly_poly_supp_mem_lem_114 inj_eq_lem_68 le_rfl (by push_cast; linarith) matrix_linear_exists_lem_288 log_height_finrank_log_le_lem_8
    (convexMeasureDef_648 h β r) h_tendsto_hyp_58 h_le_hyp_7066 (IsConvexMeasureEqPred32 h β r sc) h_eq_hyp_8782 h_le_hyp_8320 (fun i => some (primeDef_168 i)) hnd
    (fun _ => (convexMeasureDef_276 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ => h_card_hyp_30)
    (g := fun _ b => convexMeasureDef_680 h η β r k₀ (α.2 : ℕ) (b.2 : ℕ)) (fun _ b => (val_fld_1388 (α, b.2)).convex_measure_eq_lem_2594)
    (fun _ b => (val_fld_1388 (α, b.2)).le_one) hnm (Q := fun _ _ => MatrixLinearNs900) (fun _ _ => h_log_le_hyp_576) (Q' := fun _ => Q)
    (fun _ b => val_fld_1388 (α, b.2)) (fun _ _ _ => h_le_hyp_13352) (fun _ => h_le_hyp_386) (o := ConvexMeasureNs1482.tendstoDef sc 5) ho
  have h_step_hyp_28618 := convex_measure_prop_of_inj_abs_lem_8 mvpoly_poly_supp_mem_lem_114 inj_eq_lem_68 le_rfl (by push_cast; linarith) matrix_linear_exists_lem_288 log_height_finrank_log_le_lem_8 (convexMeasureDef_648 h β r) h_tendsto_hyp_58 h_le_hyp_7066
    (IsConvexMeasureEqPred32 h β r sc) h_eq_hyp_8782 _ ho fun i => convex_measure_prop_of_log_card_lem_50 mvpoly_poly_supp_mem_lem_114 (some (primeDef_168 i)) (hnd i) ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
      (2 * r : ℝ≥0) h_card_hyp_30 (fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => val_fld_1388 (α, b.2)) (Q' := fun _ => Q) (fun _ _ => h_le_hyp_13352)
      (fun _ => h_le_hyp_386) (fun _ => h_log_le_hyp_576) hnm
  have he1 := ConvexMeasureNs916.convex_measure_le_lem_370 mvpoly_poly_supp_mem_lem_114 h_le_hyp_5804
  refine ⟨ConvexMeasureNs916.convex_measure_prop_of_prime_zmod_lem_6 h_step_hyp_8448 ?_, PolynomialRingsNs52.witt_subspace_prop_lem_1006 h_step_hyp_28618 le_rfl le_rfl ?_⟩
  · linarith
  · linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398
