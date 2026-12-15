module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs930ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs916ConvexMeasurePrime
public import Proofs.ConvexMeasure.ConvexMeasureNs2112CoreArithmetic60
public import Proofs.ConvexMeasure.ConvexMeasureNs580ConvexMeasureEq
public import Proofs.ConvexMeasure.FullLogLe138
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1508CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs666
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_prop_of_prime_zmod_lem_38 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {P : Nat.Primes} {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ}
    {x y y' : (towerBound → σ → ZMod ((P : ℕ) ^ n)) → (w.core P).W'.M.F} {δ d : ℝ} (hxy : IsConvexMeasureLePred118 δ x y)
    (hd : ∀ E, MatrixLinearNs1134 E → dist (y E) (y' E) ≤ d) : IsConvexMeasureLePred118 (δ + 2 * d) x y' := by
  intro E E' hE
  have hy := hd E' hE.snd
  have h1 := hxy E E' hE
  have a1 : dist (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E') ≤ d := by
    have := convex_measure_eq_lem_7224 (x (fun ω => E ω + E' ω)) (y' E') (x (fun ω => E ω + E' ω)) (y E')
    rw [dist_self, zero_add] at this
    exact this.trans (by rw [dist_comm]; exact hy)
  have a3 : dist (x E ⊞₂ y E') (x E ⊞₂ y' E') ≤ d := by
    have := convex_measure_eq_lem_7224 (x E) (y E') (x E) (y' E')
    rw [dist_self, zero_add] at this
    exact this.trans hy
  linarith [dist_triangle4 (x (fun ω => E ω + E' ω) ⊞₂ y' E') (x (fun ω => E ω + E' ω) ⊞₂ y E')
    (x E ⊞₂ y E') (x E ⊞₂ y' E')]

theorem convex_measure_prop_of_prime_zmod_lem_6 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {τ' e e' : ℝ} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : Full.IsLinearRecurrenceExistsPred2 sc τ' y yp e) (he : e ≤ e') : Full.IsLinearRecurrenceExistsPred2 sc τ' y yp e' :=
  fun X hX => AnalyticZeroFree.ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (h X hX) he fun _ _ hP E hE hτ => (hP E hE hτ).trans he

theorem convex_measure_prop_lem_1032 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ (ConvexMeasureNs1988.smul 1 y) δ) : Le act ξ y δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have e : (ConvexMeasureNs1988.smul 1 y).Y X = y.Y X := one_smul _ _
  have := h.2 A X h_log_hyp_334
  rwa [e] at this

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs666

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1508

theorem prod_le_of_prime_lem : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q Q₂ : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero Q₂],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 → CoreArithmeticNs3722 β r sc h_step_hyp_43606 US MatrixLinearNs900 Q →
    h * sc.T ^ 2 * Q₂ ≤ Q → zc ≤ Real.log Q₂ → h_step_hyp_43606 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q₂ →
    ∀ (val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 (convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)))
      (J₂ : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q₂ ((convexMeasureDef_86 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η)) (α : Φ × Fin (r + 1)),
      Le IsZmodZmodEqPred20 (core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α) (ConvexMeasureNs1988.coreArithmeticDef_34 fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => (J₂ (α, b.2)).toArtinGaloisNs814.toConvexMeasureNs1988)
        (C * ConvexMeasureNs1482.tendstoDef sc 6 + C * η * Real.sqrt (r * Θ * (convexMeasureDef_68 β r + 1))) := by
  obtain ⟨cS, hS⟩ := ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2112.coreArithmeticDef_60
  obtain ⟨cF, hF⟩ := convex_measure_eq_lem_4100
  obtain ⟨convexMeasureDef_830, h_le_hyp_10528⟩ := ConvexMeasureNs930.zmod_prop_lem_36
  obtain ⟨artinGaloisDef_92, hB⟩ := convex_measure_prop_lem_1632
  refine ⟨max 1000 (max cS (max cF (max convexMeasureDef_830 artinGaloisDef_92))), 100, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q Q₂ _ _ _ hN hR hSd hQ₂ h_step_hyp_20504 h_step_hyp_53780 h_log_le_hyp_10 hY val_fld_1388 J₂ α
  have hRS := hR.mono ((le_max_left cS _).trans (le_max_right 1000 _))
  have h_step_hyp_53930 := hR.mono (((le_max_left cF _).trans (le_max_right cS _)).trans (le_max_right 1000 _))
  have hRT := hR.mono ((((le_max_left convexMeasureDef_830 artinGaloisDef_92).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  have h_le_hyp_8554 := hR.mono ((((le_max_right convexMeasureDef_830 artinGaloisDef_92).trans (le_max_right cF _)).trans (le_max_right cS _)).trans
    (le_max_right 1000 _))
  obtain ⟨h_step_hyp_8448, h_step_hyp_28618⟩ := hB hN h_le_hyp_8554 hSd val_fld_1388 α
  obtain ⟨-, -, -, -, h_card_hyp_30, h_le_hyp_2036, -, h_le_hyp_5278⟩ := hS hN hRS.env hRS.val_fld_5334 hRS.prop_fld_358
  obtain ⟨h_le_hyp_8790, -, -, h_log_le_hyp_594, -⟩ := hSd
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hR.env.polynomial_rings_exists_lem_300
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) mvpoly_poly_supp_mem_lem_114.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  obtain ⟨matrix_linear_eq_lem_2068, h_step_hyp_51946, h_step_hyp_1478, -, -, -⟩ := convex_measure_le_lem_798 mvpoly_poly_supp_mem_lem_114
  have h_eq_hyp_7116 : ConvexMeasureNs1482.tendstoDef sc 7 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have h_exp_le_hyp_48 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := Real.rpow_nonneg val_fld_2864.le _
  have h_step_hyp_58010 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_step_hyp_49408 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ ConvexMeasureNs1482.tendstoDef sc 6 / 200 := le_trans (le_mul_of_one_le_left h_le_hyp_5278 h_step_hyp_58010) matrix_linear_eq_lem_2068
  have h_le_hyp_3496 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_lt_hyp_440 : (0 : ℝ) < Q₂ := Nat.cast_pos.mpr (NeZero.pos Q₂)
  have hr1 : (1 : ℝ) ≤ (convexMeasureDef_68 β r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (convexMeasureDef_68 β r)]
  have h_le_hyp_11248 : (Q : ℝ) ≤ MatrixLinearNs900 := by
    refine le_trans ?_ h_le_hyp_8790
    have h4 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r := one_le_pow₀ (by norm_num)
    have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
    have h1 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 := by
      have := mul_le_mul h4 hr1 zero_le_one (by linarith)
      have := mul_le_mul this h_ne_zero_hyp_2010 zero_le_one (by linarith)
      linarith
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ convexMeasureDef_68 β r * ((convexMeasureDef_68 β r : ℝ) + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right h1 h_ne_zero_hyp_604.le
  have h_log_le_hyp_186 : 0 ≤ Real.log MatrixLinearNs900 := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne MatrixLinearNs900))
  have h_log_hyp_64 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_le_log h_ne_zero_hyp_604 h_le_hyp_11248
    linarith
  have h_log_hyp_436 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := h_log_le_hyp_10.trans hR.prop_fld_1702
  have h_step_hyp_26376 : sc.T ≤ sc.T ^ 2 := by
    calc sc.T = sc.T * 1 := (mul_one _).symm
      _ ≤ sc.T * sc.T := mul_le_mul_of_nonneg_left val_fld_5822 val_fld_2864.le
      _ = sc.T ^ 2 := (sq _).symm
  have h_le_hyp_15412 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₂ := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · exact le_trans (mul_le_mul_of_nonneg_left h_step_hyp_26376 (mul_nonneg (by norm_num) hy)) hY
    · have h0 : 10 * sc.Y ^ sc.n * sc.T ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) val_fld_2864.le
      exact h0.trans (mul_pos sc.core_arithmetic_lt_lem_244 h_lt_hyp_440).le
  have hnm : (Fintype.card (Unit × Fin (convexMeasureDef_68 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
    have := h_card_hyp_30
    have hi : (0 : ℝ) ≤ (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have h_le_hyp_7764 : ((2 * r : ℝ≥0) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
    rw [h_le_hyp_7764] at this
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨hyS, hyR⟩ := combinatorics_graph_prop_of_log_card_lem mvpoly_poly_supp_mem_lem_114 Q₂ 1 (by rw [NNReal.coe_one]; exact h_step_hyp_58010)
    (a' := fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => (convexMeasureDef_86 (β := β) h η k₀ (α, b.2)).convex_measure_eq_lem_2594 h η)
    (fun b => (J₂ (α, b.2)).convex_measure_eq_lem_2594) (fun b => (J₂ (α, b.2)).le_one) (fun b => J₂ (α, b.2)) hnm h_le_hyp_15412
    (fun _ => h_log_hyp_436)
  have hε : 11 * ConvexMeasureNs1482.tendstoDef sc 6 ≤ 1 / 10 := by linarith
  have h_le_hyp_1724 : 0 ≤ 4 * ConvexMeasureNs1482.tendstoDef sc 5 := by linarith
  have h_le_hyp_1830 : 4 * ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 := by linarith
  have h_le_hyp_602 := PolynomialRingsNs52.witt_subspace_prop_lem_1006 hyR le_rfl le_rfl (show 1 / sc.T ≤ 4 * ConvexMeasureNs1482.tendstoDef sc 5 by linarith)
  have h_eq_hyp_3946 := ConvexMeasureNs666.convex_measure_prop_of_prime_zmod_lem_6 hyS (show ConvexMeasureNs1482.tendstoDef sc 6 ≤ 11 * ConvexMeasureNs1482.tendstoDef sc 6 by linarith)
  have hτ : 0 < sc.τ / sc.T := div_pos sc.core_arithmetic_lt_lem_244 val_fld_2864
  have h_mem_hyp_4058 : sc.τ / sc.T ≤ sc.τ := div_le_self sc.core_arithmetic_lt_lem_244.le val_fld_5822
  have hq : ∀ _ : Unit × Fin (convexMeasureDef_68 β r + 1), 10 * sc.Y ^ sc.n ≤ sc.τ / sc.T * Q₂ := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ val_fld_2864]
    exact h_le_hyp_15412
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) hR.env.polynomial_rings_le_lem_1844
  have hQ' : ∀ _ : Unit × Fin (convexMeasureDef_68 β r + 1), (Q₂ : ℝ) ≤ sc.τ / sc.T * Q := fun _ => by
    rw [div_mul_eq_mul_div, le_div_iff₀ val_fld_2864]
    have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
    have h_mem_hyp_4282 : h⁻¹ * Q ≤ sc.τ * Q := mul_le_mul_of_nonneg_right hR.env.prop_fld_1580 h_ne_zero_hyp_604.le
    have h2 : sc.T ^ 2 * Q₂ ≤ h⁻¹ * Q := by
      rw [le_inv_mul_iff₀ infPlaceFinPlaceDiscrDef]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h_step_hyp_26376 h_lt_hyp_440.le
    linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have hΛ : sc.G ^ 1000 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_right₀ val_fld_2938 (le_max_left 1000 _)) hR.env.prop_fld_1654
  have h_mem_hyp_3544 : ∀ P : Nat.Primes, Eqv fun E : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n) =>
      primeZmodDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P E := fun P =>
    ConvexMeasureNs580.zmod_eq_of_prime_lem_50 (w := w) P sc.n primeDef_168 (fun v => some (primeDef_168 v)) (convexMeasureDef_648 h β r)
      (fun _ => (convexMeasureDef_276 β r : ℝ≥0)⁻¹) (fun _ => (2 * r : ℝ≥0)) (fun _ b => convexMeasureDef_680 h η β r k₀ (α.2 : ℕ) (b.2 : ℕ))
      (fun _ b => (val_fld_1388 (α, b.2)).convex_measure_eq_lem_2594) _ (0, 1)
  have h_submodule_mem_hyp_62 := fun P : Nat.Primes => ConvexMeasureNs580.zmod_eq_of_prime_lem_58 (w := w) P sc.n
    (fun b : Unit × Fin (convexMeasureDef_68 β r + 1) => (convexMeasureDef_86 (β := β) h η k₀ (α, b.2)).convex_measure_eq_lem_2594 h η)
    (fun b => (J₂ (α, b.2)).convex_measure_eq_lem_2594) 1 (some 0)
  have hD : sc.ω.ConvexMeasureNs2124 (1 / 4) fun P => IsConvexMeasureLePred118 (ConvexMeasureNs1482.tendstoDef sc 1 + 2 * (10 * η * Real.sqrt (r * Θ * (convexMeasureDef_68 β r + 1))))
      (fun E : towerBound → Unit × Fin (convexMeasureDef_68 β r + 1) → ZMod ((P : ℕ) ^ sc.n) => primeZmodDef_2 h η β r k₀ w sc.n (α.2 : ℕ) P E)
      (fun E => (1 : ℝ≥0) • CoreArithmeticNs32.primeZmodDef_48 (w := w) P sc.n
        (fun φ l => (convexMeasureDef_86 (β := β) h η k₀ (α, l)).convex_measure_eq_lem_2594 h η) E (some 0)) := by
    refine AnalyticZeroFree.ConvexMeasureNs10.ConvexMeasureNs2124.mono _ (AnalyticZeroFree.ConvexMeasureNs10.matrix_linear_eq_lem_1110 _ fun P hP => ?_) (by norm_num) fun _ _ hQ => hQ
    refine ConvexMeasureNs666.convex_measure_prop_of_prime_zmod_lem_38 (hF hN h_step_hyp_53930 P hP (α.2 : ℕ)).1 fun E hE => ?_
    rw [one_smul]
    exact h_le_hyp_10528 hN hRT P hP (α.2 : ℕ) E hE
  have h_step_hyp_41426 := Full.convex_measure_prop_of_log_card_lem_36 mvpoly_poly_supp_mem_lem_114 hτ h_mem_hyp_4058 hnm hq (fun _ => h_log_hyp_436) hQ' (fun _ => h_log_hyp_64) hΛ hε h_le_hyp_1724 h_le_hyp_1830
    h_step_hyp_28618 h_le_hyp_602 h_mem_hyp_3544 h_submodule_mem_hyp_62 h_step_hyp_8448 h_eq_hyp_3946 hD
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (ConvexMeasureNs666.convex_measure_prop_lem_1032 h_step_hyp_41426) ?_
  have hS0 : 0 ≤ η * Real.sqrt (r * Θ * (convexMeasureDef_68 β r + 1)) := mul_nonneg hN.val_fld_6058.le (Real.sqrt_nonneg _)
  linarith

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398
