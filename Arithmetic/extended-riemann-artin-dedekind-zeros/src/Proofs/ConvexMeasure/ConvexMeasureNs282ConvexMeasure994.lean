module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLog
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs1204CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs282
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_lem_994 {Γ : Type} [Fintype Γ] {y : ConvexMeasureNs1988 w Γ} {R R' o : ℝ} (h : WittSubspaceNs982 y R o) (hR : R ≤ R') :
    WittSubspaceNs982 y R' o := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, ConvexMeasureExactNs.mono hu hR, hd⟩

theorem abs_le_lem_1168 (i : Fin 3) : ∀ u : ℤ, injAbsDef_2 i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [injAbsDef_2] at hu <;> subst hu <;> norm_num

theorem convex_measure_le_lem_1594 (v : Node2) : (mvpolyPolyDef_574 v : ℝ) ≤ 4 := by
  cases v <;> norm_num [mvpolyPolyDef_574]

theorem abs_le_lem_798 : IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

theorem abs_le_lem_1120 {a : ℝ} (ha : 2 ≤ a) :
    (∀ v, (|(![0, 1, 2] : Fin 3 → ℤ) v| : ℝ) ≤ a) ∧ (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ a ∧
      (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ a := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · fin_cases v <;> simp <;> linarith
  · simp; linarith
  · simp; linarith

theorem convex_measure_le_lem_516 {sc : CoreArithmeticNs3364} (hT : (3600 : ℝ) ≤ sc.T) : 60 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hs0 : 0 < sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos val_fld_2864 _
  have e : ConvexMeasureNs1482.tendstoDef sc 5 = (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    exact Real.rpow_neg val_fld_2864.le _
  have hsr : sc.T ^ ((1 / 3 : ℝ) ^ 5) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_4054 : 60 ≤ Real.sqrt sc.T := by
    have h : Real.sqrt 3600 = 60 := by
      rw [show (3600 : ℝ) = 60 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h]
    exact Real.sqrt_le_sqrt hT
  have h_step_hyp_26376 : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt val_fld_2864.le
  rw [e, div_le_iff₀ val_fld_2864, inv_mul_eq_div, le_div_iff₀ hs0]
  nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_4054 (Real.sqrt_nonneg sc.T)]

theorem convex_measure_le_lem_1632 {sc : CoreArithmeticNs3364} (hT : (3600 : ℝ) ≤ sc.T) :
    3 * (3 * ConvexMeasureNs1482.tendstoDef sc 5 + 20 / sc.T) ≤ 10 * ConvexMeasureNs1482.tendstoDef sc 5 := by
  have h := convex_measure_le_lem_516 hT
  have e : 3 * (20 / sc.T) = 60 / sc.T := by ring
  linarith

theorem convex_measure_le_lem_2544 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) : (3600 : ℝ) ≤ sc.T :=
  calc (3600 : ℝ) ≤ 10 ^ 4 := by norm_num
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := mvpoly_poly_supp_mem_lem_114.1

theorem log_prod_le_lem {sc : CoreArithmeticNs3364} (hT : (1 : ℝ) ≤ sc.T) (h_step_hyp_47444 : sc.T ≤ sc.G) (n : ℕ) : sc.G ^ n ≤ sc.G ^ (n + 1) :=
  pow_le_pow_right₀ (hT.trans h_step_hyp_47444) (Nat.le_succ n)

theorem log_prod_le_lem_2 (m q : ℕ) :
    Real.log (∏ _α : Unit × Fin (m + 1), (q : ℝ)) ≤ (m + 1) * Real.log q := by
  simp [Finset.prod_const, Real.log_pow]

theorem convex_measure_prop_of_log_prod_lem_14 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {q q' : Φ × Fin (m + 1) → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : Node2) (ρ₀ : ℝ≥0) {k : ℝ} (hρ : (ρ₀ : ℝ) ≤ k)
    (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    TensorLiouvilleNs16 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 q' v ρ₀ Y)) S (8 * (m + k)) 0 := by
  refine convex_measure_prop_lem_278 (convex_measure_prop_lem_350 (mvpolyPolyDef_574 v) (CoreArithmeticNs32.convex_measure_prop_of_log_prod_lem_4 (q' := q') v ρ₀ Y hS)) ?_ (by simp)
  have h4 := convex_measure_le_lem_1594 v
  have h0 : (0 : ℝ) ≤ mvpolyPolyDef_574 v := NNReal.coe_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_lt_hyp_894 : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg _
  calc (mvpolyPolyDef_574 v : ℝ) * (2 * ((m : ℝ) + ρ₀)) ≤ 4 * (2 * ((m : ℝ) + k)) :=
        mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    _ = 8 * (m + k) := by ring

theorem convex_measure_prop_lem_1430 {Γ : Type} [Fintype Γ] {sc : CoreArithmeticNs3364} (hT : (1 : ℝ) ≤ sc.T) {ϖ : ℝ≥0} (h_le_hyp_1090 : sc.T ≤ ϖ) (R : ℕ)
    {z : Fin 3 → ConvexMeasureNs1988 w Γ} {S Λ : ℝ} (h : ∀ v, TensorLiouvilleNs16 (z v) S Λ 0) :
    TensorLiouvilleNs16 (ConvexMeasureNs1988.smul 3 (polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R z)) S (3 * Λ) (6 / sc.T) := by
  have hϖ : (0 : ℝ) < ϖ := by linarith
  have h_irred_hyp : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  refine convex_measure_prop_lem_278 (convex_measure_prop_lem_350 3 (convex_measure_prop_of_inj_lem_20 inj_eq_lem_582 abs_le_lem_798 (by norm_num) h_irred_hyp R h)) (by norm_num) ?_
  have : (2 : ℝ) / ϖ ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) h_le_hyp_1090
  have e : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have core_arithmetic_eq_lem_18972 : 6 / sc.T = 3 * (2 / sc.T) := by ring
  rw [e, core_arithmetic_eq_lem_18972]
  linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs282

namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_of_log_lem_90 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {m k : ℕ} (artin_galois_eq_lem_782 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (hst : ConvexMeasureNs1910 sc.n a) (ha : ∀ j μ, a j μ ≤ 1) {q q' : ℕ} [NeZero q] [NeZero q']
    (J : w.ConvexMeasureNs1206 sc q a) (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (diff_on_diff_exists_lem_8 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (h_le_hyp_1090 : sc.T ≤ ϖ) (h_le_hyp_7598 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_eq_hyp_8782 : (R : ℝ) ≤ sc.G ^ 4) :
    PolynomialRingsNs52.WittSubspaceNs42 (zmodDef_10 m k J q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * ConvexMeasureNs1482.tendstoDef sc 5) ∧
    PolynomialRingsNs52.TensorLiouvilleNs16 (zmodDef_10 m k J q' ϖ R) ((m + 1) * Real.log q) (24 * (m + k)) (6 / sc.T) ∧
    ∀ v : Node2, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') v (zmodAbsDef k v)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k v) fun _ => J))) (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  have hT : (3600 : ℝ) ≤ sc.T := ConvexMeasureNs282.convex_measure_le_lem_2544 mvpoly_poly_supp_mem_lem_114
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_log_le_hyp_586 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have h_log_hyp_70 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have h_step_hyp_61504 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_ne_zero_hyp_1776]
    linarith
  have val_fld_5684 : ∀ v : Node2, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') v (zmodAbsDef k v)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k v) fun _ => J))) (sc.G ^ 4) (sc.G ^ 20)
        (1 / sc.T) ∧
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') v (zmodAbsDef k v)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k v) fun _ => J))) (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro v core_arithmetic_eq_lem_15176
    have hρ : (zmodAbsDef k v : ℝ) ≤ k := by cases v <;> simp [zmodAbsDef]
    have hc : (mvpolyPolyDef_574 v : ℝ) + m + zmodAbsDef k v ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [ConvexMeasureNs282.convex_measure_le_lem_1594 v]
    exact ⟨CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_prop_of_log_card_lem_50 mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 (mvpolyPolyDef_574 v) (zmodAbsDef k v) hc (fun _ => J) (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_log_hyp_70) hcard,
      ConvexMeasureNs282.convex_measure_prop_lem_994 (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176 (zmodAbsDef k v) (mvpolyPolyDef_574 v) hc (fun _ => J) (fun _ => hq')
        (fun _ => diff_on_diff_exists_lem_8) hcard) h_step_hyp_61504⟩
  refine ⟨?_, ?_, fun v core_arithmetic_eq_lem_15176 => (val_fld_5684 v core_arithmetic_eq_lem_15176).2⟩
  · unfold zmodDef_10 convexMeasureDef_876
    refine witt_subspace_prop_lem_1006 (ConvexMeasureNs1204.convex_measure_prop_of_inj_abs_lem (o := ConvexMeasureNs1482.tendstoDef sc 5) mvpoly_poly_supp_mem_lem_114 inj_eq_lem_582 le_rfl (by push_cast; linarith)
      ConvexMeasureNs282.abs_le_lem_798 (ConvexMeasureNs282.abs_le_lem_1120 (by linarith)) ϖ h_le_hyp_1090 h_le_hyp_7598 R h_eq_hyp_8782 _
      (fun i => (val_fld_5684 _ (ConvexMeasureNs282.abs_le_lem_1168 i)).2) (fun i => (val_fld_5684 _ (ConvexMeasureNs282.abs_le_lem_1168 i)).1))
      (ConvexMeasureNs282.log_prod_le_lem val_fld_5822 sc.polynomial_rings_le_lem_1844 4) (ConvexMeasureNs282.log_prod_le_lem val_fld_5822 sc.polynomial_rings_le_lem_1844 30) (ConvexMeasureNs282.convex_measure_le_lem_1632 hT)
  · unfold zmodDef_10 convexMeasureDef_876
    refine convex_measure_prop_lem_278 (ConvexMeasureNs282.convex_measure_prop_lem_1430 val_fld_5822 h_le_hyp_1090 R fun i => ConvexMeasureNs282.convex_measure_prop_of_log_prod_lem_14 (injAbsDef_2 i) (zmodAbsDef k (injAbsDef_2 i))
      (k := k) (by cases injAbsDef_2 i <;> simp [zmodAbsDef]) _ (ConvexMeasureNs282.log_prod_le_lem_2 m q)) (by linarith) le_rfl

theorem convex_measure_prop_of_log_lem_86 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {g : CoreArithmeticNs2422} {f : ℕ → ℕ} (matrix_eq_lem_224 : ∀ i, f i ≤ sc.n) {r k m : ℕ}
    (hr : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) {Q q' : ℕ} [NeZero Q] [NeZero q']
    (J₁ : ∀ α, w.ConvexMeasureNs1206 sc Q (IsConvexMeasureLtPred32 g f r k α)) (MatrixLinearNs476 : ∀ α, w.ConvexMeasureNs1206 sc Q (IsZmodLtPred12 g f r m α))
    (hQ : 3 ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (diff_on_diff_exists_lem_8 : Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (h_le_hyp_1090 : sc.T ≤ ϖ) (h_le_hyp_7598 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (h_eq_hyp_8782 : (R : ℝ) ≤ sc.G ^ 4) :
    PolynomialRingsNs52.WittSubspaceNs42 (zmodDef_282 r k m J₁ MatrixLinearNs476 q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * ConvexMeasureNs1482.tendstoDef sc 5) ∧
    PolynomialRingsNs52.TensorLiouvilleNs16 (zmodDef_282 r k m J₁ MatrixLinearNs476 q' ϖ R) ((r + 1) * Real.log Q) (24 * r) (6 / sc.T) := by
  have hT : (3600 : ℝ) ≤ sc.T := ConvexMeasureNs282.convex_measure_le_lem_2544 mvpoly_poly_supp_mem_lem_114
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have h_log_le_hyp_586 : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have h_log_hyp_64 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have h_step_hyp_61504 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ h_ne_zero_hyp_1776]
    linarith
  have hc : ∀ v : Node2, (mvpolyPolyDef_574 v : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun v => by
    have := ConvexMeasureNs282.convex_measure_le_lem_1594 v
    push_cast
    linarith
  have h_step_hyp_61314 : PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 none) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') none 0
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 MatrixLinearNs476))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 none) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') none 0
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 MatrixLinearNs476))) (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 5) := by
    have core_arithmetic_eq_lem_15176 : ∀ u : ℤ, (none : Node2) = some u → |u| ≤ 2 := fun u h => by cases h
    exact ⟨CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_prop_of_log_card_lem_50 mvpoly_poly_supp_mem_lem_114 none core_arithmetic_eq_lem_15176 (mvpolyPolyDef_574 none) 0 (hc none) MatrixLinearNs476 (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_log_hyp_64) hcard,
      ConvexMeasureNs282.convex_measure_prop_lem_994 (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 mvpoly_poly_supp_mem_lem_114 none core_arithmetic_eq_lem_15176 0 (mvpolyPolyDef_574 none) (hc none) MatrixLinearNs476 (fun _ => hq')
        (fun _ => diff_on_diff_exists_lem_8) hcard) h_step_hyp_61504⟩
  have h_step_hyp_14922 : ∀ u : ℤ, |u| ≤ 2 → PolynomialRingsNs52.WittSubspaceNs42 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (some u)) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q')
        (some u) 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 J₁))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (some u)) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') (some u) 0
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 J₁))) (R / ϖ) (ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro u hu
    have core_arithmetic_eq_lem_15176 : ∀ u' : ℤ, (some u : Node2) = some u' → |u'| ≤ 2 := fun u' h => by
      cases h
      exact hu
    exact ⟨CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_prop_of_log_card_lem_50 mvpoly_poly_supp_mem_lem_114 (some u) core_arithmetic_eq_lem_15176 (mvpolyPolyDef_574 (some u)) 0 (hc (some u)) J₁ (fun _ _ => hQ)
        (fun _ => hq') (fun _ => h_log_hyp_64) hcard,
      ConvexMeasureNs282.convex_measure_prop_lem_994 (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 mvpoly_poly_supp_mem_lem_114 (some u) core_arithmetic_eq_lem_15176 0 (mvpolyPolyDef_574 (some u)) (hc (some u)) J₁
        (fun _ => hq') (fun _ => diff_on_diff_exists_lem_8) hcard) h_step_hyp_61504⟩
  have h2 : |(-2 : ℤ)| ≤ 2 := by norm_num
  have h1 : |(-1 : ℤ)| ≤ 2 := by norm_num
  have h_step_hyp_20910 : TensorLiouvilleNs16 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 none) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') none 0
      (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 MatrixLinearNs476))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 :=
    ConvexMeasureNs282.convex_measure_prop_of_log_prod_lem_14 none 0 (by simp) _ (ConvexMeasureNs282.log_prod_le_lem_2 r Q)
  have h_step_hyp_1826 : ∀ u : ℤ, TensorLiouvilleNs16 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (some u)) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') (some u) 0
      (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 J₁))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 := fun u =>
    ConvexMeasureNs282.convex_measure_prop_of_log_prod_lem_14 (some u) 0 (by simp) _ (ConvexMeasureNs282.log_prod_le_lem_2 r Q)
  refine ⟨?_, ?_⟩
  · unfold zmodDef_282 convexMeasureDef_876
    refine witt_subspace_prop_lem_1006 (ConvexMeasureNs1204.convex_measure_prop_of_inj_abs_lem (o := ConvexMeasureNs1482.tendstoDef sc 5) mvpoly_poly_supp_mem_lem_114 inj_eq_lem_582 le_rfl (by push_cast; linarith)
      ConvexMeasureNs282.abs_le_lem_798 (ConvexMeasureNs282.abs_le_lem_1120 (by linarith)) ϖ h_le_hyp_1090 h_le_hyp_7598 R h_eq_hyp_8782 _ ?_ ?_)
      (ConvexMeasureNs282.log_prod_le_lem val_fld_5822 sc.polynomial_rings_le_lem_1844 4) (ConvexMeasureNs282.log_prod_le_lem val_fld_5822 sc.polynomial_rings_le_lem_1844 30) (ConvexMeasureNs282.convex_measure_le_lem_1632 hT)
    · intro i
      fin_cases i
      exacts [h_step_hyp_61314.2, (h_step_hyp_14922 _ h2).2, (h_step_hyp_14922 _ h1).2]
    · intro i
      fin_cases i
      exacts [h_step_hyp_61314.1, (h_step_hyp_14922 _ h2).1, (h_step_hyp_14922 _ h1).1]
  · unfold zmodDef_282 convexMeasureDef_876
    refine convex_measure_prop_lem_278 (ConvexMeasureNs282.convex_measure_prop_lem_1430 (Λ := 8 * ((r : ℝ) + 0)) val_fld_5822 h_le_hyp_1090 R ?_) (by linarith) le_rfl
    intro i
    fin_cases i
    exacts [h_step_hyp_20910, h_step_hyp_1826 _, h_step_hyp_1826 _]

end ArtinDedekindLSeries.Full
