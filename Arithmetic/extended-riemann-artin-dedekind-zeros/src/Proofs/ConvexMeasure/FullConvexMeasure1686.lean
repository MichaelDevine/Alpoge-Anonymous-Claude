module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasure834
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.CoreArithmeticNs32PrimeZmod54
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376
public import Proofs.ConvexMeasure.ConvexMeasureNs476ConvexMeasureMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace ConvexMeasureNs476

theorem convex_measure_prop_lem_1686 {Γ : Type} [Fintype Γ] {y y' y'' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e)
    (h' : MatrixLinearExpansionNs y' y'' e') : MatrixLinearExpansionNs y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem convex_measure_prop_lem_680 {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e) (he : e ≤ e') :
    MatrixLinearExpansionNs y y' e' := fun X hX => (h X hX).trans he

theorem artin_galois_eq_lem_8328 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • core_arithmetic_prop_lem_1546 s x = core_arithmetic_prop_lem_1546 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054, ih]

theorem convex_measure_eq_lem_1844 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : CoreArithmeticNs118 f) (G : ∀ α, ConvexMeasureNs1988 w (Γ α)) :
    MatrixLinearExpansionNs (ConvexMeasureNs1988.smul c (tensorLiouvilleDef_10 f hf (ConvexMeasureNs1988.coreArithmeticDef_34 G))) (tensorLiouvilleDef_10 f hf (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul c (G α))) 0 := by
  intro X _
  show dist (c • core_arithmetic_prop_lem_1546 Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (core_arithmetic_prop_lem_1546 Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [artin_galois_eq_lem_8328, dist_self]

theorem convex_measure_eq_of_inj_lem_42 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : CoreArithmeticNs118 f) (z : Fin k → ConvexMeasureNs1988 w Γ) :
    MatrixLinearExpansionNs (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => tensorLiouvilleDef_10 f hf (z v)) (tensorLiouvilleDef_10 f hf (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

theorem abs_le_lem_460 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem abs_le_lem_470 (i : Fin 3) : ∀ u : ℤ, injAbsDef_2 i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [injAbsDef_2] at hu <;> subst hu <;> norm_num

end ConvexMeasureNs476

open ConvexMeasureNs476 in
theorem convex_measure_prop_of_log_card_lem_14 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {m k : ℕ}
    {q q' : ℕ} [NeZero q] [NeZero q'] {a : Φ → ℕ → ℝ → ℝ≥0} (hst : ∀ φ, ConvexMeasureNs1910 sc.n (a φ))
    (ha : ∀ φ j μ, a φ j μ ≤ 1) (J : ∀ φ, w.ConvexMeasureNs1206 sc q (a φ))
    (artin_galois_eq_lem_782 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (diff_on_diff_exists_lem_8 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q') {ϖ : ℝ≥0} (h_le_hyp_1090 : sc.T ≤ ϖ) (h_le_hyp_7598 : (ϖ : ℝ) ≤ sc.G)
    {R' R₁ : ℕ} (hR' : (ϖ : ℝ) * sc.G ^ 2 ≤ R') (hR₁ : Fintype.card Φ * R' ≤ R₁) :
    MatrixLinearExpansionNs (convexMeasureDef_876 ϖ R₁ fun v => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Φ × Fin (m + 1) => q') v (zmodAbsDef k v)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Φ × Fin (m + 1) => q) (zmodAbsDef k v) fun α => J α.1))
      (tensorLiouvilleDef_10 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Φ × Fin (m + 1) => q')
        (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Φ × Fin (m + 1) => q'))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => zmodDef_10 m k (J φ) q' ϖ R'))
      (ConvexMeasureNs1482.tendstoDef sc 6) ∧
    ∀ v : Node2, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Φ × Fin (m + 1) => q') v (zmodAbsDef k v)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Φ × Fin (m + 1) => q) (zmodAbsDef k v) fun α => J α.1))) (R₁ / ϖ) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  have h_ne_zero_hyp_1776 : (0 : ℝ) < ϖ := by linarith
  have h_lt_hyp_1572 : (0 : ℝ≥0) < ϖ := by exact_mod_cast h_ne_zero_hyp_1776
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_hyp_22396 : ∀ v : Node2, ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) + m + ((zmodAbsDef k v : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro v
    cases v <;> simp [mvpolyPolyDef_574, zmodAbsDef] <;> linarith
  have h_card_le_hyp_160 : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have h_eq_hyp_1778 : R' ≤ R₁ := le_trans (Nat.le_mul_of_pos_left R' Fintype.card_pos) hR₁
  have hG' : sc.G ^ 2 ≤ (R' : ℝ) / ϖ := by
    rw [le_div_iff₀ h_ne_zero_hyp_1776, mul_comm]
    exact hR'
  have hG₁ : sc.G ^ 2 ≤ (R₁ : ℝ) / ϖ :=
    hG'.trans (div_le_div_of_nonneg_right (by exact_mod_cast h_eq_hyp_1778) h_ne_zero_hyp_1776.le)
  refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376
    (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 (Q := fun _ : Φ × Fin (m + 1) => q) (Q' := fun _ : Φ × Fin (m + 1) => q') mvpoly_poly_supp_mem_lem_114 v core_arithmetic_eq_lem_15176
      (zmodAbsDef k v) (mvpolyPolyDef_574 v) (h_step_hyp_22396 v) (fun α => J α.1) (fun _ => hq') (fun _ => diff_on_diff_exists_lem_8) hnm) hG₁⟩
  have hz : ∀ (i : Fin 3) (φ : Φ), WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i))
      (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') (injAbsDef_2 i) (zmodAbsDef k (injAbsDef_2 i))
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k (injAbsDef_2 i)) fun _ => J φ)))
      ((R' : ℝ) / ϖ) (ConvexMeasureNs1482.tendstoDef sc 5) := fun i φ =>
    CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376
      (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 (Q := fun _ : Unit × Fin (m + 1) => q) (Q' := fun _ : Unit × Fin (m + 1) => q') mvpoly_poly_supp_mem_lem_114
        (injAbsDef_2 i) (abs_le_lem_470 i) (zmodAbsDef k (injAbsDef_2 i)) (mvpolyPolyDef_574 (injAbsDef_2 i)) (h_step_hyp_22396 _) (fun _ => J φ)
        (fun _ => hq') (fun _ => diff_on_diff_exists_lem_8) h_card_le_hyp_160) hG'
  have h1 : ∀ v : Node2, MatrixLinearExpansionNs
      (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Φ × Fin (m + 1) => q') v (zmodAbsDef k v)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Φ × Fin (m + 1) => q) (zmodAbsDef k v) fun α => J α.1)))
      (tensorLiouvilleDef_10 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Φ × Fin (m + 1) => q')
        (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Φ × Fin (m + 1) => q'))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') v (zmodAbsDef k v)
          (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k v) fun _ => J φ)))) 0 := by
    intro v
    have e1 := CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : Φ × Fin (m + 1) => q') v (zmodAbsDef k v)
      (convex_measure_eq_of_zmod_lem_132 (q := fun _ : Φ × Fin (m + 1) => q)
        (fun α => ConvexMeasureNs1988.smul (((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + zmodAbsDef k v) (J α.1).toArtinGaloisNs814.toConvexMeasureNs1988))
    have e2 := CoreArithmeticNs32.convex_measure_eq_of_zmod_lem_402 (q := fun _ : Φ × Fin (m + 1) => q) (q' := fun _ : Φ × Fin (m + 1) => q') v
      (zmodAbsDef k v) (fun φ => ConvexMeasureNs1988.coreArithmeticDef_34 fun β : Unit × Fin (m + 1) =>
        ConvexMeasureNs1988.smul (((m - (β.2 : ℕ) : ℕ) : ℝ≥0) + zmodAbsDef k v) (J φ).toArtinGaloisNs814.toConvexMeasureNs1988)
    have matrix_linear_eq_lem_9940 := MatrixLinearExpansionNs.smul (mvpolyPolyDef_574 v) (convex_measure_prop_lem_1686 e1 e2)
    have matrix_linear_eq_lem_662 := convex_measure_prop_lem_1686 matrix_linear_eq_lem_9940 (convex_measure_eq_lem_1844 (mvpolyPolyDef_574 v) _ (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Φ × Fin (m + 1) => q'))
      (fun φ => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') v (zmodAbsDef k v)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k v) fun _ => J φ)))
    exact convex_measure_prop_lem_680 matrix_linear_eq_lem_662 (by simp)
  have s2 := MatrixLinearExpansionNs.smul 3 (MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 abs_le_lem_460 (by norm_num) h_lt_hyp_1572 R₁ fun i => h1 (injAbsDef_2 i))
  have witt_subspace_eq_lem_2272 := MatrixLinearExpansionNs.smul 3 (convex_measure_eq_of_inj_lem_42 inj_eq_lem_582 (1, 0) ϖ R₁ _
    (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Φ × Fin (m + 1) => q'))
    fun i => ConvexMeasureNs1988.coreArithmeticDef_34 fun φ => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') (injAbsDef_2 i)
      (zmodAbsDef k (injAbsDef_2 i)) (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k (injAbsDef_2 i)) fun _ => J φ)))
  have witt_subspace_eq_lem_3180 := MatrixLinearExpansionNs.smul 3 (MatrixLinearExpansionNs.tensorLiouvilleDef_10 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Φ × Fin (m + 1) => q'))
    (card_eq_of_inj_lem inj_eq_lem_582 abs_le_lem_460 (by norm_num) h_lt_hyp_1572 hR₁ _ fun i φ => hz i φ))
  have witt_subspace_le_lem_560 := convex_measure_eq_lem_1844 3 _ (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : Φ × Fin (m + 1) => q'))
    (fun φ => PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R' fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i))
      (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (m + 1) => q') (injAbsDef_2 i) (zmodAbsDef k (injAbsDef_2 i))
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (m + 1) => q) (zmodAbsDef k (injAbsDef_2 i)) fun _ => J φ)))
  refine convex_measure_prop_lem_680 (convex_measure_prop_lem_1686 (convex_measure_prop_lem_1686 (convex_measure_prop_lem_1686 s2 witt_subspace_eq_lem_2272) witt_subspace_eq_lem_3180) witt_subspace_le_lem_560) ?_
  obtain ⟨core_arithmetic_le_lem_4402, mvpoly_poly_eq_lem_1986, -, -, -, -⟩ := CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_le_lem_798 mvpoly_poly_supp_mem_lem_114
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by rw [CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_le_lem_1694]; exact Real.rpow_nonneg (by linarith) _
  have h_step_hyp_8504 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    rw [CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_le_lem_1694, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hinv : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) h_le_hyp_1090
  have hC : (Fintype.card Φ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hnm
    exact_mod_cast Fintype.card_le_of_surjective Prod.fst fun φ => ⟨(φ, 0), rfl⟩
  have val_fld_5594 : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have matrix_linear_eq_zero_lem_1390 : 0 ≤ 1 / (ϖ : ℝ) := by positivity
  have m1 : ConvexMeasureNs1482.tendstoDef sc 5 * Fintype.card Φ ≤ ConvexMeasureNs1482.tendstoDef sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC h_le_hyp_5278]
  have log_sum_prod_exists_lem : 1 / (ϖ : ℝ) * Fintype.card Φ ≤ ConvexMeasureNs1482.tendstoDef sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC matrix_linear_eq_zero_lem_1390, mul_le_mul_of_nonneg_right (hinv.trans h_step_hyp_8504)
      (le_trans zero_le_one (le_trans (by exact_mod_cast Fintype.card_pos) hC))]
  have core_arithmetic_eq_lem_18972 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by rw [CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_le_lem_1694]; exact Real.rpow_nonneg (by linarith) _
  have hd : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
  have hd' : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
  push_cast
  rw [hd, hd']
  nlinarith [hinv, mvpoly_poly_eq_lem_1986]

end ArtinDedekindLSeries.Full
