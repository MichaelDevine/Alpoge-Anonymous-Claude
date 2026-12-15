module

public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasure648
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.ConvexMeasureNs398ConvexMeasureLog
public import Proofs.ConvexMeasure.CutOutInWeightLogProdLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasure834
public import Proofs.ConvexMeasure.CoreArithmeticNs32VarsArtinGaloisEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs476ConvexMeasureMem
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs1052

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_lem_3854 {Γ : Type} [Fintype Γ] {y y' y'' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e)
    (h' : MatrixLinearExpansionNs y' y'' e') : MatrixLinearExpansionNs y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem artin_galois_subset_lem_36 {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {e e' : ℝ} (h : MatrixLinearExpansionNs y y' e) (he : e ≤ e') :
    MatrixLinearExpansionNs y y' e' := fun X hX => (h X hX).trans he

theorem convex_measure_eq_lem_336 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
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
  rw [convex_measure_eq_lem_336, dist_self]

theorem convex_measure_eq_of_inj_lem_42 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : CoreArithmeticNs118 f) (z : Fin k → ConvexMeasureNs1988 w Γ) :
    MatrixLinearExpansionNs (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R fun v => tensorLiouvilleDef_10 f hf (z v)) (tensorLiouvilleDef_10 f hf (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398.ConvexMeasureNs1052

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

theorem convex_measure_le_lem_1814 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 → CoreArithmeticNs3722 β r sc h_step_hyp_43606 US MatrixLinearNs900 Q →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ (J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η))
      (val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 (convexMeasureDef_680 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)) (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)
          ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) →
        MatrixLinearExpansionNs (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
          (PolynomialRingsNs52.tensorLiouvilleDef_10 (convexMeasureDef_834 β r Φ Q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
            (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => core_arithmetic_eq_lem_17920 h η β r k₀ Q val_fld_1388 α)) (ConvexMeasureNs1482.tendstoDef sc 6) := by
  obtain ⟨linearRecurrenceDef_38, h_mem_hyp_1720⟩ := convex_measure_prop_lem_518
  refine ⟨max linearRecurrenceDef_38 1, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q _ _ R₀ hN hR hS hR₀ h_step_hyp_34664 J val_fld_1388 matrix_eq_zero_lem_168
  obtain ⟨-, -, -, h_step_hyp_2664⟩ := h_mem_hyp_1720 hN (hR.mono (le_max_left linearRecurrenceDef_38 1)) hS J
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc := hR.env.polynomial_rings_exists_lem_300
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) mvpoly_poly_supp_mem_lem_114.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_5268 : (2 : ℝ) ≤ (convexMeasureDef_276 β r : ℝ) := by
    have : 2 ≤ convexMeasureDef_276 β r := by unfold convexMeasureDef_276; have := hN.prop_fld_2116; omega
    exact_mod_cast this
  have h_eq_hyp_1070 : sc.T ≤ h := by
    have h1 : sc.T ^ (max linearRecurrenceDef_38 1) ≤ h := hR.env.polynomial_rings_le_lem_1844
    have h2 : sc.T ≤ sc.T ^ (max linearRecurrenceDef_38 1) := le_self_pow₀ val_fld_5822 (by omega)
    linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r := by unfold convexMeasureDef_756; have := hN.h_pos; positivity
  have matrix_linear_mem_lem_1702 : ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) = convexMeasureDef_756 h * convexMeasureDef_276 β r := Real.coe_toNNReal _ matrix_linear_exists_lem_1318
  have h_tendsto_hyp_58 : sc.T ≤ ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) := by
    rw [matrix_linear_mem_lem_1702]; unfold convexMeasureDef_756; nlinarith
  have h_lt_hyp_462 : (0 : ℝ≥0) < Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) := by
    have : (0 : ℝ) < ((Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) : ℝ≥0) : ℝ) := by linarith
    exact_mod_cast this
  set t : ℝ≥0 := Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) with h_step_hyp_45322
  have h_norm_le_hyp_128 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast h_lt_hyp_462
  have hG₀ : sc.G ^ 2 ≤ (R₀ : ℝ) / t := by
    rw [le_div_iff₀ h_norm_le_hyp_128, matrix_linear_mem_lem_1702]; nlinarith [sq_nonneg sc.G]
  have hGK : sc.G ^ 2 ≤ (IsConvexMeasureEqPred32 h β r sc : ℝ) / t := by
    rw [le_div_iff₀ h_norm_le_hyp_128, matrix_linear_mem_lem_1702]
    have hc := Nat.le_ceil (convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2)
    have : (IsConvexMeasureEqPred32 h β r sc : ℝ) = (⌈convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2⌉₊ : ℝ) + 2 := by
      unfold IsConvexMeasureEqPred32; push_cast; ring
    rw [this]; nlinarith
  set M : ℕ := Fintype.card (ArtinGaloisNs1314 Φ β r) with h_step_hyp_22732
  have h_step_hyp_19976 : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.prop_fld_500
  have hK1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_card_le_hyp_130 : Fintype.card (Φ × Fin (r + 1)) ≤ M :=
    Fintype.card_le_of_surjective Prod.fst fun a => ⟨(a, 0), rfl⟩
  have hz : ∀ (v : Fin 3) (α : Φ × Fin (r + 1)), WittSubspaceNs982 (ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
      (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q) (some (primeDef_168 v)) (2 * r : ℝ≥0)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => MatrixLinearNs900) (2 * r : ℝ≥0) fun b => val_fld_1388 (α, b.2))))
      ((IsConvexMeasureEqPred32 h β r sc : ℝ) / t) (ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro v α
    haveI : Nonempty Φ := ⟨α.1⟩
    have h_card_hyp_128 : convexMeasureDef_68 β r + 2 * r + 1 ≤ M := by
      have e : M = Fintype.card Φ * (r + 1) * (convexMeasureDef_68 β r + 1) := by
        rw [h_step_hyp_22732]; simp only [ArtinGaloisNs1314, Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card Φ := Fintype.card_pos
      have h2 : 1 ≤ convexMeasureDef_68 β r := Nat.ceil_pos.2 (by have := hN.val_fld_5168; have := hN.prop_fld_2116; positivity)
      rw [e]
      calc convexMeasureDef_68 β r + 2 * r + 1 ≤ (r + 1) * (convexMeasureDef_68 β r + 1) := by
            nlinarith [Nat.le_mul_of_pos_right r h2]
        _ ≤ Fintype.card Φ * (r + 1) * (convexMeasureDef_68 β r + 1) := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ h1
    have h_card_le_hyp_260 : ((convexMeasureDef_68 β r : ℝ) + 2 * r + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have : ((convexMeasureDef_68 β r : ℝ) + 2 * r + 1) ≤ (M : ℝ) := by exact_mod_cast h_card_hyp_128
      linarith
    have core_arithmetic_eq_lem_15176 : ∀ u : ℤ, some (primeDef_168 v) = some u → |u| ≤ 2 := by
      intro u hu
      fin_cases v <;> simp [primeDef_168] at hu <;> subst hu <;> norm_num
    have h_step_hyp_23476 : (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      have : (1 : ℝ≥0) ≤ (convexMeasureDef_276 β r : ℝ≥0) := by
        have : (2 : ℝ≥0) ≤ (convexMeasureDef_276 β r : ℝ≥0) := by exact_mod_cast h_le_hyp_5268
        exact le_trans (by norm_num) this
      exact_mod_cast inv_le_one_of_one_le₀ this
    have hρ : (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (convexMeasureDef_68 β r : ℕ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      push_cast at h_step_hyp_23476 ⊢
      linarith
    have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
      have hs := hS.2.2.2.2
      have h_mem_hyp_4282 : 0 ≤ sc.τ * Q := mul_nonneg sc.core_arithmetic_lt_lem_244.le (Nat.cast_nonneg _)
      rcases le_or_gt 0 (10 * sc.Y ^ sc.n) with ha | ha
      · nlinarith
      · nlinarith
    have h_step_hyp_2524 : (Q : ℝ) ≤ MatrixLinearNs900 := by
      have hs := hS.1
      have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ convexMeasureDef_68 β r := one_le_pow₀ (by norm_num)
      have h5 : (1 : ℝ) ≤ (convexMeasureDef_68 β r + 1 : ℝ) := by linarith [(Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ _)]
      have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
      have h7 : (1 : ℝ) ≤ (4 : ℝ) ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h5) core_arithmetic_eq_lem_23628
      nlinarith
    have diff_on_diff_exists_lem_8 : Real.log MatrixLinearNs900 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h_lt_hyp_742 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      have := Real.log_le_log h_lt_hyp_742 h_step_hyp_2524
      linarith [hS.2.2.2.1]
    have hnm : (Fintype.card (Unit × Fin (convexMeasureDef_68 β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) ≤ 2 * r := by positivity
      linarith
    exact CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376
      (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 (Q := fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => MatrixLinearNs900)
        (Q' := fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q) mvpoly_poly_supp_mem_lem_114 (some (primeDef_168 v)) core_arithmetic_eq_lem_15176 (2 * r : ℝ≥0)
        ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) hρ (fun b => val_fld_1388 (α, b.2)) (fun _ => hQ') (fun _ => diff_on_diff_exists_lem_8) hnm) hGK
  have h_step_hyp_4362 : ∀ i : Fin 3, MatrixLinearExpansionNs (convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 i)) Q
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
      (tensorLiouvilleDef_10 (convexMeasureDef_834 β r Φ Q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α =>
        ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
          (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q) (some (primeDef_168 i)) (2 * r : ℝ≥0)
            (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => MatrixLinearNs900) (2 * r : ℝ≥0) fun b => val_fld_1388 (α, b.2)))))
      (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M) := by
    intro i
    have e1 := MatrixLinearExpansionNs.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
      (CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 i)) (2 * r : ℝ≥0) matrix_eq_zero_lem_168)
    have e2 := CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : ArtinGaloisNs1314 Φ β r => Q) (some (primeDef_168 i)) (2 * r : ℝ≥0)
      (Full.ConvexMeasureNs476.convex_measure_eq_of_zmod_lem_132 (q := fun _ : ArtinGaloisNs1314 Φ β r => MatrixLinearNs900)
        (fun x => ConvexMeasureNs1988.smul (((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (val_fld_1388 x).toArtinGaloisNs814.toConvexMeasureNs1988))
    have matrix_linear_eq_lem_9940 := CoreArithmeticNs32.convex_measure_eq_of_zmod_lem_402 (q := fun _ : ArtinGaloisNs1314 Φ β r => MatrixLinearNs900) (q' := fun _ : ArtinGaloisNs1314 Φ β r => Q)
      (some (primeDef_168 i)) (2 * r : ℝ≥0) (fun α => ConvexMeasureNs1988.coreArithmeticDef_34 fun b : Unit × Fin (convexMeasureDef_68 β r + 1) =>
        ConvexMeasureNs1988.smul (((convexMeasureDef_68 β r - (b.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (val_fld_1388 (α, b.2)).toArtinGaloisNs814.toConvexMeasureNs1988)
    have matrix_linear_eq_lem_662 := MatrixLinearExpansionNs.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) (ConvexMeasureNs1052.convex_measure_eq_lem_3854 e2 matrix_linear_eq_lem_9940)
    have matrix_linear_eq_lem_8308 := ConvexMeasureNs1052.convex_measure_eq_lem_1844 ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) _
      (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : ArtinGaloisNs1314 Φ β r => Q))
      (fun α => CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q) (some (primeDef_168 i)) (2 * r : ℝ≥0)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => MatrixLinearNs900) (2 * r : ℝ≥0) fun b => val_fld_1388 (α, b.2)))
    refine ConvexMeasureNs1052.artin_galois_subset_lem_36 (ConvexMeasureNs1052.convex_measure_eq_lem_3854 (ConvexMeasureNs1052.convex_measure_eq_lem_3854 e1 matrix_linear_eq_lem_662) matrix_linear_eq_lem_8308) ?_
    have h_lt_hyp_894 : (0 : ℝ) < (convexMeasureDef_276 β r : ℝ) := by linarith
    push_cast
    field_simp
    simp
  have c1 := convex_measure_prop_of_inj_lem_2 inj_eq_lem_68 log_prod_le_lem_4 (by norm_num) h_lt_hyp_462
    (le_max_left R₀ (Fintype.card (Φ × Fin (r + 1)) * IsConvexMeasureEqPred32 h β r sc))
    (fun i => convex_measure_eq_lem_6218 (Φ := Φ) (β := β) (r := r) (some (primeDef_168 i)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
    (o := 2 * ConvexMeasureNs1482.tendstoDef sc 5) fun i => CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376 (h_step_hyp_2664 i) hG₀
  have c2 := MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_68 log_prod_le_lem_4 (by norm_num) h_lt_hyp_462
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * IsConvexMeasureEqPred32 h β r sc)) h_step_hyp_4362
  have matrix_linear_eq_lem_12938 := ConvexMeasureNs1052.convex_measure_eq_of_inj_lem_42 inj_eq_lem_68 (0, 1) t
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * IsConvexMeasureEqPred32 h β r sc)) (convexMeasureDef_834 β r Φ Q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
    fun i => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
      (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => Q) (some (primeDef_168 i)) (2 * r : ℝ≥0)
        (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : Unit × Fin (convexMeasureDef_68 β r + 1) => MatrixLinearNs900) (2 * r : ℝ≥0) fun b => val_fld_1388 (α, b.2)))
  have combinatoricsGraphDef_634 := MatrixLinearExpansionNs.tensorLiouvilleDef_10 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (convexMeasureDef_834 β r Φ Q))
    (card_eq_of_inj_lem inj_eq_lem_68 log_prod_le_lem_4 (by norm_num) h_lt_hyp_462
      (le_max_right R₀ (Fintype.card (Φ × Fin (r + 1)) * IsConvexMeasureEqPred32 h β r sc)) _ hz)
  refine ConvexMeasureNs1052.artin_galois_subset_lem_36
    (ConvexMeasureNs1052.convex_measure_eq_lem_3854 c1 (ConvexMeasureNs1052.convex_measure_eq_lem_3854 c2 (ConvexMeasureNs1052.convex_measure_eq_lem_3854 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634))) ?_
  obtain ⟨core_arithmetic_le_lem_4402, mvpoly_poly_eq_lem_1986, -, -, -, -⟩ := CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_le_lem_798 mvpoly_poly_supp_mem_lem_114
  have h_exp_hyp_20 : ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    rw [CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_le_lem_1694, CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_le_lem_1694]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_2908 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    rw [CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_le_lem_1694, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by rw [CoreArithmeticNs32.ConvexMeasureNs1508.convex_measure_le_lem_1694]; exact Real.rpow_nonneg (by linarith) _
  have core_arithmetic_le_of_exp_norm_lem : 1 / (t : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le val_fld_2864 h_tendsto_hyp_58
  set K := sc.T ^ (1 / 1000 : ℝ) with h_step_hyp_26958
  have hsq : Real.sqrt M ≤ K := by
    have hs0 := Real.sqrt_nonneg (M : ℝ)
    have det_eq_lem_132 := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    nlinarith
  have hB : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ K := by
    have : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ M := by exact_mod_cast h_card_le_hyp_130
    linarith
  have hB0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have h_le_hyp_9468 : ConvexMeasureNs1482.tendstoDef sc 5 ≤ K * ConvexMeasureNs1482.tendstoDef sc 5 := by
    have := mul_le_mul_of_nonneg_right hK1 h_le_hyp_5278
    linarith
  have linear_recurrence_eq_lem_486 : ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M ≤ ConvexMeasureNs1482.tendstoDef sc 6 / 200 :=
    calc ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M ≤ ConvexMeasureNs1482.tendstoDef sc 5 * K := mul_le_mul h_exp_hyp_20 hsq (Real.sqrt_nonneg _) h_le_hyp_5278
      _ = K * ConvexMeasureNs1482.tendstoDef sc 5 := mul_comm _ _
      _ ≤ ConvexMeasureNs1482.tendstoDef sc 6 / 200 := core_arithmetic_le_lem_4402
  have linear_recurrence_eq_lem_500 : 2 * ConvexMeasureNs1482.tendstoDef sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ 2 * (ConvexMeasureNs1482.tendstoDef sc 6 / 200) := by
    have h1 : ConvexMeasureNs1482.tendstoDef sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ ConvexMeasureNs1482.tendstoDef sc 5 * K := mul_le_mul_of_nonneg_left hB h_le_hyp_5278
    have h2 : ConvexMeasureNs1482.tendstoDef sc 5 * K = K * ConvexMeasureNs1482.tendstoDef sc 5 := mul_comm _ _
    have h3 : 2 * ConvexMeasureNs1482.tendstoDef sc 5 * Fintype.card (Φ × Fin (r + 1)) =
        2 * (ConvexMeasureNs1482.tendstoDef sc 5 * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have linear_recurrence_eq_lem_320 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ 22 * (ConvexMeasureNs1482.tendstoDef sc 6 / 200) := by
    have h1 : 1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ ConvexMeasureNs1482.tendstoDef sc 5 * K :=
      mul_le_mul (core_arithmetic_le_of_exp_norm_lem.trans h_le_hyp_2908) hB hB0 h_le_hyp_5278
    have h2 : ConvexMeasureNs1482.tendstoDef sc 5 * K = K * ConvexMeasureNs1482.tendstoDef sc 5 := mul_comm _ _
    have h3 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) =
        22 * (1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have linear_recurrence_eq_lem_844 : 4 * (2 * ConvexMeasureNs1482.tendstoDef sc 5) ≤ 8 * (ConvexMeasureNs1482.tendstoDef sc 6 / 200) := by linarith
  have linear_recurrence_eq_lem_372 : 4 / (t : ℝ) + 2 / (t : ℝ) ≤ 6 * (ConvexMeasureNs1482.tendstoDef sc 6 / 200) := by
    have h3 : 4 / (t : ℝ) + 2 / (t : ℝ) = 6 * (1 / (t : ℝ)) := by ring
    rw [h3]
    linarith
  have hfin : 4 * (2 * ConvexMeasureNs1482.tendstoDef sc 5) + (4 / (t : ℝ) + 2 / (t : ℝ)) + ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt M +
      2 * ConvexMeasureNs1482.tendstoDef sc 5 * Fintype.card (Φ × Fin (r + 1)) + 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤
      ConvexMeasureNs1482.tendstoDef sc 6 := by
    linarith
  refine le_trans (le_of_eq ?_) hfin
  ring

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs398
