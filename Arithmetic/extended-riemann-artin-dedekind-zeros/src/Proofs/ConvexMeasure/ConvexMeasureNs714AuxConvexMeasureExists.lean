module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs976ConvexMeasureLog
public import Proofs.ConvexMeasure.CutOutInWeightLogProdLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure578
public import Proofs.ConvexMeasure.ConvexMeasureNs1508Log12
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs128CardEq632
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs406CardEqLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs714

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight ArtinDedekindLSeries.ConvexMeasureNs406

def IsConvexMeasureExistsPred26 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U h_step_hyp_43606 US zc : ℝ} {MatrixLinearNs900 Q Q₂ : ℕ} [NeZero MatrixLinearNs900] [NeZero Q] [NeZero Q₂] {R₀ : ℕ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q ≤ MatrixLinearNs900 → h * sc.T ^ 2 * Q₂ ≤ Q → h_step_hyp_43606 ≤ Real.log MatrixLinearNs900 →
    Real.log MatrixLinearNs900 ≤ US → 2 * Real.log MatrixLinearNs900 ≤ sc.T ^ (1 / 1000 : ℝ) → zc ≤ Real.log Q₂ → h_step_hyp_43606 ≤ Real.log Q₂ → Real.log Q₂ ≤ US →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ J : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc MatrixLinearNs900 ((convexMeasureDef_690 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η),
      Le IsZmodZmodEqPred20 (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
        (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) (C * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) ∧
      Le (fun a d => IsZmodZmodEqPred20 a (-d)) (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
        (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) (C * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)))

section Aux

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_prop_lem_726 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ}
    {y y' : ConvexMeasureNs1988 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X h_log_hyp_334 => ?_⟩
  rw [← hy X]
  exact (h2 A X h_log_hyp_334).trans hδ

private theorem convex_measure_prop_lem_96 {σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ] {Q q : σ → ℕ}
    [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
    {act : CoreArithmeticNs2200.Box Q → CoreArithmeticNs2200.Box q → CoreArithmeticNs2200.Box Q} {ξ : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box Q)} {y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box q)} :
    Le act ξ y 0 := by
  refine ⟨fun d => ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨b, Subsingleton.elim _ _⟩⟩,
    fun A X _ => ?_⟩
  have hA : (fun o => act (A o) (X o)) = A := funext fun o => Subsingleton.elim _ _
  rw [hA, dist_self]

private theorem convex_measure_prop_lem_344 {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} {R R' o o' : ℝ} (h : WittSubspaceNs982 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : WittSubspaceNs982 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem zmod_eq_lem_590 {Γ : Type} [Fintype Γ] : WittSubspaceNs42 (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ) 0 0 0 :=
  fun _ _ => ⟨0, IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350, by simp [PolynomialRingsNs52.mvpoly_poly_eq_lem_20]⟩


private theorem convex_measure_prop_of_log_inj_lem_22 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ}
    {r : ℕ} {q Q Q₂ : ℕ} [NeZero q] [NeZero Q] [NeZero Q₂] (v : Node2) (h_lt_hyp_894 : 0 < convexMeasureDef_276 β r)
    (Y : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => q))
    (g : CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q₂) → CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q₂))
    (hg : Function.Injective g) (hρ : (convexMeasureDef_68 β r : ℝ) + 2 * r ≤ sc.T) (hQ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q)
    (hq : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (q : ℝ)) + Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun a d => IsZmodZmodEqPred20 a (g d)) (convex_measure_eq_lem_6218 (β := β) v Q Y)
      (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  have val_fld_1524 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.artin_galois_le_lem_1846; positivity
  have hE := CoreArithmeticNs32.convex_measure_eq_of_log_card_lem_8 (w := w) (q := fun _ : ArtinGaloisNs1314 Φ β r => q) (q' := fun _ => Q) mvpoly_poly_supp_mem_lem_114 v
    (2 * r : ℝ≥0) (by push_cast; exact hρ) (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) Y) (fun γ => CoreArithmeticNs32.lift (g γ))
    (fun γ α => by
      have core_arithmetic_eq_lem_15176 : ((g γ α).val : ℝ) ≤ Q₂ := by exact_mod_cast (ZMod.val_lt (g γ α)).le
      have habs : (|(CoreArithmeticNs32.lift (g γ) α : ℤ)| : ℝ) = ((g γ α).val : ℝ) := by
        unfold CoreArithmeticNs32.lift
        rw [Int.cast_natCast]
        exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs]
      exact le_trans (mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 val_fld_1524) hQ) hq hΓ hnm
  have hS := convex_measure_eq_lem_1682 hE ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
  have he : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _
  refine convex_measure_prop_lem_726 hS ?_ ?_ ?_
  · funext a d
    funext α
    simp [CoreArithmeticNs32.IsZmodZmodEqPred2, CoreArithmeticNs32.lift, IsZmodZmodEqPred20]
  · intro X
    have hinj : Function.Injective fun γ => CoreArithmeticNs32.lift (g γ) := by
      intro a b hab
      apply hg
      funext α
      have h1 := congrFun hab α
      simp only [CoreArithmeticNs32.lift, Nat.cast_inj] at h1
      exact ZMod.val_injective _ h1
    have hF : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => CoreArithmeticNs32.lift (g (X o))) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X :=
      convex_measure_eq_lem_5488 (fun ω ω' h => by show CoreArithmeticNs32.lift (g (X ω)) = CoreArithmeticNs32.lift (g (X ω')); rw [h]) (fun ω ω' h => hinj h)
    show ((convexMeasureDef_276 β r : ℝ≥0)⁻¹) • ((((convexMeasureDef_68 β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0)) •
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => CoreArithmeticNs32.lift (g (X o))) = (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X
    rw [smul_smul, hF]
    congr 1
    have coeff_ne_zero_of_val_lem : (convexMeasureDef_276 β r : ℝ≥0) ≠ 0 := by exact_mod_cast h_lt_hyp_894.ne'
    rw [show ((convexMeasureDef_68 β r : ℕ) : ℝ≥0) + 2 * (r : ℝ≥0) = (convexMeasureDef_276 β r : ℝ≥0) by simp [convexMeasureDef_276]]
    exact inv_mul_cancel₀ coeff_ne_zero_of_val_lem
  · have h_le_hyp_10326 : ((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ convexMeasureDef_276 β r := by exact_mod_cast h_lt_hyp_894
      push_cast
      exact inv_le_one_of_one_le₀ this
    calc (((convexMeasureDef_276 β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ConvexMeasureNs1482.tendstoDef sc 5 ≤ 1 * ConvexMeasureNs1482.tendstoDef sc 5 :=
          mul_le_mul_of_nonneg_right h_le_hyp_10326 he
      _ = ConvexMeasureNs1482.tendstoDef sc 5 := one_mul _

end Aux


set_option maxHeartbeats 800000 in
theorem card_eq_zero_lem_50 : IsConvexMeasureExistsPred26 := by
  refine ⟨4000, 300, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc MatrixLinearNs900 Q Q₂ _ _ _ R₀ hN hR h_le_hyp_8790 hQ h_lt_hyp_32 h_lt_hyp_1814 h_step_hyp_33846 deriv_card_coeff_prop_lem h_step_hyp_49532 h_step_hyp_3594
    hR₁ hR₂ J
  by_cases prop_fld_1538 : Fintype.card (ArtinGaloisNs1314 Φ β r) = 0
  · have : IsEmpty (ArtinGaloisNs1314 Φ β r) := Fintype.card_eq_zero_iff.mp prop_fld_1538
    rw [prop_fld_1538, Nat.cast_zero, Real.sqrt_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · exact convex_measure_prop_lem_96 (σ := ArtinGaloisNs1314 Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
    · exact convex_measure_prop_lem_96 (σ := ArtinGaloisNs1314 Φ β r) (Q := fun _ => Q) (q := fun _ => Q₂)
        (act := fun a d => IsZmodZmodEqPred20 a (-d))
  have hM1 : (1 : ℝ) ≤ Fintype.card (ArtinGaloisNs1314 Φ β r) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr prop_fld_1538
  have hE := hR.env
  have h_lt_hyp_894 : 0 < convexMeasureDef_276 β r := by
    have := hN.prop_fld_2116
    unfold convexMeasureDef_276
    omega
  set t : ℝ≥0 := Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) with h_step_hyp_29808
  obtain ⟨h_le_hyp_1528, h_le_hyp_8220, h_eq_hyp_1070, val_fld_4290⟩ := core_arithmetic_le_lem_4320 hE.polynomial_rings_exists_lem_300.1 hE.polynomial_rings_le_lem_1844 hE.prop_fld_2206
  obtain ⟨hu0, h_coeff_hyp_12, h_step_hyp_4510, h_step_hyp_24928⟩ := convex_measure_le_lem_294 hE.polynomial_rings_exists_lem_300.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_1528
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_step_hyp_47444 := sc.polynomial_rings_le_lem_1844
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := val_fld_5822.trans h_step_hyp_47444
  have h_ne_zero_hyp_1506 : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos val_fld_2938
  have h_le_hyp_8352 : sc.T ≤ sc.G ^ 2 := h_step_hyp_47444.trans (le_self_pow₀ val_fld_2938 (by norm_num))
  set M : ℝ := (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) with h_step_hyp_22732
  have h_det_hyp_42 : M ≤ u := hE.prop_fld_500
  have h_step_hyp_29554 : M ≤ sc.T := h_det_hyp_42.trans h_step_hyp_4510
  have h_le_hyp_13140 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h_log_le_hyp_576 : Real.log MatrixLinearNs900 ≤ u := h_lt_hyp_1814.trans hR.prop_fld_1702
  have h_log_hyp_436 : Real.log Q₂ ≤ u := h_step_hyp_3594.trans hR.prop_fld_1702
  have h_lt_hyp_742 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
  have h_le_hyp_11248 : (Q : ℝ) ≤ MatrixLinearNs900 := by
    have hF : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 := by
      have h1 : (1 : ℝ) ≤ 4 ^ convexMeasureDef_68 β r := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ convexMeasureDef_68 β r + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) (convexMeasureDef_68 β r)]
      have h3 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    calc (Q : ℝ) = 1 * Q := (one_mul _).symm
      _ ≤ 4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * Q := mul_le_mul_of_nonneg_right hF h_lt_hyp_742.le
      _ ≤ MatrixLinearNs900 := h_le_hyp_8790
  have h_log_hyp_64 : Real.log Q ≤ u := (Real.log_le_log h_lt_hyp_742 h_le_hyp_11248).trans h_log_le_hyp_576
  have hcard : Real.log (Fintype.card (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) = M * Real.log Q₂ := by
    rw [show Fintype.card (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂) = Q₂ ^ Fintype.card (ArtinGaloisNs1314 Φ β r) by
      simp [CoreArithmeticNs2200.Box, Fintype.card_pi, ZMod.card, Finset.prod_const]]
    rw [Nat.cast_pow, Real.log_pow]
  have h_log_hyp_104 : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL h_le_hyp_13140).trans (mul_le_mul_of_nonneg_right h_det_hyp_42 hu0)
  have h_le_hyp_11408 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul h_step_hyp_4510 h_step_hyp_4510 hu0 val_fld_2864.le
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ n : ℕ, Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.val_fld_5168
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have h_le_hyp_7846 : (r : ℝ) ≤ convexMeasureDef_68 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ convexMeasureDef_68 β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.prop_fld_1198 hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have h_le_hyp_11928 : (20 : ℝ) ≤ Θ := by
    have h1 := hR.prop_fld_358
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.prop_fld_1198]
    linarith only [h1, h2]
  have prop_fld_1586 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [h_le_hyp_11928]) (by norm_num)) hE.prop_fld_1010
  have h_le_hyp_13792 : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by simp [convexMeasureDef_276]
  have h_le_hyp_4874 : (convexMeasureDef_68 β r : ℝ) + 2 * r ≤ sc.T := by
    have h_eq_hyp_702 : (convexMeasureDef_68 β r : ℝ) ≤ Θ := hR.val_fld_5334
    have h3 := mul_le_mul_of_nonneg_right h_le_hyp_11928 (by linarith only [h_le_hyp_11928] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [h_eq_hyp_702, h3, e, prop_fld_1586, h_le_hyp_7846, h_le_hyp_11928]
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by rw [h_le_hyp_13792]; linarith only [h_le_hyp_7846, hr1]
  have h_le_hyp_1860 : (convexMeasureDef_276 β r : ℝ) ≤ sc.T := by rw [h_le_hyp_13792]; exact h_le_hyp_4874
  have h_step_hyp_53030 : 0 < convexMeasureDef_756 h * convexMeasureDef_276 β r := by
    unfold convexMeasureDef_756; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [h_step_hyp_29808]; exact Real.toNNReal_pos.mpr h_step_hyp_53030
  have h_norm_le_hyp_128 : (t : ℝ) = convexMeasureDef_756 h * convexMeasureDef_276 β r := Real.coe_toNNReal _ h_step_hyp_53030.le
  have h_mem_hyp_1858 : sc.T ≤ (t : ℝ) := by
    rw [h_norm_le_hyp_128]
    refine h_eq_hyp_1070.trans ?_
    unfold convexMeasureDef_756
    have := hN.h_pos
    nlinarith only [h_le_hyp_10326, this]
  have h_eq_hyp_154 : 1 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_eq_hyp_2992 : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [h_norm_le_hyp_128]; exact h_step_hyp_53030), h_norm_le_hyp_128]
    have e : sc.G ^ 2 * (convexMeasureDef_756 h * convexMeasureDef_276 β r) = convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ ConvexMeasureNs1482.tendstoDef sc 5 := (one_div_le_one_div_of_le val_fld_2864 h_mem_hyp_1858).trans h_eq_hyp_154
  have h_log_le_hyp_990 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506).trans (by linarith only)
  have h_step_hyp_24114 : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have h_eq_hyp_4060 : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [h_step_hyp_24114]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_step_hyp_47444 (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [h_log_le_hyp_990]
  have h_le_hyp_4022 : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [h_step_hyp_24114]
    exact one_le_mul_of_one_le_of_one_le val_fld_5822 (one_le_pow₀ val_fld_2938)
  have hQ₂ : (Q₂ : ℝ) * sc.T ^ 4 ≤ Q :=
    calc (Q₂ : ℝ) * sc.T ^ 4 = sc.T ^ 2 * (sc.T ^ 2 * Q₂) := by ring
      _ ≤ h * (sc.T ^ 2 * Q₂) := mul_le_mul_of_nonneg_right h_le_hyp_8220 (by positivity)
      _ = h * sc.T ^ 2 * Q₂ := by ring
      _ ≤ Q := hQ
  have hq : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) + Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [mvpoly_poly_tot_deg_le_lem_206, mvpoly_poly_tot_deg_le_lem_206, h_coeff_hyp_12]
    linarith only [h_log_hyp_104 h_log_le_hyp_576, h_log_hyp_104 h_log_hyp_64, h_step_hyp_24928]
  have hΓ : Real.log (Fintype.card (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    rw [hcard, h_coeff_hyp_12]
    linarith only [h_log_hyp_104 h_log_hyp_436, h_step_hyp_24928, mul_nonneg hu0 hu0]
  obtain ⟨h_step_hyp_10806, h_step_hyp_34886, h_step_hyp_60792, h_step_hyp_30594, h_step_hyp_35142⟩ := convex_measure_le_lem_3692 (T := sc.T) (G := sc.G) (M := M) (ρ := (convexMeasureDef_276 β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) h_le_hyp_1528 val_fld_4290 h_step_hyp_47444 h_le_hyp_13140 h_step_hyp_29554 h_le_hyp_10326 h_le_hyp_1860 h_le_hyp_4022 h_eq_hyp_4060
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, h_ne_hyp_154, h_step_hyp_18094⟩ := log_le_lem_306 (T := sc.T) (G := sc.G) (M := M) (ρ := (convexMeasureDef_276 β r : ℝ))
    h_le_hyp_1528 val_fld_4290 h_step_hyp_47444 h_le_hyp_13140 h_step_hyp_29554 h_le_hyp_10326 h_le_hyp_1860 hK
  have matrix_linear_eq_lem_6442 : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.tot_deg_le_lem_36.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num)))
  obtain ⟨h_step_hyp_7332, h_step_hyp_5874⟩ := convex_measure_le_lem_3708 (M := M) h_le_hyp_1528 val_fld_4290 h_step_hyp_47444 h_step_hyp_29554 sc.polynomial_rings_lt_lem_40.le matrix_linear_eq_lem_6442
  have hr : PolynomialRingsNs52.ConvexMeasureStruct30 (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ val_fld_2938 (show 20 ≠ 0 by norm_num), h_le_hyp_1528, h_step_hyp_47444]
    · linarith only [le_self_pow₀ val_fld_2938 (show 2 ≠ 0 by norm_num), h_le_hyp_1528, h_step_hyp_47444]
    · exact pow_le_pow_right₀ val_fld_2938 (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ val_fld_2938 (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ val_fld_2938
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) hE.prop_fld_1654
  have hpi := card_eq_of_log_lem_2 (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ val_fld_2938 (show 3 ≠ 0 by norm_num), h_le_hyp_1528, h_step_hyp_47444])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) hE.prop_fld_1654) hK0 h_step_hyp_34886 h_ne_hyp_154 le_rfl
  have h_step_hyp_2576 : ∀ i : Fin 3, WittSubspaceNs982 (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
      (R₀ / t) (3 * ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro i
    have hH : Real.log (∏ _α : ArtinGaloisNs1314 Φ β r, (MatrixLinearNs900 : ℝ)) ≤ sc.T ^ 2 := by
      rw [mvpoly_poly_tot_deg_le_lem_206]; exact (h_log_hyp_104 h_log_le_hyp_576).trans h_le_hyp_11408
    have hl := ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs976.convex_measure_prop_of_log_prod_lem_6 hr (some (primeDef_168 i)) Q (Y := ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988)
      (σ := sc.T) hN.prop_fld_2116 val_fld_5822 h_le_hyp_8352 hH (h_le_hyp_1860.trans h_le_hyp_8352) h_step_hyp_10806 h_step_hyp_60792 h_step_hyp_18094 hpi
    exact convex_measure_prop_lem_344 (ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_prop_lem_578 hl) (fun _ => rfl) (h_step_hyp_30594.trans h_eq_hyp_2992)
      (by linarith only [h_step_hyp_7332, h_eq_hyp_154])
  have h_step_hyp_12346 : WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) (R₀ / t) (3 * ConvexMeasureNs1482.tendstoDef sc 5) := by
    have hH : ∀ X : towerBound → CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q₂), MatrixLinearNs1134 X →
        H (fun o => id (X o)) ≤ sc.T ^ 2 := by
      intro X hX
      have h1 : H X ≤ Real.log (Fintype.card (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) := PlacedTensorLiouville.Heights.ConvexMeasureNs320.log_card_le_lem_28 hX.1
      rw [hcard] at h1
      exact h1.trans ((h_log_hyp_104 h_log_hyp_436).trans h_le_hyp_11408)
    have hz := PolynomialRingsNs52.log_prop_lem_42 hr (1 : ℝ≥0) (by simp only [NNReal.coe_one]; exact one_le_pow₀ val_fld_2938)
      (id : CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q₂) → _) val_fld_5822 h_le_hyp_8352 hH (by positivity) (by positivity)
      (zmod_eq_lem_590 (w := w))
    refine convex_measure_prop_lem_344 (ArtinDedekindLSeries.CoreArithmeticNs2200.convex_measure_prop_lem_578 hz) (fun X => convex_measure_eq_lem_2438 _) ?_ ?_
    · have := h_step_hyp_35142.trans h_eq_hyp_2992
      simp only [NNReal.coe_one]
      linarith only [this]
    · simp only [NNReal.coe_one]
      linarith only [h_step_hyp_5874, h_eq_hyp_154]
  have he : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg val_fld_2864.le _
  have key : ∀ g : CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q₂) → CoreArithmeticNs2200.Box (fun _ : ArtinGaloisNs1314 Φ β r => Q₂),
      Function.Injective g →
      Le (fun a d => IsZmodZmodEqPred20 a (g d)) (convexMeasureDef_618 h Q R₀ (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
        (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂))
        (300 * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
    intro g hg
    have h_step_hyp_4362 : ∀ i : Fin 3, Le (fun a d => IsZmodZmodEqPred20 a (g d))
        (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
        (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) (ConvexMeasureNs1482.tendstoDef sc 5) := fun i =>
      convex_measure_prop_of_log_inj_lem_22 hE.polynomial_rings_exists_lem_300 _ h_lt_hyp_894 _ g hg h_le_hyp_4874 hQ₂ hq hΓ hE.prop_fld_500
    have hc := convex_measure_prop_of_inj_lem_18 inj_eq_lem_68 log_prod_le_lem_4 (by norm_num) ht (R := R₀) (R' := R₀)
      (ξ := fun i => convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) Q (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J x).toArtinGaloisNs814.toConvexMeasureNs1988))
      (y := fun _ => (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂))) h_step_hyp_4362 h_step_hyp_2576 (fun _ => h_step_hyp_12346)
    have hn := convex_measure_eq_of_inj_lem_52 inj_eq_lem_68 log_prod_le_lem_4 (by norm_num) ht
      (R := R₀) (ConvexMeasureNs1988.coreArithmeticDef_2316 1 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : ArtinGaloisNs1314 Φ β r => Q₂)) h_step_hyp_12346
    have hfin := convex_measure_prop_lem_1752 hc hn
    refine polynomial_rings_prop_lem_1776 hfin ?_
    have hsq : 1 ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hM1
    have h_le_hyp_11280 : (100 : ℝ) / t ≤ 100 * ConvexMeasureNs1482.tendstoDef sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    have h_step_hyp_13280 : (22 : ℝ) / t ≤ 22 * ConvexMeasureNs1482.tendstoDef sc 5 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left htT (by norm_num)
    calc ConvexMeasureNs1482.tendstoDef sc 5 + 20 * (3 * ConvexMeasureNs1482.tendstoDef sc 5) + 100 / (t : ℝ) + 2 * (2 * (3 * ConvexMeasureNs1482.tendstoDef sc 5) + 22 / (t : ℝ))
        ≤ 300 * ConvexMeasureNs1482.tendstoDef sc 5 * 1 := by linarith
      _ ≤ 300 * ConvexMeasureNs1482.tendstoDef sc 5 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by gcongr
  exact ⟨key id Function.injective_id, key (fun d => -d) neg_injective⟩

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs714
