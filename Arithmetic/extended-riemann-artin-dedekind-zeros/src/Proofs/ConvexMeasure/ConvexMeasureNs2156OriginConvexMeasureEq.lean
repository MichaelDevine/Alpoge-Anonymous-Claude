module
public import Proofs.ConvexMeasure.MatrixLinearNs28InjLe22
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.LiftShadowLogEq14Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs2156

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

section Origin

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private lemma convex_measure_eq_zero_lem_700 (p : w.A.M.F) : norm_integral_eq_of_measurable_lem p = dist p 0 := by
  rw [← convex_measure_le_lem_3588 (0 : w.A.M.F) p, convex_measure_eq_lem_2438, dist_comm]

private lemma convex_measure_eq_zero_lem_200 : H (IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset CombinatoricsGraphNs16)) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      (card_abs_prod_le_lem fun ω => IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16) ω = c) = 1 := by
    intro c
    have : (fun ω => IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [card_abs_prod_le_lem]
  simp [hs]

private lemma convex_measure_eq_zero_lem_942 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : w.A.M.F) := PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 Z

private lemma convex_measure_eq_zero_lem_48 (θ : ℝ≥0) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (0 : w.A.M.F)) = 0 := by
  have hB : (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16)).Is (IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16)) := by
    rw [CombinatoricsGraphNs104.convex_measure_iff_lem_158]
    ext a b
    unfold PlacedTensorLiouville.coreArithmeticDef_826
    exact Iff.rfl
  rw [abs_le_lem_1736 hB (convex_measure_eq_zero_lem_942 _) θ]
  have hneg : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 w.A.toConvexMeasureNs210 (∅ : Finset CombinatoricsGraphNs16)) = 0 := by
    have h2 := (convex_measure_eq_lem_1878 (W := w.A.toConvexMeasureNs210) (∅ : Finset CombinatoricsGraphNs16)).2
    rw [convex_measure_eq_zero_lem_200] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16)) = convexMeasureDef_424 w.A.toConvexMeasureNs210 ∅ := by
    simp [WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6]
  refine le_antisymm ?_ (convex_measure_eq_zero_lem_728 _)
  calc norm_integral_eq_of_measurable_lem (absDef_484 (IsPrimeLePred116 ∅) (0 ⊞₂ θ • WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 ∅)))
      ≤ norm_integral_eq_of_measurable_lem (0 ⊞₂ θ • WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16))) := Lift.convex_measure_le_lem_3418 _ _
    _ ≤ norm_integral_eq_of_measurable_lem (0 : w.A.M.F) + norm_integral_eq_of_measurable_lem (θ • WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16))) :=
        PlacedTensorLiouville.MatrixLinearNs370.Chain2.convex_measure_le_lem_1508 _ _
    _ = 0 := by rw [convex_measure_iff_lem_362, convex_measure_eq_lem_6884, hB', hneg]; simp

private lemma convex_measure_le_lem_3624 (R : ℝ) (hR : 0 ≤ R) : ConvexMeasureExactNs (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, show -R ≤ 0 by linarith]
  · intro a ha
    simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, show ¬ a ≤ 0 by intro h; linarith]

private lemma convex_measure_eq_lem_2304 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma convex_measure_eq_lem_4564 {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

private lemma convex_measure_prop_lem_1112 {Γ Φ : Type} [Fintype Γ] (c : ℝ≥0) (v : Node2)
    (T : Γ → Φ × Fin (0 + 1) → ℤ) : ConvexMeasureNs1988.smul c (convexMeasureDef_10 (w := w) 0 v T) = PolynomialRingsNs52.mvpoly_poly_eq_lem_20 := by
  apply convex_measure_eq_lem_4564
  funext X
  show c • convexMeasureDef_194 (w := w) v T X = 0
  simp [convexMeasureDef_194, core_arithmetic_prop_lem_1546]

end Origin

section MatrixLinearNs626

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ CoreArithmeticNs3984 : ℕ} [NeZero CoreArithmeticNs3984] {ϖ : ℝ≥0} {R : ℕ}

private lemma convex_measure_prop_lem_1176 (hϖ : 0 < ϖ) (X : towerBound → MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984) (hX : MatrixLinearNs1134 X) :
    dist ((MatrixLinearNs2814 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have hl : (fun i : Fin 3 => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i))
      (convexMeasureDef_10 (w := w) 0 (injAbsDef_2 i) (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984))) =
      fun _ => (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984)) :=
    funext fun i => convex_measure_prop_lem_1112 _ _ _
  have h2 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R
      fun _ => (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984))) PolynomialRingsNs52.mvpoly_poly_eq_lem_20 (2 * 0 + 22 / ϖ) := by
    refine PolynomialRingsNs52.convex_measure_eq_of_inj_lem_52 inj_eq_lem_582 convex_measure_eq_lem_2304 (by norm_num) hϖ PolynomialRingsNs52.mvpoly_poly_eq_lem_20 (fun Y hY => ?_)
    exact ⟨0, convex_measure_le_lem_3624 _ (by positivity), by simp [PolynomialRingsNs52.mvpoly_poly_eq_lem_20]⟩
  have e2 := h2 X hX
  have hz : (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984)).Y X = 0 := rfl
  rw [hz] at e2
  show dist ((3 : ℝ≥0) • (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i))
      (convexMeasureDef_10 (w := w) 0 (injAbsDef_2 i) (convexMeasureDef_790 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984))).Y X) 0 ≤ _
  rw [hl, ← convex_measure_eq_zero_lem_700, convex_measure_eq_lem_6884, convex_measure_eq_zero_lem_700]
  have matrix_linear_eq_lem_9940 : (66 : ℝ) / ϖ = 3 * (22 / ϖ) := by ring
  rw [matrix_linear_eq_lem_9940]
  push_cast
  linarith

private lemma convex_measure_prop_lem_600 (hϖ : 0 < ϖ) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R) PolynomialRingsNs52.mvpoly_poly_eq_lem_20 (66 / ϖ) :=
  fun X hX => convex_measure_prop_lem_1176 hϖ X hX

private lemma convex_measure_prop_lem_322 (hϖ : 0 < ϖ) (X : towerBound → MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984) (hX : MatrixLinearNs1134 X) :
    dist ((matrix_linear_le_lem_562 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have h1 : dist ((matrix_linear_le_lem_562 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y X)
      ((PolynomialRingsNs52.card_prop_lem_8 (5 * ((0 : ℕ) : ℝ≥0)) (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984))).Y X) ≤
      66 / ϖ :=
    PolynomialRingsNs52.MatrixLinearExpansionNs.card_prop_lem_8 _ (convex_measure_prop_lem_600 hϖ) X hX
  have h0 : dist ((PolynomialRingsNs52.card_prop_lem_8 (5 * ((0 : ℕ) : ℝ≥0))
      (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984))).Y X) 0 = 0 := by
    show dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 _ 0) 0 = 0
    rw [← convex_measure_eq_zero_lem_700]
    exact convex_measure_eq_zero_lem_48 _
  have h3 := dist_triangle ((matrix_linear_le_lem_562 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y X)
    ((PolynomialRingsNs52.card_prop_lem_8 (5 * ((0 : ℕ) : ℝ≥0)) (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984))).Y X) 0
  exact (le_trans h3 (add_le_add h1 h0.le)).trans_eq (add_zero _)

private lemma convex_measure_eq_of_bij_zmod_lem {N₁ : ℕ} (D : MatrixLinearNs1586 κ 0 → ZMod N₁) :
    Function.Bijective fun a : MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 => zmodDef_64 a D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => (b.1, fun α => b.2 α - ((D α).val : ZMod CoreArithmeticNs3984)), fun a => ?_, fun b => ?_⟩
  · simp [zmodDef_64, IsZmodZmodEqPred20]
  · refine Prod.ext rfl (funext fun α => ?_)
    show b.2 α - ((D α).val : ZMod CoreArithmeticNs3984) + ((D α).val : ZMod CoreArithmeticNs3984) = b.2 α
    ring

private lemma zmod_eq_lem_186 {N₁ : ℕ} [NeZero N₁] :
    CoreArithmeticNs118 fun p : MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 × (MatrixLinearNs1586 κ 0 → ZMod N₁) => zmodDef_64 p.1 p.2 := by
  intro c
  have e : {p : MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 × (MatrixLinearNs1586 κ 0 → ZMod N₁) // zmodDef_64 p.1 p.2 = c} ≃
      (MatrixLinearNs1586 κ 0 → ZMod N₁) :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((c.1, fun α => c.2 α - ((d α).val : ZMod CoreArithmeticNs3984)), d),
        Prod.ext rfl (funext fun α => by
          show c.2 α - ((d α).val : ZMod CoreArithmeticNs3984) + ((d α).val : ZMod CoreArithmeticNs3984) = c.2 α
          ring)⟩
      left_inv := fun p => by
        obtain ⟨⟨x, d⟩, h⟩ := p
        subst h
        apply Subtype.ext
        simp [zmodDef_64, IsZmodZmodEqPred20]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, mul_comm]
  exact (Fintype.card_prod _ _).symm

end MatrixLinearNs626

theorem convex_measure_prop_lem_1362 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {κ CoreArithmeticNs3984 N₁ : ℕ} [NeZero CoreArithmeticNs3984] [NeZero N₁] {ϖ : ℝ≥0}
    {R i₀ kl val_fld_1420 : ℕ} {o : ℝ} (hϖ : 0 < ϖ) (ho : 1000 / (ϖ : ℝ) ≤ o) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (MatrixLinearNs2814 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R)
        (PolynomialRingsNs52.convex_measure_prop_lem_130 (5 * ((0 : ℕ) : ℝ≥0)) id (matrix_linear_le_lem_562 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R)) o ∧
    ∀ ζ : ∀ α : MatrixLinearNs1586 κ 0, ZmodLogZmodStruct w sc N₁ (IsSumZmodLePred g i₀ kl val_fld_1420 α),
      Le (zmodDef_64 (𝓔 := ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ))) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R)
        (ConvexMeasureNs1988.smul (5 * ((0 : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) o := by
  have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
  have h_step_hyp_45854 : (66 : ℝ) / ϖ = 66 * (1 / ϖ) := by ring
  have h_eq_hyp_1540 : (1000 : ℝ) / ϖ = 1000 * (1 / ϖ) := by ring
  have h5 : (5 * ((0 : ℕ) : ℝ≥0)) = 0 := by simp
  refine ⟨fun X hX => ?_, fun ζ => ⟨fun D => convex_measure_eq_of_bij_zmod_lem D, fun A X h_log_hyp_334 => ?_⟩⟩
  · show dist ((MatrixLinearNs2814 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y X)
      ((matrix_linear_le_lem_562 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y X ⊞₂
        (5 * ((0 : ℕ) : ℝ≥0)) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => id (X o)) ≤ o
    rw [h5, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]
    have h1 := convex_measure_prop_lem_1176 (w := w) (R := R) hϖ X hX
    have h2 := convex_measure_prop_lem_322 (w := w) (R := R) hϖ X hX
    have h3 := dist_triangle ((MatrixLinearNs2814 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y X) 0
      ((matrix_linear_le_lem_562 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y X)
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [h_step_hyp_45854] at h1 h2
    rw [h_eq_hyp_1540] at ho
    linarith
  · have hy : ∀ Z, (ConvexMeasureNs1988.smul (5 * ((0 : ℕ) : ℝ≥0)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)).Y Z = 0 := fun Z => by
      show (5 * ((0 : ℕ) : ℝ≥0)) • _ = 0
      rw [h5, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    rw [hy, convex_measure_eq_lem_2852, convex_measure_eq_lem_2852]
    have hA : MatrixLinearNs1134 A := PolynomialRingsNs52.convex_measure_eq_lem_5558 PolynomialRingsNs52.matrix_linear_eq_lem_9628 _ h_log_hyp_334
    have hA' : MatrixLinearNs1134 fun o => zmodDef_64 (A o) (X o) :=
      PolynomialRingsNs52.convex_measure_eq_lem_5558 (f := fun p : MatrixLinearNs2330 ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 × (MatrixLinearNs1586 κ 0 → ZMod N₁) =>
        zmodDef_64 p.1 p.2) zmod_eq_lem_186 _ h_log_hyp_334
    have h1 := convex_measure_prop_lem_322 (w := w) (R := R) hϖ A hA
    have h2 := convex_measure_prop_lem_322 (w := w) (R := R) hϖ _ hA'
    have h3 := dist_triangle ((matrix_linear_le_lem_562 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y A) 0
      ((matrix_linear_le_lem_562 (w := w) ({0} : Finset (MatrixLinearNs1586 κ 0 → ℤ)) CoreArithmeticNs3984 ϖ R).Y fun o => zmodDef_64 (A o) (X o))
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [h_step_hyp_45854] at h1 h2
    rw [h_eq_hyp_1540] at ho
    linarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs212.ConvexMeasureNs2156

