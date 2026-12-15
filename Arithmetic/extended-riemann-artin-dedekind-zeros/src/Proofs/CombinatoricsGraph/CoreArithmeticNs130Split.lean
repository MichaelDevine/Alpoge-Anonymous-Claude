module

public import Proofs.CoreArithmetic.CoreArithmeticNs130ArtinGalois26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesExpIntegralLe
public import Proofs.ConvexMeasure.CoreArithmeticNs3244ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs3244CoreArithmeticEq
public import Proofs.ConvexMeasure.ConvexMeasureNs584ConvexMeasure508
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1090SqrtSumEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace ConvexMeasureNs2000

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ}

def split (Φ : Type) (r N : ℕ) : Fin N × (Φ × Fin (r + 1)) ≃ (Φ × Fin N) × Fin (r + 1) where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun β := (β.1.2, (β.1.1, β.2))
  left_inv _ := rfl
  right_inv _ := rfl

def core_arithmetic_prop_lem_420 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ (i : Fin N) (α : Φ × Fin (r + 1)), Γ ((α.1, i), α.2) where
  toFun X i α := X ((α.1, i), α.2)
  invFun Y β := Y β.1.2 (β.1.1, β.2)
  left_inv _ := rfl
  right_inv _ := rfl

def combinatoricsGraphDef_542 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ p : Fin N × (Φ × Fin (r + 1)), Γ (split Φ r N p) where
  toFun X p := X (split Φ r N p)
  invFun Y β := Y ((split Φ r N).symm β)
  left_inv _ := rfl
  right_inv _ := rfl

theorem combinatorics_graph_eq_lem_184 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} [∀ β, Fintype (Γ β)] (G : ∀ β, ConvexMeasureNs1988 w (Γ β))
    (X : towerBound → ∀ β, Γ β) (hX : MatrixLinearNs1134 X) :
    (ConvexMeasureNs1988.coreArithmeticDef_34 G).Y X = (ConvexMeasureNs1988.coreArithmeticDef_34 fun i : Fin N => ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Φ × Fin (r + 1) => G ((α.1, i), α.2)).Y
      fun o => core_arithmetic_prop_lem_420 (X o) := by
  rw [ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.core_arithmetic_eq_lem_1460 (split Φ r N) G X hX]
  exact ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.convex_measure_eq_lem_5058 (fun p => G (split Φ r N p)) _
    (convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 combinatoricsGraphDef_542) X hX)

theorem convex_measure_eq_of_bij_lem_18 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : CoreArithmeticNs118 fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem combinatorics_graph_eq_lem_6370 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ val_fld_48 : ConvexMeasureNs1988 w Γ}
    {y y' : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, MatrixLinearNs1134 X → val_fld_48.Y X = ξ.Y X)
    (hy : ∀ X, MatrixLinearNs1134 X → y'.Y X = y.Y X) : Le act val_fld_48 y' δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have hA : MatrixLinearNs1134 A := convex_measure_eq_lem_5558 matrix_linear_eq_lem_9628 _ h_log_hyp_334
  have hX : MatrixLinearNs1134 X := convex_measure_eq_lem_5558 matrix_linear_eq_lem_9380 _ h_log_hyp_334
  have hB : MatrixLinearNs1134 fun o => act (A o) (X o) := convex_measure_eq_lem_5558 (convex_measure_eq_of_bij_lem_18 h.1) _ h_log_hyp_334
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X h_log_hyp_334

theorem convex_measure_le_lem_2452 {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) : 0 ≤ coreArithmeticDef_414 y := by
  unfold coreArithmeticDef_414
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

theorem sqrt_card_sum_eq_lem (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

theorem sum_le_lem_306 (Φ : Type) [Fintype Φ] (r N : ℕ) :
    ((N * Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) = Fintype.card ((Φ × Fin N) × Fin (r + 1)) := by
  push_cast [Fintype.card_prod, Fintype.card_fin]
  ring

end ConvexMeasureNs2000

open ConvexMeasureNs2000 in
theorem CoreArithmeticNs3078.card_eq_lem_300 {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ : ℕ} [NeZero q] [NeZero q₁] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em : ℝ} {S S₁ h_step_hyp_30626 : ℝ} (hr : ConvexMeasureStruct30 S S₁ h_step_hyp_30626) (N : ℕ) (hN1 : 1 ≤ N)
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (I : CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ CoreArithmeticNs3798 h_step_hyp_51048 em) :
    ∃ I' : CoreArithmeticNs3078 w sc h η β r (Φ × Fin N) q q₁ (fun α => h_step_hyp_58240 (α.1.1, α.2)) k₀
        (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
        (Real.sqrt N * o + 1 / S₁) (Real.sqrt N * ν) lo U δ δ₁ CoreArithmeticNs3798 (N * h_step_hyp_51048)
        (N * em),
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), ZmodLogZmodStruct w sc q ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η)) (e' : ℝ), 0 ≤ e' →
        MatrixLinearExpansionNs I.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) e' →
          MatrixLinearExpansionNs I'.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : (Φ × Fin N) × Fin (r + 1) => (ζ (α.1.1, α.2)).toConvexMeasureNs1988)
            (Real.sqrt N * e') := by
  have hbx := PolynomialRingsNs52.convex_measure_eq_lem_4216 (core_arithmetic_prop_lem_420 (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q))
  set y' : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : (Φ × Fin N) × Fin (r + 1) => q) :=
    tensorLiouvilleDef_10 (core_arithmetic_prop_lem_420 (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q)) hbx (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => I.y)
    with hy'
  have hM : ∀ c : ℝ, 0 ≤ c → Real.sqrt (∑ _i : Fin N, (c * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2) =
      c * Real.sqrt (Fintype.card ((Φ × Fin N) × Fin (r + 1))) := by
    intro c hc
    rw [ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244.sqrt_sum_eq_lem_2 N _ (mul_nonneg hc (Real.sqrt_nonneg _)), sum_le_lem_306]
  refine ⟨{
    prop_fld_1368 := fun α j k => I.prop_fld_1368 (α.1.1, α.2) j k
    prop_fld_376 := fun α j k => I.prop_fld_376 (α.1.1, α.2) j k
    prop_fld_1660 := fun α j k hk => I.prop_fld_1660 (α.1.1, α.2) j k hk
    prop_fld_1416 := fun α j k hk => I.prop_fld_1416 (α.1.1, α.2) j k hk
    y := y'
    rat := convex_measure_prop_lem_496 hbx (PolynomialRingsNs52.log_sqrt_eq_lem_2 hr hR hN₁ hD I.rat I.abs_le_lem_2132 hN h1)
    abs_le_lem_2132 := ?_
    abv := ?_
    upper := ?_
    mod := convex_measure_prop_lem_1650 hbx (ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs584.convex_measure_prop_lem_508 fun _ => I.mod)
    val_fld_4388 := I.val_fld_4388 }, ?_⟩
  ·
    by_cases hX : ∃ X : towerBound → CoreArithmeticNs2200.Box (fun _ : (Φ × Fin N) × Fin (r + 1) => q), MatrixLinearNs1134 X
    · obtain ⟨X, hX⟩ := hX
      rw [matrix_linear_exists_lem_1344 _ X hX]
      have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun o => core_arithmetic_prop_lem_420 (Γ := fun _ => ZMod q) (X o) := convex_measure_eq_lem_5558 hbx X hX
      have h0 : MatrixLinearExpansionNs I.y (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q)) (coreArithmeticDef_414 I.y) := by
        intro Z hZ'
        rw [matrix_linear_exists_lem_1344 I.y Z hZ']
        exact le_of_eq rfl
      have h2 := MatrixLinearExpansionNs.coreArithmeticDef_34 (F := fun _ : Fin N => I.y) (F' := fun _ => PolynomialRingsNs52.mvpoly_poly_eq_lem_20) (e := fun _ => coreArithmeticDef_414 I.y)
        (fun _ => h0) _ IsConvexMeasureExistsPred82
      have hz : (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q))).Y
          (fun o => core_arithmetic_prop_lem_420 (Γ := fun _ => ZMod q) (X o)) = 0 :=
        PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878.convex_measure_eq_zero_lem_176 fun _ _ => rfl
      rw [hz, sqrt_card_sum_eq_lem N (convex_measure_le_lem_2452 I.y)] at h2
      calc norm_integral_eq_of_measurable_lem (y'.Y X) = dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin N => I.y).Y fun o => core_arithmetic_prop_lem_420 (Γ := fun _ => ZMod q) (X o)) 0 :=
            rfl
        _ ≤ Real.sqrt N * coreArithmeticDef_414 I.y := h2
        _ ≤ Real.sqrt N * ν := mul_le_mul_of_nonneg_left I.abs_le_lem_2132 (Real.sqrt_nonneg _)
    · rw [coreArithmeticDef_414, dif_neg hX]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_trans (convex_measure_le_lem_2452 I.y) I.abs_le_lem_2132)
  ·
    intro Q _ hQ hlo J
    have hi : ∀ i : Fin N, Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Φ × Fin (r + 1) => (J ((α.1, i), α.2)).toArtinGaloisNs814.toConvexMeasureNs1988) I.y
        (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.abv (fun α => Q ((α.1, i), α.2)) (fun α => hQ _) (fun α => hlo _) (fun α => J ((α.1, i), α.2))
    have h2 := convex_measure_eq_lem_6596 (sqrt_sum_eq_lem (act := fun _ => IsZmodZmodEqPred20) hi) hbx
    have h3 := convex_measure_eq_lem_4032 h2 (core_arithmetic_prop_lem_420 (Φ := Φ) (r := r) (N := N) (Γ := fun β => ZMod (Q β)))
    have h4 := combinatorics_graph_eq_lem_6370 (act := IsZmodZmodEqPred20) (val_fld_48 := ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (J β).toArtinGaloisNs814.toConvexMeasureNs1988) (y' := y') h3
      (fun X hX => combinatorics_graph_eq_lem_184 _ X hX) (fun _ _ => rfl)
    rw [hM δ hδ] at h4
    exact h4
  ·
    intro ζ₁ hG
    have hi : ∀ i : Fin N, Le IsZmodZmodEqPred20 I.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : Φ × Fin (r + 1) => (ζ₁ ((α.1, i), α.2)).toConvexMeasureNs1988)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.upper (fun α => ζ₁ ((α.1, i), α.2)) fun α => hG _
    have h2 := convex_measure_eq_lem_4032 (sqrt_sum_eq_lem (act := fun _ => IsZmodZmodEqPred20) hi) (core_arithmetic_prop_lem_420 (Φ := Φ) (r := r) (N := N)
      (Γ := fun _ => ZMod q))
    have h3 := convex_measure_eq_lem_6596 h2 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (core_arithmetic_prop_lem_420 (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q₁)))
    have h4 := combinatorics_graph_eq_lem_6370 (act := IsZmodZmodEqPred20) (val_fld_48 := y') (y' := ConvexMeasureNs1988.coreArithmeticDef_34 fun β => (ζ₁ β).toConvexMeasureNs1988) h3
      (fun _ _ => rfl) (fun X hX => combinatorics_graph_eq_lem_184 _ X hX)
    rw [hM δ₁ hδ₁] at h4
    exact h4
  ·
    intro ζ e' he h_eq_hyp_9768 X hX
    have h2 := MatrixLinearExpansionNs.coreArithmeticDef_34 (F := fun _ : Fin N => I.y) (F' := fun _ => ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) (e := fun _ => e')
      (fun _ => h_eq_hyp_9768)
    have h3 := MatrixLinearExpansionNs.tensorLiouvilleDef_10 hbx h2 X hX
    rw [sqrt_card_sum_eq_lem N he] at h3
    rw [combinatorics_graph_eq_lem_184 _ X hX]
    exact h3

end ArtinDedekindLSeries.CoreArithmeticNs130
