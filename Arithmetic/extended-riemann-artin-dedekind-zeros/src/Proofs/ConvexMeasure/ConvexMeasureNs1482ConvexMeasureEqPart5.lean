module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.Chain2ConvexMeasureConePart5
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem convex_measure_eq_lem_3860 {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)]
    {A : towerBound → ∀ α, Γ α} {X : towerBound → ∀ α, Δ α} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) :
    (∀ α, MatrixLinearNs1134 fun o => (A o α, X o α)) ∧ CombinatoricsGraphNs454 fun α o => (A o α, X o α) := by
  have hu : MatrixLinearNs1134 (fun o (α : σ) => (A o α, X o α)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (f := fun p α => (p.1 α, p.2 α))
      (PolynomialRingsNs52.convex_measure_eq_lem_4216
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }) _ h
  exact convex_measure_iff_lem_316.1 hu

theorem convex_measure_eq_of_log_card_lem_4 {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (h_step_hyp_55370 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Qs α) (as α)) {ζ : ∀ α, ZmodLogZmodStruct w sc (qs α) (as α)} (hζ : ∀ α, AbsZmodStruct2 (ζ α)) :
    MatrixLinearExpansionNs (core_arithmetic_prop_of_inj_lem 1 qs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
      (tendstoDef sc 1 * √(Fintype.card σ)) := by
  intro X hX
  obtain ⟨A, hA, h_log_hyp_334⟩ := sum_eq_zero_of_submodule_card_lem (∀ α, ZMod (Qs α)) hX.1
  have h_step_hyp_31534 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X A) := convex_measure_iff_lem_102.2 ⟨hX, hA, h_log_hyp_334.symm⟩
  have h_step_hyp_57240 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) := convex_measure_iff_lem_102.2 ⟨hA, hX, h_log_hyp_334⟩
  obtain ⟨hcu, hci⟩ := convex_measure_eq_lem_3860 h_step_hyp_57240
  have hXs := (convex_measure_iff_lem_316 (E := fun α o => X o α)).1 hX
  have hAs := (convex_measure_iff_lem_316 (E := fun α o => A o α)).1 hA
  have h_step_hyp_40802 : ConvexMeasureConeNs2 X ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) := (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).fix X hX
  have h_card_hyp_180 : ConvexMeasureConeNs14 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X) := convex_measure_eq_lem_3976 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).mean X hX)
  have h_step_hyp_41612 : absDef_484 X ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988).Y X :=
    ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_eq_lem_3932 w.A.toConvexMeasureNs210 hX.1 hA.1 h_log_hyp_334.symm h_card_hyp_180 h_step_hyp_40802 1
  show dist ((push (IsZmodZmodPropPred32 1 qs (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X) _ ≤ _
  rw [matrix_linear_eq_lem_12342 _ X A h_step_hyp_31534, ← h_step_hyp_41612]
  refine (CoreArithmeticNs24.core_arithmetic_le_lem_4532 X _ _).trans ?_
  show dist (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂
      (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A)
    (ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (ζ α).toConvexMeasureNs1988) X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) ≤ _
  have hF : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => A o α :=
    (artin_galois_eq_lem_10080 w.A hAs.2 fun α => (hAs.1 α).1).symm
  rw [one_smul, hF]
  set h_eq_hyp_9606 : ∀ α, towerBound → ZMod (Qs α) × ZMod (qs α) := fun α o => (A o α, X o α) with h_step_hyp_7792
  set x : σ → w.A.M.F := fun α => (J α).Y (mvpolyPolyDef_12 (fun o => A o α) (core_arithmetic_iff_lem_206 fun o => X o α)) with hx
  set x' : σ → w.A.M.F := fun α => (ζ α).Y fun o => X o α with hx'
  set f : σ → w.A.M.F := fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => A o α with hf
  have hS : ∀ α, (fun o => IsZmodZmodEqPred20 (A o) (X o) α) = mvpolyPolyDef_12 (fun o => A o α) (core_arithmetic_iff_lem_206 fun o => X o α) := by
    intro α
    funext o
    simp [IsZmodZmodEqPred20, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
  have matrix_eq_zero_lem_168 : ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun o => IsZmodZmodEqPred20 (A o) (X o)) = core_arithmetic_prop_lem_1546 Finset.univ x := by
    unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
    refine congrArg _ (funext fun α => ?_)
    show (J α).Y _ = _
    rw [hS α]
  have IsConvexMeasureExistsPred82 : ConvexMeasureNs1988.IsConvexMeasureEqPred134 (fun α => (ζ α).toConvexMeasureNs1988) X = core_arithmetic_prop_lem_1546 Finset.univ x' := rfl
  rw [matrix_eq_zero_lem_168, IsConvexMeasureExistsPred82]
  have hmem : ∀ α, x α ∈ absDef_476 w.A (h_eq_hyp_9606 α) ∧ x' α ∈ absDef_476 w.A (h_eq_hyp_9606 α) ∧
      f α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := by
    intro α
    have h_step_hyp_15150 : MatrixLinearNs1134 fun o => A o α := hAs.1 α
    have h_step_hyp_7040 : MatrixLinearNs1134 fun o => X o α := hXs.1 α
    have hind : Indep (fun o => A o α) (core_arithmetic_iff_lem_206 fun o => X o α) :=
      ((convex_measure_iff_lem_102 (E := fun o => A o α) (E' := fun o => X o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [core_arithmetic_iff_lem_206, h])
    have h_mvpoly_poly_hyp_42 : MatrixLinearNs1134 (mvpolyPolyDef_12 (fun o => A o α) (core_arithmetic_iff_lem_206 fun o => X o α)) := PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eq_lem_600 h_step_hyp_15150 hind
    have h_finite_hyp_88 : IsConvexMeasureEqPred184 (mvpolyPolyDef_12 (fun o => A o α) (core_arithmetic_iff_lem_206 fun o => X o α)) (h_eq_hyp_9606 α) := fun o o' h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
      rw [h1, h2]
    refine ⟨⟨((J α).fix _ h_mvpoly_poly_hyp_42).mono h_finite_hyp_88, (J α).mean _ h_mvpoly_poly_hyp_42⟩,
      ⟨((ζ α).fix _ h_step_hyp_7040).mono fun o o' h => (Prod.mk.inj h).2, (ζ α).mean _ h_step_hyp_7040⟩,
      ⟨(convex_measure_eq_lem_6708 h_step_hyp_15150.1).mono fun o o' h => (Prod.mk.inj h).1, ?_⟩⟩
    simpa using ConvexMeasureNs1988.convex_measure_eq_zero_lem_238 (w := w) (1 : ℝ≥0) _ h_step_hyp_15150
  have hxf : ∀ α, x α ⊞₂ f α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := fun α =>
    ⟨PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_eq_lem_178 (hmem α).1.1 (hmem α).2.2.1, by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have h_step_hyp_24848 : ∀ α, x' α ⊞₂ f α ∈ absDef_476 w.A (h_eq_hyp_9606 α) := fun α =>
    ⟨PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_eq_lem_178 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [FilteredRingGrading.convex_measure_eq_lem_1062, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  rw [(sum_eq_lem_1954 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    (sum_eq_lem_1954 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2]
  have hsq := (sum_eq_lem_1954 w.A hci hxf h_step_hyp_24848).1
  have val_fld_5822 : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_log_le_hyp_390 : 0 < sc.T := by linarith
  have h_step_hyp_5246 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have h3 := Real.sq_sqrt h_log_le_hyp_390.le
    have h2 : (2 : ℝ) ≤ √sc.T := by nlinarith [Real.sqrt_nonneg sc.T, sc.artin_galois_le_lem_1846]
    nlinarith [Real.sqrt_nonneg sc.T]
  have hcell : ∀ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ≤ 1 / sc.T := fun α =>
    (ζ α).cell (Qs α) (hQ α) ((h_step_hyp_55370 α).trans h_step_hyp_5246) (J α) (fun o => A o α) (fun o => X o α) (hcu α)
  have hT : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have has_deriv_eq_lem_62 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ f α) (core_arithmetic_prop_lem_1546 Finset.univ fun α => x' α ⊞₂ f α) ^ 2 ≤
      (1 / sc.T * √(Fintype.card σ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsq]
    calc ∑ α, dist (x α ⊞₂ f α) (x' α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, (1 / sc.T) ^ 2 :=
          Finset.sum_le_sum fun α _ => pow_le_pow_left₀ dist_nonneg (hcell α) 2
      _ = (1 / sc.T) ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have core_arithmetic_eq_lem_3242 : dist (core_arithmetic_prop_lem_1546 Finset.univ fun α => x α ⊞₂ f α) (core_arithmetic_prop_lem_1546 Finset.univ fun α => x' α ⊞₂ f α) ≤
      1 / sc.T * √(Fintype.card σ) := by
    have h := Real.sqrt_le_sqrt has_deriv_eq_lem_62
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have h_sum_hyp_8 : 1 / sc.T ≤ tendstoDef sc 1 := by
    unfold tendstoDef
    have h1 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    rw [Real.rpow_neg_one] at h1
    rw [one_div]
    exact h1
  exact core_arithmetic_eq_lem_3242.trans (mul_le_mul_of_nonneg_right h_sum_hyp_8 (Real.sqrt_nonneg _))

end ArtinDedekindLSeries.ConvexMeasureNs1482
