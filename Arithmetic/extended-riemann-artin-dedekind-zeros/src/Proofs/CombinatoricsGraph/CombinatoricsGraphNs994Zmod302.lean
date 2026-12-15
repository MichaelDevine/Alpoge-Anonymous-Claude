module
public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart5
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CombinatoricsGraphNs994

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section CoreArithmeticNs2976

def zmodDef_302 (σ : Type) (Q : ℕ) : (σ → ZMod Q) ≃ (σ × Fin 1 → ZMod Q) where
  toFun B p := B p.1
  invFun C α := C (α, 0)
  left_inv _ := rfl
  right_inv C := funext fun p => by
    obtain ⟨α, l⟩ := p
    rw [Fin.fin_one_eq_zero l]

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem combinatorics_graph_prop_lem_230 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ}
    {y y' : ConvexMeasureNs1988 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X h_log_hyp_334 => ?_⟩
  rw [← hy X]
  exact (h2 A X h_log_hyp_334).trans hδ

theorem combinatorics_graph_eq_lem_4760 {Γ Δ Δ' : Type} (X : towerBound → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f' (X o)) := by
  unfold IsMvpolyPolyIdealEqZeroPred12
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem combinatorics_graph_eq_of_inj_lem_6 {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : towerBound → Γ) :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X :=
  combinatorics_graph_eq_lem_4760 X f id fun _ _ => hf.eq_iff

theorem combinatorics_graph_eq_of_inj_lem_2 {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : towerBound → Γ)
    (u : w.A.M.F) : absDef_484 (fun o => f (X o)) u = absDef_484 X u := by
  unfold absDef_484
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2]
  refine forall_congr' fun g => imp_congr_left ⟨fun h => funext fun o => hf ?_, fun h => funext fun o => ?_⟩
  · have := congrFun h o
    simpa [convex_measure_eq_lem_1760] using this
  · have := congrFun h o
    simp only [convex_measure_eq_lem_1760, Function.comp_apply] at this ⊢
    rw [this]

theorem zmod_eq_zero_lem_42 (u : ℕ → w.A.M.F) : core_arithmetic_prop_lem_1546 (Finset.range 0) u = 0 := by
  simp [core_arithmetic_prop_lem_1546]

theorem combinatorics_graph_prop_of_zmod_lem_16 {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q' : ℕ} [NeZero Q] [NeZero Q']
    (y : ConvexMeasureNs1988 w (σ → ZMod Q')) (X : towerBound → (σ → ZMod Q)) :
    (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_302 σ Q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (zmodDef_302 σ Q))
        (CoreArithmeticNs32.wittSubspaceDef_20 (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_302 σ Q').symm (PolynomialRingsNs52.convex_measure_eq_lem_4216 (zmodDef_302 σ Q').symm) y))).Y X =
      (PolynomialRingsNs52.core_arithmetic_prop_of_inj_lem 1 (fun _ : σ => Q) y).Y X := by
  dsimp only [PolynomialRingsNs52.tensorLiouvilleDef_10, ConvexMeasureNs1988.tensorLiouvilleDef_10, CoreArithmeticNs32.wittSubspaceDef_20, PolynomialRingsNs52.core_arithmetic_prop_of_inj_lem]
  by_cases hU : ∃ U' : towerBound → (σ → ZMod Q'), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U')
  · obtain ⟨U', hU'⟩ := hU
    have polynomial_rings_le_lem_644 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => zmodDef_302 σ Q (X o)) (fun o => zmodDef_302 σ Q' (U' o))) :=
      PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 ((zmodDef_302 σ Q).prodCongr (zmodDef_302 σ Q'))) _ hU'
    rw [PolynomialRingsNs52.matrix_linear_eq_lem_12342 _ _ _ polynomial_rings_le_lem_644, PolynomialRingsNs52.matrix_linear_eq_lem_12342 _ _ _ hU', combinatorics_graph_eq_of_inj_lem_2 (zmodDef_302 σ Q).injective]
    congr 1
    dsimp only [CoreArithmeticNs32.IsZmodZmodPropPred44, CoreArithmeticNs32.zmodDef_268, PolynomialRingsNs52.IsZmodZmodPropPred32, PolynomialRingsNs52.tensorLiouvilleDef_10, ConvexMeasureNs1988.tensorLiouvilleDef_10, mvpoly_poly_eq_lem_28]
    rw [zmod_eq_zero_lem_42, convex_measure_eq_lem_2438, combinatorics_graph_eq_of_inj_lem_6 (zmodDef_302 σ Q').injective U']
    congr 2
    funext o α
    simp [zmodDef_302, CoreArithmeticNs32.IsZmodZmodEqPred2, CoreArithmeticNs32.polynomial_rings_eq_lem_6924, ArtinDedekindLSeries.Filter.IsAbsLePred, CoreArithmeticNs32.lift, IsZmodZmodEqPred20]
  · have polynomial_rings_le_lem_644 : ¬ ∃ U : towerBound → (σ × Fin 1 → ZMod Q'), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => zmodDef_302 σ Q (X o)) U) := by
      rintro ⟨U, h_lt_hyp_20⟩
      exact hU ⟨fun o => (zmodDef_302 σ Q').symm (U o),
        PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 ((zmodDef_302 σ Q).prodCongr (zmodDef_302 σ Q')).symm) _ h_lt_hyp_20⟩
    change PolynomialRingsNs52.IsConvexMeasureExistsPred14 _ (fun o => zmodDef_302 σ Q (X o)) = PolynomialRingsNs52.IsConvexMeasureExistsPred14 _ X
    unfold PolynomialRingsNs52.IsConvexMeasureExistsPred14
    rw [dif_neg polynomial_rings_le_lem_644, dif_neg hU]

theorem combinatorics_graph_le_lem_2066 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {x : ℝ} (hx : 1 ≤ 5000 * x) : (10 : ℝ) ≤ sc.T ^ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : (10 : ℝ) ^ (5000 * x) = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := by
    rw [Real.rpow_mul (by norm_num)]
    norm_cast
  calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
    _ ≤ (10 : ℝ) ^ (5000 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := h1
    _ ≤ sc.T ^ x := Real.rpow_le_rpow (by positivity) hT.1 hx0

theorem combinatorics_graph_le_lem_2926 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ConvexMeasureNs1482.tendstoDef sc 5 + 2 * (ConvexMeasureNs1482.tendstoDef sc 1 * √s) ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) (combinatorics_graph_le_lem_2066 hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have matrix_linear_eq_lem_8308 : ConvexMeasureNs1482.tendstoDef sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold ConvexMeasureNs1482.tendstoDef; norm_num
  have core_arithmetic_eq_lem_18972 : ConvexMeasureNs1482.tendstoDef sc 6 = sc.T ^ (2 / 729 : ℝ) * sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold ConvexMeasureNs1482.tendstoDef; rw [← Real.rpow_add h_lt_hyp_1728]; norm_num
  have e1 : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold ConvexMeasureNs1482.tendstoDef; norm_num
  have hsq : √s ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc √s ≤ √(sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hs
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
  have h13 : sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 243 : ℝ)) := by
    calc sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = sc.T ^ (-(1 / 3 : ℝ) + 1 / 2000) := (Real.rpow_add h_lt_hyp_1728 _ _).symm
      _ ≤ sc.T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h3 : (3 : ℝ) ≤ sc.T ^ (2 / 729 : ℝ) := le_trans (by norm_num) (combinatorics_graph_le_lem_2066 hT (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(1 / 243 : ℝ)) := by positivity
  rw [matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, e1]
  nlinarith


theorem combinatorics_graph_prop_of_log_card_lem_2 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q Q' : ℕ) [NeZero Q]
    [NeZero Q'] (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2) (h_step_hyp_2524 : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (h_det_hyp_44 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (J' : ∀ α, w.ConvexMeasureNs1206 sc Q' (p α))
    (J : ∀ α, w.ConvexMeasureNs1206 sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)
      (CoreArithmeticNs32.convexMeasureDef_880 (w := w) ρ t) (ConvexMeasureNs1482.tendstoDef sc 6) := by
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) (combinatorics_graph_le_lem_2066 hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have ha0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have h_log_le_hyp_76 : 0 ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have h_log_le_hyp_762 : 0 ≤ Real.log (Q' : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q'))
  have h_mem_hyp_1032 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcell := fun α => ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 hT h_mem_hyp_1032 (J α)
  choose ζ h_step_hyp_5916 h_step_hyp_40526 using hcell
  have h_eq_hyp_144 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988) = ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988 := by
    congr 1
    funext α
    exact h_step_hyp_5916 α
  have hN1 := ConvexMeasureNs1482.convex_measure_eq_of_log_card_lem_4 (w := w) (sc := sc) (qs := fun _ : σ => Q) (Qs := fun _ : σ => Q')
    (fun _ => h_step_hyp_2524) (fun _ => h_det_hyp_44) hT hσ J' h_step_hyp_40526
  rw [h_eq_hyp_144] at hN1
  have hq : Real.log (∏ _α : σ × Fin (0 + 1), (Q' : ℝ)) + Real.log (∏ _α : σ × Fin (0 + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one,
      Real.log_pow]
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add h_lt_hyp_1728]; norm_num
    have hsplit : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (1 / 125 : ℝ) * sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add h_lt_hyp_1728]; norm_num
    have h_step_hyp_48100 : (10 : ℝ) ≤ sc.T ^ (1 / 125 : ℝ) := combinatorics_graph_le_lem_2066 hT (by norm_num)
    have polynomial_rings_eq_lem_496 : 0 ≤ sc.T ^ (1 / 500 : ℝ) := by positivity
    have h_le_hyp_11494 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have e1 : (Fintype.card σ : ℝ) * Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ h_det_hyp_44 h_log_le_hyp_762 ha0
    have e2 : (Fintype.card σ : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ h_mem_hyp_1032 h_log_le_hyp_76 ha0
    rw [hsplit]
    push_cast
    nlinarith
  have h_step_hyp_63162 : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hΓ.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
  have hnm : (Fintype.card (σ × Fin (0 + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa [Fintype.card_prod] using hσ
  have hE := CoreArithmeticNs32.convex_measure_eq_of_log_card_lem_8 (w := w) (Φ := σ) (r := 0) (q := fun _ : σ × Fin (0 + 1) => Q')
    (q' := fun _ : σ × Fin (0 + 1) => Q) (Γ := Γ) hT none 1 (by push_cast; linarith)
    (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_302 σ Q').symm (PolynomialRingsNs52.convex_measure_eq_lem_4216 (zmodDef_302 σ Q').symm)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988))
    (fun γ p => t γ p.1) (fun γ p => ht γ p.1) hq h_step_hyp_63162 hnm
  have hL := PolynomialRingsNs52.convex_measure_eq_lem_4032 hE (zmodDef_302 σ Q)
  have hN2 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_302 σ Q) (PolynomialRingsNs52.convex_measure_eq_lem_4216 (zmodDef_302 σ Q))
        (CoreArithmeticNs32.wittSubspaceDef_20 (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (PolynomialRingsNs52.tensorLiouvilleDef_10 (zmodDef_302 σ Q').symm (PolynomialRingsNs52.convex_measure_eq_lem_4216 (zmodDef_302 σ Q').symm)
            (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988))))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1482.tendstoDef sc 1 * √(Fintype.card σ)) := by
    intro X hX
    rw [combinatorics_graph_prop_of_zmod_lem_16]
    exact hN1 X hX
  have hL2 := PolynomialRingsNs52.convex_measure_prop_lem_472 hL hN2
  have val_fld_4420 : Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (CoreArithmeticNs32.convexMeasureDef_880 (w := w) 1 t) (ConvexMeasureNs1482.tendstoDef sc 6) := by
    refine combinatorics_graph_prop_lem_230 hL2 ?_ ?_ ?_
    · funext B γ
      funext α
      rfl
    · intro X
      show ((((0 : ℕ) : ℝ≥0) + 1) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => (fun p : σ × Fin (0 + 1) => t (X o) p.1)) =
        (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => t (X o)
      rw [combinatorics_graph_eq_lem_4760 X (fun γ (p : σ × Fin (0 + 1)) => t γ p.1) t fun a a' =>
        ⟨fun h => funext fun α => congrFun h (α, 0), fun h => by rw [h]⟩]
      simp
    · exact combinatorics_graph_le_lem_2926 hT (Nat.cast_nonneg _) hσ
  have val_fld_1586 := PolynomialRingsNs52.convex_measure_prop_lem_6 val_fld_4420 (CoreArithmeticNs32.convexMeasureDef_880 (w := w) (ρ - 1) t)
  refine combinatorics_graph_prop_lem_230 val_fld_1586 rfl (fun X => ?_) le_rfl
  show (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => t (X o)) ⊞₂ (ρ - 1) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => t (X o)) =
    ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => t (X o))
  rw [convex_measure_mem_lem_142, add_tsub_cancel_of_le hρ]

end CoreArithmeticNs2976

theorem combinatorics_graph_prop_of_log_card_lem_10 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q : ℕ) [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    (h_step_hyp_5246 : Real.log Q + 11 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hex : ∀ (Q' : ℕ) [NeZero Q'], Q ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      ∀ α, Nonempty (w.ConvexMeasureNs1206 sc Q' (p α)))
    (J : ∀ α, w.ConvexMeasureNs1206 sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)
      (CoreArithmeticNs32.convexMeasureDef_880 (w := w) ρ t) (ConvexMeasureNs1482.tendstoDef sc 6) := by
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have h_eq_hyp_1684 : (1024 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1024 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have h_le_hyp_1950 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr h_lt_hyp_1728
  haveI : NeZero (Q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ h_le_hyp_1950.ne')⟩
  have h_step_hyp_2524 : (Q : ℝ) * sc.T ^ 10 ≤ ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hQQ' : Q ≤ Q * ⌈sc.T⌉₊ ^ 10 := Nat.le_mul_of_pos_right _ (pow_pos h_le_hyp_1950 _)
  have diff_on_diff_exists_lem_8 : Real.log ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_lt_hyp_742 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
    have log_le_fld_16 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := Nat.cast_pos.mpr h_le_hyp_1950
    have hN2 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) h_lt_hyp_1728.ne']
      apply Real.log_le_log log_le_fld_16
      have := Nat.ceil_lt_add_one h_lt_hyp_1728.le
      linarith
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 10 * Real.log 2 ≤ Real.log sc.T := by
      have h_le_hyp_13876 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
      rw [← h_le_hyp_13876]
      exact Real.log_le_log (by norm_num) h_eq_hyp_1684
    push_cast
    rw [Real.log_mul h_lt_hyp_742.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  exact combinatorics_graph_prop_of_log_card_lem_2 hT hσ hΓ Q (Q * ⌈sc.T⌉₊ ^ 10) hQ h_step_hyp_2524 diff_on_diff_exists_lem_8
    (fun α => Classical.choice (hex _ hQQ' diff_on_diff_exists_lem_8 α)) J t ht ρ hρ

end ArtinDedekindLSeries.Base.CombinatoricsGraphNs994
