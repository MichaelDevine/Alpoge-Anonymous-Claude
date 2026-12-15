module

public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588
public import Proofs.ArtinGalois.ArtinGaloisNs1888ConvexMeasure528
public import Proofs.CoreArithmetic.CoreArithmeticNs3248CoreArithmeticLt
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart7
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1442

theorem IsMvpolyPolyEqPred34 (w : Quantitative.CombinatoricsGraphNs232 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : towerBound → Γ} {T' : towerBound → Δ}
    (hT : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T')) {x y z : w.W.M.F} (hx : ConvexMeasureConeNs2 T x) (hy : ConvexMeasureConeNs2 T y) (hz : ConvexMeasureConeNs2 T' z)
    (h_step_hyp_16150 : ConvexMeasureConeNs14 x) (h_le_hyp_5110 : ConvexMeasureConeNs14 y) (h_le_hyp_13008 : ConvexMeasureConeNs14 z) (h0 : ConvexMeasureConeNs14 (0 : w.W.M.F)) :
    (x ⊞₂ z) ⊞₂ y = x ⊞₂ (y ⊞₂ z) := by
  have linear_recurrence_eq_lem_96 : ConvexMeasureConeNs2 T' (0 : w.W.M.F) := fun g _ => convex_measure_eq_zero_lem_972 g
  have e1 := (ArtinDedekindLSeries.ArtinGaloisNs1888.convex_measure_prop_lem_528 w hT hx hy hz linear_recurrence_eq_lem_96 h_step_hyp_16150 h_le_hyp_5110 h_le_hyp_13008 h0).1
  have e2 := (ArtinDedekindLSeries.ArtinGaloisNs1888.convex_measure_prop_lem_528 w hT hx hy linear_recurrence_eq_lem_96 hz h_step_hyp_16150 h_le_hyp_5110 h0 h_le_hyp_13008).1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at e1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at e2
  rw [e1, ← e2]

theorem artin_galois_prop_lem_1844 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {a : towerBound → A} {b : towerBound → B}
    {c : towerBound → C} (h : MatrixLinearNs1134 fun ω => (a ω, b ω, c ω)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 a c) := by
  let e : A × (B × C) ≃ (A × C) × B :=
    { toFun := fun x => ((x.1, x.2.2), x.2.1)
      invFun := fun y => (y.1.1, (y.2, y.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 a c) b) := h.comp (convex_measure_eq_lem_4216 e)
  exact MatrixLinearNs1134.computable_eq_lem_10 h2

theorem artin_galois_eq_lem_5896 (h : ConvexMeasureReductionNs L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ Δ : ι → Type}
    [∀ j, Fintype (Γ j)] [∀ j, Fintype (Δ j)] (Z : ∀ j, towerBound → Γ j) (Z' : ∀ j, towerBound → Δ j)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω j => Z j ω) (fun ω j => Z' j ω))) (t : ι → ℝ≥0) :
    AnalyticZeroFree.coreArithmeticDef_1216 h.W (fun j => mvpoly_poly_eq_lem_28 (Z j) (Z' j)) t = AnalyticZeroFree.coreArithmeticDef_1216 h.W Z t ⊞₂ AnalyticZeroFree.coreArithmeticDef_1216 h.W Z' t := by
  let e : ((∀ j, Γ j) × (∀ j, Δ j)) ≃ ∀ j, Γ j × Δ j :=
    { toFun := fun p j => (p.1 j, p.2 j)
      invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hP : MatrixLinearNs1134 fun ω j => mvpoly_poly_eq_lem_28 (Z j) (Z' j) ω := IsConvexMeasureExistsPred82.comp (convex_measure_eq_lem_4216 e)
  have hP' := convex_measure_iff_lem_316.1 hP
  exact AnalyticZeroFree.Field.Quantitative.artin_galois_eq_lem_10226 Z Z' hP'.2 (fun j => MatrixLinearNs1134.mvpoly_poly_val_le_lem (hP'.1 j)) t

end ArtinGaloisNs1442

namespace ArtinGaloisNs1442

theorem artin_galois_eq_lem_4652 (E : SchemesCurvesNs564 L) (F : E.ArtinGaloisNs662) :
    (artinGaloisDef_738 F ⊞₂ artinGaloisDef_930 F) ⊞₂ artinGaloisDef_552 F = (artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102) ⊞₂ artinGaloisDef_552 F := by
  have hfr := F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.X.U) := artin_galois_prop_lem_1844 hfr
  let κ : (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) → ∀ j : Fin F.S.r, convexMeasureDef_696 E.w.D (F.S.N j) :=
    fun u j => -Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (u j)
  have hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (j : Fin F.S.r) => MatrixLinearNs2588 F j ω) F.X.U) := by
    have h := h_le_hyp_10292.matrix_linear_eq_lem_2346 κ
    have e : (fun ω (j : Fin F.S.r) => MatrixLinearNs2588 F j ω) =
        fun ω => (fun j : Fin F.S.r => F.X.X' j ω) + κ (F.X.U ω) := by
      funext ω j
      simp only [MatrixLinearNs2588, κ, Pi.add_apply, sub_eq_add_neg]
    rw [e]
    exact h
  have h_card_le_hyp_42 := hZU.swap
  have hUX := h_le_hyp_10292.swap
  have val_fld_4958 : ∀ j : Fin F.S.r, MatrixLinearNs1134 fun ω => F.X.U ω j := (convex_measure_iff_lem_316.1 hUX.computable_eq_lem_10).1
  have val_fld_588 : ∀ j : Fin F.S.r, MatrixLinearNs1134 (MatrixLinearNs2588 F j) := (convex_measure_iff_lem_316.1 hZU.computable_eq_lem_10).1
  have hX1 : ∀ j : Fin F.S.r, MatrixLinearNs1134 (F.X.X' j) := (convex_measure_iff_lem_316.1 h_le_hyp_10292.computable_eq_lem_10).1
  have h_le_hyp_2026 := Ext.convex_measure_prop_lem_88 E.w.toExt
  have h0 : ConvexMeasureConeNs14 (0 : E.w.W.M.F) := by
    have h := convex_measure_eq_lem_3042 (W := E.w.W) (Loc.convex_measure_eq_lem_7476 hUX.computable_eq_lem_10.1 (Z' := fun _ : towerBound => ()) (fun _ _ _ => rfl))
    rwa [convex_measure_eq_zero_lem_312] at h
  have h_step_hyp_2094 : ConvexMeasureConeNs22 {x : E.w.W.M.F | ConvexMeasureConeNs14 x} :=
    ⟨h0, fun c x hx => h_le_hyp_2026.2.2 c x hx, fun x hx y hy => h_le_hyp_2026.2.1 x y hx hy⟩
  have h_eq_hyp_9824 := (closed_abs_eq_lem_2 (X := E.w.W.M.F) F.X.U).1
  have h_eq_hyp_9700 := (closed_abs_eq_lem_2 (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => MatrixLinearNs2588 F j ω).1
  have h_eq_hyp_1356 := (closed_abs_eq_lem_2 (X := E.w.W.M.F) fun ω (j : Fin F.S.r) => F.X.X' j ω).1
  have hfU : ConvexMeasureConeNs2 F.X.U (artinGaloisDef_552 F) := h_eq_hyp_9824.core_arithmetic_prop_lem_1546 fun j _ =>
    h_eq_hyp_9824.smul _ _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (val_fld_4958 j).1) fun ω ω' h => congrFun h j)
  have h_ne_zero_hyp_902 : ConvexMeasureConeNs14 (artinGaloisDef_552 F) := h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ => h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (val_fld_4958 j).1)
  have h_lin_indep_hyp_18 : ConvexMeasureConeNs2 (fun ω (j : Fin F.S.r) => MatrixLinearNs2588 F j ω) (artinGaloisDef_930 F) := h_eq_hyp_9700.core_arithmetic_prop_lem_1546 fun j _ =>
    h_eq_hyp_9700.smul _ _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (val_fld_588 j).1) fun ω ω' h => congrFun h j)
  have h_step_hyp_15810 : ConvexMeasureConeNs14 (artinGaloisDef_930 F) := h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ => h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (val_fld_588 j).1)
  have hfX : ConvexMeasureConeNs2 (fun ω (j : Fin F.S.r) => F.X.X' j ω) F.artinGaloisDef_1102 := h_eq_hyp_1356.core_arithmetic_prop_lem_1546 fun j _ =>
    h_eq_hyp_1356.smul _ _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (hX1 j).1) fun ω ω' h => congrFun h j)
  have h_le_hyp_11888 : ConvexMeasureConeNs14 F.artinGaloisDef_1102 := h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ => h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (hX1 j).1)
  have hm1 : 1 ≤ F.m' := le_trans F.prop_fld_1336 F.combinatorics_graph_le_lem_680
  have h_step_hyp_36928 : ∀ j, ArtinDedekindLSeries.ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j⟩
  have hfu : ConvexMeasureConeNs2 F.X.U (artinGaloisDef_738 F) := h_eq_hyp_9824.smul _ _ (h_eq_hyp_9824.core_arithmetic_prop_lem_1546 fun j _ =>
    ConvexMeasureConeNs2.mono (E.ℛ.fix (fun ω => F.X.U ω j) (h_step_hyp_36928 j) F.val_fld_1712 (val_fld_4958 j)) fun ω ω' h => congrFun h j)
  have h_eq_hyp_2426 : ConvexMeasureConeNs14 (artinGaloisDef_738 F) := h_step_hyp_2094.smul _ _ (h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ =>
    E.ℛ.coreArithmeticDef_824 (fun ω => F.X.U ω j) (h_step_hyp_36928 j) F.val_fld_1712 (val_fld_4958 j))
  have eL : (artinGaloisDef_738 F ⊞₂ artinGaloisDef_930 F) ⊞₂ artinGaloisDef_552 F = artinGaloisDef_738 F ⊞₂ (artinGaloisDef_552 F ⊞₂ artinGaloisDef_930 F) :=
    IsMvpolyPolyEqPred34 E.w h_card_le_hyp_42 hfu hfU h_lin_indep_hyp_18 h_eq_hyp_2426 h_ne_zero_hyp_902 h_step_hyp_15810 h0
  have coreArithmeticDef_1016 : (artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102) ⊞₂ artinGaloisDef_552 F = artinGaloisDef_738 F ⊞₂ (artinGaloisDef_552 F ⊞₂ F.artinGaloisDef_1102) :=
    IsMvpolyPolyEqPred34 E.w hUX hfu hfU hfX h_eq_hyp_2426 h_ne_zero_hyp_902 h_le_hyp_11888 h0
  let t : Fin F.S.r → ℝ≥0 := fun j => (F.σ j).toNNReal
  have hk : ∀ j : Fin F.S.r, IsMvpolyPolyIdealEqZeroPred12 E.w.W (mvpoly_poly_eq_lem_28 (fun ω => F.X.U ω j) (MatrixLinearNs2588 F j)) =
      IsMvpolyPolyIdealEqZeroPred12 E.w.W (mvpoly_poly_eq_lem_28 (fun ω => F.X.U ω j) (F.X.X' j)) := by
    intro j
    unfold IsMvpolyPolyIdealEqZeroPred12
    congr 2
    refine Setoid.ext fun ω ω' => ?_
    simp only [Setoid.ker_def, mvpoly_poly_eq_lem_28, Prod.mk.injEq, MatrixLinearNs2588]
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1] at h2
      exact ⟨h1, sub_left_inj.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1, h2]⟩
  have mZ := artin_galois_eq_lem_5896 E.w.toConvexMeasureReductionNs (fun j ω => F.X.U ω j) (MatrixLinearNs2588 F) h_card_le_hyp_42 t
  have mvpolyPolyProdDef_8 := artin_galois_eq_lem_5896 E.w.toConvexMeasureReductionNs (fun j ω => F.X.U ω j) (fun j : Fin F.S.r => F.X.X' j) hUX t
  have core_arithmetic_eq_lem_15772 : AnalyticZeroFree.coreArithmeticDef_1216 E.w.W (fun j => mvpoly_poly_eq_lem_28 (fun ω => F.X.U ω j) (MatrixLinearNs2588 F j)) t =
      AnalyticZeroFree.coreArithmeticDef_1216 E.w.W (fun j : Fin F.S.r => mvpoly_poly_eq_lem_28 (fun ω => F.X.U ω j) (F.X.X' j)) t := by
    unfold AnalyticZeroFree.coreArithmeticDef_1216
    congr 1
    funext j
    rw [hk j]
  have core_arithmetic_le_lem_5014 : artinGaloisDef_552 F ⊞₂ artinGaloisDef_930 F = artinGaloisDef_552 F ⊞₂ F.artinGaloisDef_1102 :=
    calc artinGaloisDef_552 F ⊞₂ artinGaloisDef_930 F = AnalyticZeroFree.coreArithmeticDef_1216 E.w.W (fun j => mvpoly_poly_eq_lem_28 (fun ω => F.X.U ω j) (MatrixLinearNs2588 F j)) t := mZ.symm
      _ = AnalyticZeroFree.coreArithmeticDef_1216 E.w.W (fun j : Fin F.S.r => mvpoly_poly_eq_lem_28 (fun ω => F.X.U ω j) (F.X.X' j)) t := core_arithmetic_eq_lem_15772
      _ = artinGaloisDef_552 F ⊞₂ F.artinGaloisDef_1102 := mvpolyPolyProdDef_8
  rw [eL, coreArithmeticDef_1016, core_arithmetic_le_lem_5014]

end ArtinGaloisNs1442

theorem artin_galois_le_of_exp_lem_2 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 ((ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F) ⊞₂ ArtinGaloisNs942.artinGaloisDef_552 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 ((ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102) ⊞₂ ArtinGaloisNs942.artinGaloisDef_552 F)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [ArtinGaloisNs1442.artin_galois_eq_lem_4652 E F]
  have hβ : 0 ≤ E.g.β := E.g.val_fld_5168.le
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hnn : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hβ (inv_nonneg.2 (pow_nonneg (by linarith) _))
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942

end
