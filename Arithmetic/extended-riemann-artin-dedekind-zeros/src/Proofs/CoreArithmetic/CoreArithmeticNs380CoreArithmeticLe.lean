module
public import Proofs.CoreArithmetic.CoreArithmeticNs3632GenCoreArithmetic936
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs866LogLeZmod

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticNs3198.CoreArithmeticNs380

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

namespace CoreArithmeticNs1342

theorem core_arithmetic_le_lem_3672 (sc : CoreArithmeticNs3364) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  linarith [(sc.computable_exists_lem_38 P hP).2]

def zmodDef_36 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) : Box (e.matrix_linear_prop_lem_860 a Q) ≃ Box (e.matrix_linear_prop_lem_860 a Q) :=
  Equiv.addRight (Pi.single (e.up π) ((c.val : ℕ) : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π))))

theorem zmod_eq_lem_912 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {Q : σ → ℕ} (a : ℕ) (π : Pl) (c : ZMod a) (x : Box (e.matrix_linear_prop_lem_860 a Q)) :
    zmodDef_36 e a π c x (e.up π) = x (e.up π) + ((c.val : ℕ) : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π))) := by
  simp [zmodDef_36]

theorem convex_measure_eq_lem_4406 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {Q : σ → ℕ} {a : ℕ} [NeZero a] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (π : Pl)
    {X : towerBound → Box (e.matrix_linear_prop_lem_860 a Q)} (hX : MatrixLinearNs1134 X) {W : towerBound → ZMod a} (h_eq_hyp_8822 : Indep W X) :
    MatrixLinearNs1134 (fun o => zmodDef_36 e a π (W o) (X o) (e.up π)) ∧
      Indep (fun o => zmodDef_36 e a π (W o) (X o) (e.up π)) W := by
  have h := Indep.wittSubspaceDef_454 hX h_eq_hyp_8822.symm (zmodDef_36 e a π)
  exact ⟨(convex_measure_iff_lem_316.1 h.1).1 (e.up π), h.2.mono (fun ω ω' hω => congrFun hω (e.up π)) (fun _ _ hω => hω)⟩

theorem core_arithmetic_eq_of_zmod_lem_72 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [NeZero a] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)]
    (π : Pl) {X : towerBound → Box (e.matrix_linear_prop_lem_860 a Q)} (hX : MatrixLinearNs1134 X) {W : towerBound → ZMod a} (hW : MatrixLinearNs1134 W) (h_eq_hyp_8822 : Indep W X) :
    Indep (fun o => zmodDef_36 e a π (W o) (X o) (e.up π)) (fun o => zmodDef_90 e a π (X o)) := by
  classical
  have hqa : e.matrix_linear_prop_lem_860 a Q (e.up π) = a * Q (e.up π) := by simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.up]
  have hdvd : a ∣ e.matrix_linear_prop_lem_860 a Q (e.up π) := ⟨Q (e.up π), hqa⟩
  have coeff_ne_zero_of_val_lem : e.lo π ≠ e.up π := fun h => by
    have h' := e.injective h
    simp at h'
  let f : Box (e.matrix_linear_prop_lem_860 a Q) × ZMod a →
      ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.matrix_linear_prop_lem_860 a Q β))) :=
    fun p => (zmodDef_36 e a π p.2 p.1 (e.up π), (((p.1 (e.up π)).val : ℕ) : ZMod a), fun β => p.1 β)
  have hinj : Function.Injective f := by
    rintro ⟨x, c⟩ ⟨x', c'⟩ h
    simp only [f, zmod_eq_lem_912, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hc : c = c' := by
      have h4 := congrArg (ZMod.castHom hdvd (ZMod a)) h1
      simp only [map_add, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_zmod_val] at h4
      rw [h2] at h4
      exact add_left_cancel h4
    subst hc
    have hx : x (e.up π) = x' (e.up π) := add_right_cancel h1
    refine Prod.ext (funext fun β => ?_) rfl
    by_cases hβ : β = e.up π
    · subst hβ; exact hx
    · exact congrFun h3 ⟨β, hβ⟩
  have hcard : Fintype.card (Box (e.matrix_linear_prop_lem_860 a Q) × ZMod a) = Fintype.card
      (ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π)) × (ZMod a × ((β : {β // β ≠ e.up π}) → ZMod (e.matrix_linear_prop_lem_860 a Q β)))) := by
    simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (e.up π)]
    ring
  let Ψ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)
  have h_step_hyp_18170 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X W) := convex_measure_iff_lem_102.2 ⟨hX, hW, h_eq_hyp_8822.symm⟩
  have hΨ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => zmodDef_36 e a π (W o) (X o) (e.up π))
      (mvpoly_poly_eq_lem_28 (fun o => (((X o (e.up π)).val : ℕ) : ZMod a)) (fun o (β : {β // β ≠ e.up π}) => X o β))) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_18170 Ψ
  refine (convex_measure_iff_lem_102.1 hΨ).2.2.mono (fun _ _ h => h) ?_
  intro ω ω' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hlo := congrFun h2 ⟨e.lo π, coeff_ne_zero_of_val_lem⟩
  have absDef_164 : (X ω (e.up π)).val % a = (X ω' (e.up π)).val % a := by
    have := congrArg ZMod.val h1
    simpa only [ZMod.val_natCast] using this
  simp only [zmodDef_90, CombinatoricsGraphPairNs.convexMeasureDef_160]
  rw [hlo, absDef_164]

end CoreArithmeticNs1342

theorem core_arithmetic_prop_of_log_lem_26 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (matrix_linear_eq_lem_2406 : a ≤ 2) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hlo : 3 ≤ sc.lo)
    (h_step_hyp_30378 : ∀ π, sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α))
    (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π))) (X : towerBound → Box (e.matrix_linear_prop_lem_860 a Q)) (hX : MatrixLinearNs1134 X) (π : Pl) :
    -(50 * sc.e * norm_integral_eq_of_measurable_lem ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o)))) ≤
      tensorLiouvilleDef_126 ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π)))
        ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) := by
  classical
  haveI : NeZero a := ⟨by have := h_le_hyp_7376.1; omega⟩
  have h_card_eq_hyp_30 : ∀ α, MatrixLinearNs1134 fun o => X o α := (convex_measure_iff_lem_316.1 hX).1
  have hqa : e.matrix_linear_prop_lem_860 a Q (e.up π) = a * Q (e.up π) := by simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860, CombinatoricsGraphPairNs.up]
  obtain ⟨W, h_le_hyp_8298, h_eq_hyp_8822⟩ := PlacedTensorLiouville.MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod a) hX.1
  have h_step_hyp_50406 : Loc W := h_le_hyp_8298.1
  obtain ⟨h_step_hyp_30504, h_step_hyp_16174⟩ := CoreArithmeticNs1342.convex_measure_eq_lem_4406 π hX h_eq_hyp_8822
  have h_eq_hyp_3586 := CoreArithmeticNs1342.core_arithmetic_eq_of_zmod_lem_72 π hX h_le_hyp_8298 h_eq_hyp_8822
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : MatrixLinearNs1134 fun o => zmodDef_90 e a π (X o) := convex_measure_eq_lem_5558 (core_arithmetic_prop_lem_2238 e h_le_hyp_7376 π) X hX
  have h_le_hyp_13994 : IsConvexMeasureEqPred184 (fun o => X o (e.up π)) X := fun ω ω' h => congrArg (fun x => x (e.up π)) h
  have h_step_hyp_46694 : IsConvexMeasureEqPred184 (fun o => zmodDef_90 e a π (X o)) X := fun ω ω' h => congrArg (fun x => zmodDef_90 e a π x) h
  have h_step_hyp_11858 : ConvexMeasureConeNs2 X ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π))) :=
    ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ (h_card_eq_hyp_30 _)).mono h_le_hyp_13994
  have h_step_hyp_40802 : ConvexMeasureConeNs2 (fun o => zmodDef_90 e a π (X o)) ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) :=
    (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_step_hyp_39060 : ConvexMeasureConeNs2 (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π))
      ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π))) :=
    (J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ h_step_hyp_30504
  have h_step_hyp_12188 : ConvexMeasureConeNs14 ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π))) :=
    convex_measure_mem_lem_406 w.A.prod ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ h_step_hyp_30504)
  have h_eq_hyp_7876 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W) := convex_measure_eq_lem_3042 h_step_hyp_50406
  have h_step_hyp_12098 : ConvexMeasureConeNs2 W (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W) := convex_measure_eq_lem_6708 h_step_hyp_50406
  have h_eq_hyp_7806 := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h_eq_hyp_8822 h_eq_hyp_7876 h_step_hyp_12098 h_step_hyp_11858 (h_step_hyp_40802.mono h_step_hyp_46694)
  have h_step_hyp_61934 : tensorLiouvilleDef_126 ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π)))
      ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) = 0 := by
    have := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h_eq_hyp_3586 h_step_hyp_12188 h_step_hyp_39060 (PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _) h_step_hyp_40802
    simpa only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] using this
  have h_step_hyp_29274 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W) ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) = 0 := by
    have := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 (h_eq_hyp_8822.mono (fun _ _ h => h) h_step_hyp_46694) h_eq_hyp_7876 h_step_hyp_12098 (PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _) h_step_hyp_40802
    simpa only [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] using this
  have h_eq_hyp_9580 := convex_measure_le_lem_3684 ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o)))
    ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π)))
    (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)
  rw [convex_measure_eq_lem_500 _ ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y _), convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W), h_step_hyp_61934, h_step_hyp_29274,
    convex_measure_eq_lem_500] at h_eq_hyp_9580
  have hpr : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
      ((1 : ℕ) : ℤ) * core_arithmetic_iff_lem_206 (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π)) o) ≤ sc.τ / 4 := by
    have hsub : ∀ o, core_arithmetic_iff_lem_206 (fun o => X o (e.up π)) o ≠ (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (W o) +
        ((1 : ℕ) : ℤ) * core_arithmetic_iff_lem_206 (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π)) o →
        X o (e.up π) = (((e.matrix_linear_prop_lem_860 a Q (e.up π) - 1 : ℕ)) : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π))) := by
      intro o ho
      by_contra coeff_ne_zero_of_val_lem
      apply ho
      have core_arithmetic_eq_lem_15176 := ZMod.val_lt (X o (e.up π))
      have hv' : (X o (e.up π)).val ≠ e.matrix_linear_prop_lem_860 a Q (e.up π) - 1 := fun h => coeff_ne_zero_of_val_lem (by rw [← h, ZMod.natCast_zmod_val])
      have hw := ZMod.val_lt (W o)
      have h_le_hyp_7122 : a ≤ e.matrix_linear_prop_lem_860 a Q (e.up π) := by
        rw [hqa]; exact Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero (NeZero.ne _))
      have hwv : (((W o).val : ℕ) : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π))).val = (W o).val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt : (X o (e.up π)).val + (W o).val < e.matrix_linear_prop_lem_860 a Q (e.up π) := by omega
      have h_eq_hyp_9338 : (CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π)).val = (X o (e.up π)).val + (W o).val := by
        rw [CoreArithmeticNs1342.zmod_eq_lem_912, ZMod.val_add, hwv, Nat.mod_eq_of_lt hlt]
      simp only [core_arithmetic_iff_lem_206, h_eq_hyp_9338]
      push_cast
      ring
    calc _ ≤ card_abs_prod_le_lem (fun o => X o (e.up π) = (((e.matrix_linear_prop_lem_860 a Q (e.up π) - 1 : ℕ)) : ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π)))) :=
          ConvexMeasureNs72.convex_measure_iff_lem_124 hsub
      _ = 1 / Fintype.card (ZMod (e.matrix_linear_prop_lem_860 a Q (e.up π))) := (h_card_eq_hyp_30 _).2 _
      _ ≤ sc.τ / 4 := by
        rw [ZMod.card]
        have polynomial_rings_eq_lem_1442 : (0 : ℝ) < e.matrix_linear_prop_lem_860 a Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
        have h_eq_hyp_4374 := (J' (e.up π)).hat
        have h_le_hyp_11368 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (CoreArithmeticNs1342.core_arithmetic_le_lem_3672 sc)
        rw [div_le_div_iff₀ polynomial_rings_eq_lem_1442 (by norm_num)]
        linarith
  have hcard : (Fintype.card (ZMod a) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have ha : (a : ℝ) ≤ 2 := by exact_mod_cast matrix_linear_eq_lem_2406
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
    linarith [Real.add_one_le_exp sc.T]
  have hd := PolynomialRingsNs50.convex_measure_prop_of_exp_coprime_lem w (J' (e.up π)) (J' (e.up π)) le_rfl
    (fun P _ => Nat.coprime_one_left P) h_step_hyp_50406 hcard h_step_hyp_30504 h_step_hyp_16174 (fun c : ZMod a => -((c.val : ℕ) : ℤ)) (h_card_eq_hyp_30 _) hpr
  have hA : 0 ≤ tensorLiouvilleDef_126 (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π))) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)) ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) := by linarith [h_eq_hyp_9580]
  have hB : tensorLiouvilleDef_126 (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π))) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)) ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) - tensorLiouvilleDef_126 ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π))) ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) ≤
      dist (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π))) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)) (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π))) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)) * norm_integral_eq_of_measurable_lem ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) := by
    have h5 : tensorLiouvilleDef_126 (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π))) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)) ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) = tensorLiouvilleDef_126 ((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π))) ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) := by
      rw [convex_measure_eq_lem_5090]; exact h_eq_hyp_7806
    have hq := convex_measure_le_lem_486 (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π))) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)) (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π))) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)) ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) 0
    rw [convex_measure_eq_zero_lem_128, convex_measure_eq_zero_lem_128, h5] at hq
    have h_step_hyp_16176 : dist ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) 0 = norm_integral_eq_of_measurable_lem ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) := rfl
    rw [h_step_hyp_16176] at hq
    linarith
  have hC : dist (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => CoreArithmeticNs1342.zmodDef_36 e a π (W o) (X o) (e.up π))) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)) (((J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => X o (e.up π))) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W)) * norm_integral_eq_of_measurable_lem ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) ≤ 50 * sc.e * norm_integral_eq_of_measurable_lem ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e a π (X o))) := by
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_right hd (convex_measure_eq_zero_lem_728 _)
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632.CoreArithmeticNs3198.CoreArithmeticNs380
