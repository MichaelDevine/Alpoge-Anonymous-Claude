module

public import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem convex_measure_exists_lem_304 {a c : (towerBound → Γ) → W.M.F} (ha : ConvexMeasureStruct116 a) (hc : ConvexMeasureStruct116 c) (flat : Le c c)
    (compl : ∀ E, MatrixLinearNs1134 E → a E ⊞₂ c E = IsMvpolyPolyIdealEqZeroPred12 W E) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, ConvexMeasureConeNs2 E v → CoreArithmeticNs3666.ConvexMeasureNs1122 (a E') a' v) ∧
      (∀ x, ConvexMeasureConeNs2 E' x → ConvexMeasureConeNs14 x → tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W E') ≤ tensorLiouvilleDef_126 x (a E') + tensorLiouvilleDef_126 x (c E') → CoreArithmeticNs3666.ConvexMeasureNs1122 (a E') a' x) ∧
      ∀ b, ConvexMeasureConeNs2 (fun ω => E ω + E' ω) b → ConvexMeasureConeNs14 b →
        tensorLiouvilleDef_126 b (IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) ≤ tensorLiouvilleDef_126 b (c fun ω => E ω + E' ω) → CoreArithmeticNs3666.ConvexMeasureNs1122 (a E') a' b := by
  obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 IsConvexMeasureExistsPred82.symm
  have u₁ := convex_measure_eq_lem_6298 hE
  have tensorLiouvilleDef_56 := convex_measure_eq_lem_7358 hE
  have ind := convex_measure_eq_lem_6820 hE
  have h_eq_hyp_4506 := convex_measure_eq_lem_6820 (convex_measure_eq_lem_792 hE)
  have ind₂ := convex_measure_eq_lem_6820 (convex_measure_eq_lem_2390 hE)
  have u₃ := convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 hE)
  have h_le_hyp_1852 : ∀ v : W.M.F, ConvexMeasureConeNs2 E v → B.ArtinGaloisNs2186 v := fun v core_arithmetic_eq_lem_15176 =>
    (core_arithmetic_eq_lem_15176.mono (Z' := mvpoly_poly_eq_lem_28 E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have h_eq_hyp_4378 : ∀ v : W.M.F, ConvexMeasureConeNs2 E' v → B.ArtinGaloisNs2186 v := fun v core_arithmetic_eq_lem_15176 =>
    (core_arithmetic_eq_lem_15176.mono (Z' := mvpoly_poly_eq_lem_28 E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have h_eq_hyp_8738 : ∀ v : W.M.F, ConvexMeasureConeNs2 (fun ω => E ω + E' ω) v → B.ArtinGaloisNs2186 v := fun v core_arithmetic_eq_lem_15176 =>
    (core_arithmetic_eq_lem_15176.mono (Z' := mvpoly_poly_eq_lem_28 E E') fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e).on hB.ge
  have F₁ := convex_measure_eq_lem_6708 (W := W) u₁.1
  have F₂ := convex_measure_eq_lem_6708 (W := W) tensorLiouvilleDef_56.1
  have top : B.top W = IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W E' := hB.top.trans (convex_measure_eq_zero_lem_1022 ind).1
  have sum : a E' ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ c E') = B.top W := by
    rw [convex_measure_eq_lem_5090 (a E'), ← (convex_measure_eq_lem_3186 ind (convex_measure_eq_lem_3042 u₁.1) F₁ (hc.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56) (ha.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56)).2,
      convex_measure_eq_lem_5090 (c E'), compl E' tensorLiouvilleDef_56, top]
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038⟩ := val_mem_lem ⟨ha.coreArithmeticDef_824 _ tensorLiouvilleDef_56, h_eq_hyp_4378 _ (ha.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56)⟩
    ⟨(convex_measure_eq_lem_350 ind (convex_measure_eq_lem_3042 u₁.1) F₁ (hc.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56)).2 (hc.coreArithmeticDef_824 _ tensorLiouvilleDef_56),
      (closed_abs_eq_lem_8 B).1.box _ (h_le_hyp_1852 _ F₁) _ (h_eq_hyp_4378 _ (hc.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56))⟩ sum
  have par : ∀ u, B.ArtinGaloisNs2186 u → tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W E') ≤ tensorLiouvilleDef_126 u (a E') + tensorLiouvilleDef_126 u (IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ c E') →
      CoreArithmeticNs3666.ConvexMeasureNs1122 (a E') ((IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ c E') ⊞₂ B.mvpoly_poly_eq_lem_14 W) u := fun u hu h =>
    (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 u).1 ((polynomial_rings_prop_lem_2038 u hu).2 (top ▸ h))
  refine ⟨_, matrix_linear_eq_lem_3368, fun v core_arithmetic_eq_lem_15176 => par v (h_le_hyp_1852 v core_arithmetic_eq_lem_15176) ?_, fun x hx hN h => par x (h_eq_hyp_4378 x hx) ?_,
    fun b hb hN h => par b (h_eq_hyp_8738 b hb) ?_⟩
  · rw [convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W E), convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 W E), convex_measure_eq_lem_500 v, convex_measure_eq_lem_500 v, convex_measure_eq_lem_500 v,
      convex_measure_eq_lem_2544 ind.symm (convex_measure_eq_lem_3042 tensorLiouvilleDef_56.1) F₂ F₁ core_arithmetic_eq_lem_15176, convex_measure_eq_lem_2544 ind.symm (hc.coreArithmeticDef_824 _ tensorLiouvilleDef_56) (hc.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56) F₁ core_arithmetic_eq_lem_15176,
      convex_measure_eq_zero_lem_192 ind.symm (ha.coreArithmeticDef_824 _ tensorLiouvilleDef_56) (ha.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56) core_arithmetic_eq_lem_15176, zero_add]
  · rwa [convex_measure_eq_lem_500 x (_ ⊞₂ _), convex_measure_eq_lem_500 x (_ ⊞₂ _), convex_measure_eq_lem_2544 ind (convex_measure_eq_lem_3042 u₁.1) F₁ F₂ hx,
      convex_measure_eq_lem_2544 ind (convex_measure_eq_lem_3042 u₁.1) F₁ (hc.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56) hx, convex_measure_eq_lem_500 _ x, convex_measure_eq_lem_500 _ x]
  · have IsMvpolyPolyEqPred34 : IsMvpolyPolyIdealEqZeroPred12 W E ⊞₂ c E' = ((c fun ω => E ω + E' ω) ⊞₂ c E') ⊞₂ a E := by
      rw [flat E E' hE, ← compl E u₁, convex_measure_eq_lem_5090 (a E), convex_measure_eq_lem_5090 _ (c E'), convex_measure_eq_lem_5090 _ (c E'),
        (convex_measure_eq_lem_3186 ind.symm (hc.coreArithmeticDef_824 _ tensorLiouvilleDef_56) (hc.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56) (hc.eqv.polynomial_rings_exists_lem u₁) (ha.eqv.polynomial_rings_exists_lem u₁)).2]
    have h₁ := convex_measure_le_lem_3684 b ((c fun ω => E ω + E' ω) ⊞₂ c E') (a E)
    have h₂ := convex_measure_le_lem_3684 b (c fun ω => E ω + E' ω) (c E')
    rw [convex_measure_eq_zero_lem_192 h_eq_hyp_4506.symm hN hb (ha.eqv.polynomial_rings_exists_lem u₁)] at h₁
    rw [convex_measure_eq_zero_lem_192 ind₂.symm hN hb (hc.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56)] at h₂
    rw [← convex_measure_eq_lem_2336 E E' hE, convex_measure_eq_lem_5090, convex_measure_eq_lem_500, convex_measure_eq_lem_2544 ind₂ (convex_measure_eq_lem_3042 tensorLiouvilleDef_56.1) F₂ (convex_measure_eq_lem_6708 u₃.1) hb, convex_measure_eq_lem_500, IsMvpolyPolyEqPred34,
      convex_measure_eq_zero_lem_192 ind₂.symm hN hb (ha.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56)]
    linarith

theorem convex_measure_prop_lem_846 {a c x b : (towerBound → Γ) → W.M.F} (ha : ConvexMeasureStruct116 a) (hc : ConvexMeasureStruct116 c) (hx : ConvexMeasureStruct116 x) (hb : ConvexMeasureStruct116 b)
    (hxb : ConvexMeasureStruct116 fun E => x E ⊞₂ b E) (flat : Le c c) (h_step_hyp_58312 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, MatrixLinearNs1134 E → x (fun ω => -E ω) = x E) (compl : ∀ E, MatrixLinearNs1134 E → a E ⊞₂ c E = IsMvpolyPolyIdealEqZeroPred12 W E)
    (add : ∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (x E) (IsMvpolyPolyIdealEqZeroPred12 W E) ≤ tensorLiouvilleDef_126 (x E) (a E) + tensorLiouvilleDef_126 (x E) (c E))
    (lin_indep_submodule_disjoint_exists_lem : ∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (b E) (IsMvpolyPolyIdealEqZeroPred12 W E) ≤ tensorLiouvilleDef_126 (b E) (c E)) (ϱ : ℝ≥0) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    absDef_484 E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', matrix_linear_eq_lem_3368, h_step_hyp_56030, h_step_hyp_14686, h_step_hyp_26272⟩ := convex_measure_exists_lem_304 ha hc flat compl hE
  have u₁ := convex_measure_eq_lem_6298 hE
  have tensorLiouvilleDef_56 := convex_measure_eq_lem_7358 hE
  have h_eq_hyp_4506 := convex_measure_eq_lem_6820 (convex_measure_eq_lem_792 hE)
  have ind₂ := convex_measure_eq_lem_6820 (convex_measure_eq_lem_2390 hE)
  have u₃ := convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 hE)
  set S : towerBound → Γ := fun ω => E ω + E' ω with hS
  have val_iff_lem_26 := (closed_abs_eq_lem_2 (X := W.M.F) E').1.smul ϱ _ (ha.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56)
  have split : (x E' ⊞₂ ϱ • a E') ⊞₂ (x S ⊞₂ b S) = (x E' ⊞₂ (x S ⊞₂ b S)) ⊞₂ ϱ • a E' := by
    rw [convex_measure_eq_lem_5090, (convex_measure_eq_lem_3186 ind₂.symm (hxb.coreArithmeticDef_824 _ u₃) (hxb.eqv.polynomial_rings_exists_lem u₃) (hx.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56) val_iff_lem_26).2, convex_measure_eq_lem_5090 _ (x E')]
  have abs_le_lem_984 : CoreArithmeticNs3666.ConvexMeasureNs1122 (a E') a' (x E' ⊞₂ (x S ⊞₂ b S)) := by
    rw [(convex_measure_eq_lem_3186 ind₂ (hx.coreArithmeticDef_824 _ tensorLiouvilleDef_56) (hx.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56) (hx.eqv.polynomial_rings_exists_lem u₃) (hb.eqv.polynomial_rings_exists_lem u₃)).2, convex_measure_eq_lem_5090 (x E'),
      h_step_hyp_58312 E E' hE]
    exact CoreArithmeticNs3666.ConvexMeasureNs1122.box matrix_linear_eq_lem_3368
      (CoreArithmeticNs3666.ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 (h_step_hyp_56030 _ (hx.eqv.polynomial_rings_exists_lem u₁)) (h_step_hyp_14686 _ (hx.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56) (hx.coreArithmeticDef_824 _ tensorLiouvilleDef_56) (add _ tensorLiouvilleDef_56)))
      (h_step_hyp_26272 _ (hb.eqv.polynomial_rings_exists_lem u₃) (hb.coreArithmeticDef_824 _ u₃) (lin_indep_submodule_disjoint_exists_lem _ u₃))
  have shift : x E' ⊞₂ (x S ⊞₂ b S) = x E ⊞₂ (x S ⊞₂ b S) := by
    have := le (fun ω => -E ω) S (convex_measure_eq_lem_4042 (convex_measure_eq_lem_792 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := closed_abs_eq_lem_2 (X := W.M.F) E
  rw [absDef_484, convex_measure_eq_of_closed_lem_2 cone.1 cone.2 (z' := x E) fun v core_arithmetic_eq_lem_15176 => ?_]
  · exact convex_measure_mem_lem_500 (cone.1.convex_measure_eq_of_closed_lem cone.2) (hx.eqv.polynomial_rings_exists_lem u₁)
  · rw [split, convex_measure_eq_lem_500, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 matrix_linear_eq_lem_3368 ϱ) (abs_le_lem_984.abs_eq_lem_10 ϱ) ((h_step_hyp_56030 v core_arithmetic_eq_lem_15176).abs_eq_lem_10 ϱ), shift,
      convex_measure_eq_lem_500 v, convex_measure_eq_lem_500 v, convex_measure_eq_zero_lem_192 (convex_measure_eq_lem_6820 hE).symm ((ha.coreArithmeticDef_824 _ tensorLiouvilleDef_56).smul ϱ) val_iff_lem_26 core_arithmetic_eq_lem_15176, add_zero, convex_measure_eq_lem_5090,
      convex_measure_eq_lem_2544 h_eq_hyp_4506.symm (hxb.coreArithmeticDef_824 _ u₃) (hxb.eqv.polynomial_rings_exists_lem u₃) (hx.eqv.polynomial_rings_exists_lem u₁) core_arithmetic_eq_lem_15176]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
