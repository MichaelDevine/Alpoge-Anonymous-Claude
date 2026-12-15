module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs104ConeConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (Is MatrixLinearNs2764 top)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is (top)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (IsTensorLiouvilleLtPred on)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Indep (symm)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_prop_lem_594 convex_measure_eq_lem_6892 disjoint_eq_zero_lem_6 propIndicator convex_measure_eq_of_closed_lem_2)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (core_arithmetic_ne_zero_lem_424)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem convex_measure_eq_lem_7554 {Δ Θ : Type} {Z : towerBound → Δ} {Z' : towerBound → Θ} (h : Indep Z Z') {y : W.M.F}
    (hy : ConvexMeasureConeNs2 Z y) :
    tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 Z Z')) = tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 W Z) := by
  rw [(convex_measure_eq_zero_lem_1022 h).1, CoreArithmeticNs3666.convex_measure_eq_lem_5090, CoreArithmeticNs3666.convex_measure_eq_lem_500,
    convex_measure_eq_lem_2544 h.symm (convex_measure_eq_lem_3042 h.2.1) (convex_measure_eq_lem_6708 h.2.1) (convex_measure_eq_lem_6708 h.1) hy, CoreArithmeticNs3666.convex_measure_eq_lem_500]

theorem convex_measure_exists_lem_304 {a c : (towerBound → Γ) → W.M.F} (ha : ConvexMeasureStruct116 a) (hc : ConvexMeasureStruct116 c) (flat : Le c c)
    (compl : ∀ E, MatrixLinearNs1134 E → a E ⊞₂ c E = IsMvpolyPolyIdealEqZeroPred12 W E) {E E' : towerBound → Γ} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, ConvexMeasureConeNs2 E v → CoreArithmeticNs3666.ConvexMeasureNs1122 (a E') a' v) ∧
      (∀ x, ConvexMeasureConeNs2 E' x → ConvexMeasureConeNs14 x → tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 W E') ≤ tensorLiouvilleDef_126 x (a E') + tensorLiouvilleDef_126 x (c E') → CoreArithmeticNs3666.ConvexMeasureNs1122 (a E') a' x) ∧
      ∀ b, ConvexMeasureConeNs2 (fun ω => E ω + E' ω) b → ConvexMeasureConeNs14 b →
        tensorLiouvilleDef_126 b (IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω) ≤ tensorLiouvilleDef_126 b (c fun ω => E ω + E' ω) → CoreArithmeticNs3666.ConvexMeasureNs1122 (a E') a' b := by
  have u1 := convex_measure_eq_lem_6298 hE
  have core_arithmetic_eq_lem_20322 := convex_measure_eq_lem_7358 hE
  have ind := convex_measure_eq_lem_6820 hE
  have IsArtinGaloisLtPred18 := (convex_measure_eq_lem_6820 (convex_measure_eq_lem_2390 hE)).symm
  have h_eq_hyp_9420 := convex_measure_eq_lem_6820 (convex_measure_eq_lem_792 hE)
  obtain ⟨B, hB, -⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hE (Z := fun _ : towerBound => ()) (by
    obtain ⟨I, hI⟩ := hE.1
    exact convex_measure_prop_of_disjoint_lem_2 (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  obtain ⟨B₁, hB₁, h_step_hyp_58382⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 u1 ind
  obtain ⟨B₂, hB₂, h_step_hyp_18842⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 core_arithmetic_eq_lem_20322 (Indep.symm ind)
  obtain ⟨B₃, h_not_hyp_12, h_step_hyp_35302⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 core_arithmetic_eq_lem_20322 (Indep.symm IsArtinGaloisLtPred18)
  obtain ⟨B₄, h_step_hyp_41802, h_step_hyp_36142⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 u1 h_eq_hyp_9420
  have IsArtinGaloisExistsPred252 := convex_measure_eq_lem_6708 (W := W) u1.1
  have h_step_hyp_52440 := convex_measure_eq_lem_3042 (W := W) u1.1
  have h_step_hyp_32254 : ∀ {y : W.M.F} {Δ : Type} {Z : towerBound → Δ}, ConvexMeasureConeNs2 Z y → IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 E E') → B.ArtinGaloisNs2186 y :=
    fun hy IsConvexMeasureExistsPred82 => ConvexMeasureConeNs2.on (ConvexMeasureConeNs2.mono hy IsConvexMeasureExistsPred82) hB.ge
  have fst : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 E E') := fun _ _ => congrArg Prod.fst
  have snd : IsConvexMeasureEqPred184 E' (mvpoly_poly_eq_lem_28 E E') := fun _ _ => congrArg Prod.snd
  have zero : ∀ {B' : WittSubspaceNs122} {Δ : Type} {Z : towerBound → Δ} {x y : W.M.F}, B'.Is Z → ConvexMeasureConeNs14 x → ConvexMeasureConeNs2 Z x →
      WittSubspaceNs122.MatrixLinearNs2764 W B' y → CoreArithmeticNs3666.tensorLiouvilleDef_126 y x = 0 := fun IsConvexMeasureExistsPred82 hx fx hy =>
    (CoreArithmeticNs3666.convex_measure_eq_lem_500 _ _).trans (disjoint_eq_zero_lem_6 hx (ConvexMeasureConeNs2.on fx IsConvexMeasureExistsPred82.ge) hy)
  set wittSubspaceDef_1026 := CoreArithmeticNs3666.box (IsMvpolyPolyIdealEqZeroPred12 W E) (c E') with hxc
  have top : CoreArithmeticNs3666.box (a E') wittSubspaceDef_1026 = WittSubspaceNs122.top W B := by
    have h₁ := (convex_measure_eq_lem_6892 h_step_hyp_52440 (ConvexMeasureConeNs2.on IsArtinGaloisExistsPred252 hB₁.ge)
      (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (hc.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) h_step_hyp_58382) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (ha.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) h_step_hyp_58382)).2
    rw [WittSubspaceNs122.Is.top hB, (convex_measure_eq_zero_lem_1022 ind).1, ← compl E' core_arithmetic_eq_lem_20322, hxc,
      CoreArithmeticNs3666.convex_measure_eq_lem_5090, ← h₁, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (c E')]
  have cm := val_mem_lem ⟨ha.coreArithmeticDef_824 E' core_arithmetic_eq_lem_20322, h_step_hyp_32254 (ha.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) snd⟩
    ⟨convex_measure_prop_lem_594 h_step_hyp_52440 (ConvexMeasureConeNs2.on IsArtinGaloisExistsPred252 hB₁.ge) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (hc.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) h_step_hyp_58382)
      (hc.coreArithmeticDef_824 E' core_arithmetic_eq_lem_20322), (closed_abs_eq_lem_8 B).1.box _ (h_step_hyp_32254 IsArtinGaloisExistsPred252 fst) _ (h_step_hyp_32254 (hc.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) snd)⟩ top
  refine ⟨_, cm.1, fun v core_arithmetic_eq_lem_15176 => ?_, fun x hx IsCombinatoricsGraphLePred60 hle => ?_, fun b hb nb hle => ?_⟩
  · rw [← cm.1.convex_measure_iff_lem_44, cm.2.2.2 v (h_step_hyp_32254 core_arithmetic_eq_lem_15176 fst), WittSubspaceNs122.Is.top hB, convex_measure_eq_lem_7554 ind core_arithmetic_eq_lem_15176]
    linarith [zero hB₂ (ha.coreArithmeticDef_824 E' core_arithmetic_eq_lem_20322) (ha.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred core_arithmetic_eq_lem_15176 h_step_hyp_18842),
      zero hB₂ (hc.coreArithmeticDef_824 E' core_arithmetic_eq_lem_20322) (hc.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred core_arithmetic_eq_lem_15176 h_step_hyp_18842), CoreArithmeticNs3666.convex_measure_le_lem_3684 v (IsMvpolyPolyIdealEqZeroPred12 W E) (c E')]
  · rw [← cm.1.convex_measure_iff_lem_44, cm.2.2.2 x (h_step_hyp_32254 hx snd), WittSubspaceNs122.Is.top hB,
      convex_measure_eq_lem_5488 (Z' := mvpoly_poly_eq_lem_28 E' E) (fun _ _ e => by simp_all) (fun _ _ e => by simp_all),
      convex_measure_eq_lem_7554 ind.symm hx]
    linarith [zero hB₁ h_step_hyp_52440 IsArtinGaloisExistsPred252 (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hx h_step_hyp_58382), CoreArithmeticNs3666.convex_measure_le_lem_3684 x (IsMvpolyPolyIdealEqZeroPred12 W E) (c E')]
  · have hu := h_step_hyp_32254 hb fun _ _ => congrArg fun z : Γ × Γ => z.1 + z.2
    have assoc := (convex_measure_eq_lem_6892 (hc.coreArithmeticDef_824 E' core_arithmetic_eq_lem_20322) (ConvexMeasureConeNs2.on (hc.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) hB₂.ge)
      (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (hc.eqv.polynomial_rings_exists_lem u1) h_step_hyp_18842) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (ha.eqv.polynomial_rings_exists_lem u1) h_step_hyp_18842)).2
    have split : wittSubspaceDef_1026 = CoreArithmeticNs3666.box (a E) (CoreArithmeticNs3666.box (c fun ω => E ω + E' ω) (c E')) := by
      rw [flat E E' hE, hxc, ← compl E u1, CoreArithmeticNs3666.convex_measure_eq_lem_5090 (a E),
        CoreArithmeticNs3666.convex_measure_eq_lem_5090 (CoreArithmeticNs3666.box (c E) (a E)), CoreArithmeticNs3666.convex_measure_eq_lem_5090 (a E), CoreArithmeticNs3666.convex_measure_eq_lem_5090 (c E) (c E'),
        assoc]
    rw [← cm.1.convex_measure_iff_lem_44, cm.2.2.2 b hu, WittSubspaceNs122.Is.top hB,
      convex_measure_eq_lem_5488 (Z' := mvpoly_poly_eq_lem_28 (fun ω => E ω + E' ω) E')
        (fun _ _ e => by
          simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
          exact ⟨by rw [e.2] at e; exact add_right_cancel e.1, e.2⟩)
        (fun _ _ e => by simp_all [mvpoly_poly_eq_lem_28]),
      convex_measure_eq_lem_7554 IsArtinGaloisLtPred18 hb, ← hxc, split]
    linarith [zero h_not_hyp_12 (ha.coreArithmeticDef_824 E' core_arithmetic_eq_lem_20322) (ha.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hb h_step_hyp_35302),
      zero h_not_hyp_12 (hc.coreArithmeticDef_824 E' core_arithmetic_eq_lem_20322) (hc.eqv.polynomial_rings_exists_lem core_arithmetic_eq_lem_20322) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hb h_step_hyp_35302),
      zero h_step_hyp_41802 (ha.coreArithmeticDef_824 E u1) (ha.eqv.polynomial_rings_exists_lem u1) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hb h_step_hyp_36142),
      CoreArithmeticNs3666.convex_measure_le_lem_3684 b (a E) (CoreArithmeticNs3666.box (c fun ω => E ω + E' ω) (c E')),
      CoreArithmeticNs3666.convex_measure_le_lem_3684 b (c fun ω => E ω + E' ω) (c E')]

theorem convex_measure_prop_lem_846 {a c x b : (towerBound → Γ) → W.M.F} (ha : ConvexMeasureStruct116 a) (hc : ConvexMeasureStruct116 c) (hx : ConvexMeasureStruct116 x) (hb : ConvexMeasureStruct116 b)
    (hxb : ConvexMeasureStruct116 fun E => x E ⊞₂ b E) (flat : Le c c) (h_step_hyp_58312 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, MatrixLinearNs1134 E → x (fun ω => -E ω) = x E) (compl : ∀ E, MatrixLinearNs1134 E → a E ⊞₂ c E = IsMvpolyPolyIdealEqZeroPred12 W E)
    (add : ∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (x E) (IsMvpolyPolyIdealEqZeroPred12 W E) ≤ tensorLiouvilleDef_126 (x E) (a E) + tensorLiouvilleDef_126 (x E) (c E))
    (lin_indep_submodule_disjoint_exists_lem : ∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (b E) (IsMvpolyPolyIdealEqZeroPred12 W E) ≤ tensorLiouvilleDef_126 (b E) (c E)) (ϱ : ℝ≥0) {E E' : towerBound → Γ}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    absDef_484 E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', matrix_linear_eq_lem_3368, p₁, p₂, p₃⟩ := convex_measure_exists_lem_304 ha hc flat compl hE
  have v₁ := convex_measure_eq_lem_6298 hE
  have v₂ := convex_measure_eq_lem_7358 hE
  have v₃ := convex_measure_eq_lem_7358 (convex_measure_eq_lem_792 hE)
  have i₁ := convex_measure_eq_lem_6820 (convex_measure_eq_lem_792 hE)
  have i₂ := convex_measure_eq_lem_6820 (convex_measure_eq_lem_2390 hE)
  set T : towerBound → Γ := fun ω => E ω + E' ω with hT
  have fa := (closed_abs_eq_lem_2 (X := W.M.F) E').1.smul ϱ _ (ha.eqv.polynomial_rings_exists_lem v₂)
  have re : (x E' ⊞₂ ϱ • a E') ⊞₂ (x T ⊞₂ b T) = (x E' ⊞₂ (x T ⊞₂ b T)) ⊞₂ ϱ • a E' := by
    rw [convex_measure_eq_lem_5090, (convex_measure_eq_lem_3186 i₂.symm (hxb.coreArithmeticDef_824 _ v₃) (hxb.eqv.polynomial_rings_exists_lem v₃) (hx.eqv.polynomial_rings_exists_lem v₂) fa).2,
      convex_measure_eq_lem_5090 _ (x E')]
  have core_arithmetic_ne_zero_lem_632 : CoreArithmeticNs3666.ConvexMeasureNs1122 (a E') a' (x E' ⊞₂ (x T ⊞₂ b T)) := by
    rw [(convex_measure_eq_lem_3186 i₂ (hx.coreArithmeticDef_824 _ v₂) (hx.eqv.polynomial_rings_exists_lem v₂) (hx.eqv.polynomial_rings_exists_lem v₃) (hb.eqv.polynomial_rings_exists_lem v₃)).2,
      convex_measure_eq_lem_5090 (x E'), h_step_hyp_58312 E E' hE]
    exact CoreArithmeticNs3666.ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 (CoreArithmeticNs3666.ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 (p₁ _ (hx.eqv.polynomial_rings_exists_lem v₁))
      (p₂ _ (hx.eqv.polynomial_rings_exists_lem v₂) (hx.coreArithmeticDef_824 _ v₂) (add _ v₂)))
      (p₃ _ (hb.eqv.polynomial_rings_exists_lem v₃) (hb.coreArithmeticDef_824 _ v₃) (lin_indep_submodule_disjoint_exists_lem _ v₃))
  have sh : x E' ⊞₂ (x T ⊞₂ b T) = x E ⊞₂ (x T ⊞₂ b T) := by
    simpa only [hT, neg_add_cancel_left, neg E v₁] using
      le (fun ω => -E ω) T (convex_measure_eq_lem_4042 (convex_measure_eq_lem_792 hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
  have K := closed_abs_eq_lem_2 (X := W.M.F) E
  rw [absDef_484, convex_measure_eq_of_closed_lem_2 K.1 K.2 (z' := x E) fun v core_arithmetic_eq_lem_15176 => ?_]
  · exact convex_measure_mem_lem_500 (K.1.convex_measure_eq_of_closed_lem K.2) (hx.eqv.polynomial_rings_exists_lem v₁)
  rw [re, convex_measure_eq_lem_500, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 matrix_linear_eq_lem_3368 ϱ) (core_arithmetic_ne_zero_lem_632.abs_eq_lem_10 ϱ) ((p₁ v core_arithmetic_eq_lem_15176).abs_eq_lem_10 ϱ), sh,
    convex_measure_eq_lem_500 v, convex_measure_eq_lem_500 v, convex_measure_eq_zero_lem_192 (convex_measure_eq_lem_6820 hE).symm ((ha.coreArithmeticDef_824 _ v₂).smul ϱ) fa core_arithmetic_eq_lem_15176, add_zero,
    convex_measure_eq_lem_5090, convex_measure_eq_lem_2544 i₁.symm (hxb.coreArithmeticDef_824 _ v₃) (hxb.eqv.polynomial_rings_exists_lem v₃) (hx.eqv.polynomial_rings_exists_lem v₁) core_arithmetic_eq_lem_15176]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
