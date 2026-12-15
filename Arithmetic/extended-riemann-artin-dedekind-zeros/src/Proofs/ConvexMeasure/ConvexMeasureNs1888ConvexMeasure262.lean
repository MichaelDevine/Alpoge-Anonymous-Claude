module

public import Proofs.ConvexMeasure.ConvexMeasureNs1888ConvexMeasureLe
public import Proofs.ConvexMeasure.WittSubspaceNs42ConvexMeasureLe
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs506ResConvexMeasureLePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1888

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176

variable (A : MatrixLinearNs110) {h_step_hyp_2262 h_step_hyp_20474 h_step_hyp_61108 h_step_hyp_45954 h_step_hyp_23020 h_step_hyp_60386 h_step_hyp_56012 h_step_hyp_21234 : Type} [Fintype h_step_hyp_2262] [Fintype h_step_hyp_20474] [Fintype h_step_hyp_61108] [Fintype h_step_hyp_45954]

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_lem_262 {r : towerBound → h_step_hyp_2262} {B'' : towerBound → h_step_hyp_20474} {X' : towerBound → h_step_hyp_61108} {c : towerBound → h_step_hyp_45954} {B' : towerBound → h_step_hyp_23020}
    {X : towerBound → h_step_hyp_60386} {V : towerBound → h_step_hyp_56012} {W : towerBound → h_step_hyp_21234}
    (hU : MatrixLinearNs1134 (fun o => (r o, B'' o, X' o, c o)))
    (h_step_hyp_15180 : IsConvexMeasureEqPred184 B' (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) (h_step_hyp_18696 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)) (mvpoly_poly_eq_lem_28 B' c))
    (h_step_hyp_57400 : Indep B' (mvpoly_poly_eq_lem_28 X' c)) (h_fin_place_prod_eq_hyp_2 : IsConvexMeasureEqPred184 X (mvpoly_poly_eq_lem_28 X' c)) (h_step_hyp_4658 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 B'' X'))
    (h_cont_hyp_88 : Indep W c)
    {f x y z : A.M.F} (core_arithmetic_eq_zero_lem_46 : f.integrable_integral_eq_of_tendsto_lem = 0) (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) (hy0 : y.integrable_integral_eq_of_tendsto_lem = 0) (h_step_hyp_21172 : z.integrable_integral_eq_of_tendsto_lem = 0)
    (hff : ConvexMeasureConeNs2 W f) (hxf : ConvexMeasureConeNs2 V x) (hyf : ConvexMeasureConeNs2 X y) (hzf : ConvexMeasureConeNs2 X' z)
    {ε o δ ℓ Λ T : ℝ} (hε : 0 ≤ ε) (ho : 0 ≤ o) (hΛ : 1 ≤ Λ) (h_ne_zero_hyp_124 : H c ≤ T) (h_le_hyp_854 : H B' ≤ T)
    (h1 : dist (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ≤ ε)
    (h2 : dist (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ≤ ε)
    (h3 : tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') ≤ o)
    (hC : dist (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') (z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') ≤ δ)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : -ℓ ≤ tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))) :
    dist (y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) ≤
      δ + 2 * ε +
        √(2 * (2 * Λ * (o + ε * √(H (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T +
          ε * √(H c))) +
        √(2 * (o + ε * √(H (mvpoly_poly_eq_lem_28 B'' c))) + 2 * ℓ) := by
  classical
  let eA : h_step_hyp_2262 × h_step_hyp_20474 × h_step_hyp_61108 × h_step_hyp_45954 ≃ h_step_hyp_45954 × ((h_step_hyp_20474 × h_step_hyp_61108) × h_step_hyp_2262) :=
    { toFun := fun t => (t.2.2.2, ((t.2.1, t.2.2.1), t.1))
      invFun := fun s => (s.2.2, s.2.1.1, s.2.1.2, s.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eB : h_step_hyp_2262 × h_step_hyp_20474 × h_step_hyp_61108 × h_step_hyp_45954 ≃ ((h_step_hyp_20474 × h_step_hyp_61108) × h_step_hyp_45954) × h_step_hyp_2262 :=
    { toFun := fun t => (((t.2.1, t.2.2.1), t.2.2.2), t.1)
      invFun := fun s => (s.2, s.1.1.1, s.1.1.2, s.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let polynomialRingsDef_244 : h_step_hyp_2262 × h_step_hyp_20474 × h_step_hyp_61108 × h_step_hyp_45954 ≃ (h_step_hyp_20474 × h_step_hyp_61108) × (h_step_hyp_2262 × h_step_hyp_45954) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let coreArithmeticDef_430 : h_step_hyp_2262 × h_step_hyp_20474 × h_step_hyp_61108 × h_step_hyp_45954 ≃ h_step_hyp_20474 × ((h_step_hyp_2262 × h_step_hyp_61108) × h_step_hyp_45954) :=
    { toFun := fun t => (t.2.1, ((t.1, t.2.2.1), t.2.2.2))
      invFun := fun s => (s.2.1.1, s.1, s.2.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_mem_hyp_3324 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 c (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') r)) := convex_measure_eq_lem_4042 hU eA
  have h_step_hyp_6948 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') c) r) := convex_measure_eq_lem_4042 hU eB
  have h_det_ne_zero_hyp_60 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') (mvpoly_poly_eq_lem_28 r c)) := convex_measure_eq_lem_4042 hU polynomialRingsDef_244
  have h_le_hyp_14798 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 r X') c)) := convex_measure_eq_lem_4042 hU coreArithmeticDef_430
  have ConvexMeasureNs1344 : Indep c (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') r) := (convex_measure_iff_lem_102.1 h_mem_hyp_3324).2.2
  have polynomialRingsDef_1182 : Indep (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') c) r := (convex_measure_iff_lem_102.1 h_step_hyp_6948).2.2
  have IsMatrixLinearEqZeroPred8 : Indep (mvpoly_poly_eq_lem_28 B'' X') (mvpoly_poly_eq_lem_28 r c) := (convex_measure_iff_lem_102.1 h_det_ne_zero_hyp_60).2.2
  have CoreArithmeticNs2978 : Indep B'' (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 r X') c) := (convex_measure_iff_lem_102.1 h_le_hyp_14798).2.2
  have h_step_hyp_29218 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B'' c) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') c) := by
    intro ω ω' h; simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have IsCoreArithmeticLePred400 : Indep r (mvpoly_poly_eq_lem_28 B'' c) := polynomialRingsDef_1182.symm.mono (core_arithmetic_eq_lem_17244 _) h_step_hyp_29218
  have coreArithmeticDef_2008 : Indep c (mvpoly_poly_eq_lem_28 B'' X') := ConvexMeasureNs1344.mono (core_arithmetic_eq_lem_17244 _) (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_18516 : Indep B'' c := CoreArithmeticNs2978.mono (core_arithmetic_eq_lem_17244 _) (inj_eq_lem_156 _ _)
  have h_step_hyp_50092 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 r c) (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 r X') c) := by
    intro ω ω' h; simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.1.1, h.2⟩
  have h_step_hyp_2984 : Indep B'' (mvpoly_poly_eq_lem_28 r c) := CoreArithmeticNs2978.mono (core_arithmetic_eq_lem_17244 _) h_step_hyp_50092
  have IsMatrixLinearEqPred474 : Indep (mvpoly_poly_eq_lem_28 X' c) B' := h_step_hyp_57400.symm
  have matrixDef_236 : Indep B' c := h_step_hyp_57400.mono (core_arithmetic_eq_lem_17244 _) (inj_eq_lem_156 _ _)
  have h_step_hyp_10478 : Indep r c := IsCoreArithmeticLePred400.mono (core_arithmetic_eq_lem_17244 _) (inj_eq_lem_156 _ _)
  have hLr : Loc r := polynomialRingsDef_1182.2.1
  have hLc : Loc c := ConvexMeasureNs1344.1
  have h_step_hyp_59080 : Loc B'' := CoreArithmeticNs2978.1
  have h_step_hyp_49070 : Loc B' := h_step_hyp_57400.1
  have h_step_hyp_34980 : Loc (mvpoly_poly_eq_lem_28 X' c) := h_step_hyp_57400.2.1
  have h_step_hyp_48524 : Loc (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') c) := polynomialRingsDef_1182.1
  have h_step_hyp_31234 : Loc (mvpoly_poly_eq_lem_28 B'' X') := IsMatrixLinearEqZeroPred8.1
  have h_step_hyp_55276 : Loc (mvpoly_poly_eq_lem_28 r c) := IsMatrixLinearEqZeroPred8.2.1
  have h_step_hyp_51222 : Loc (mvpoly_poly_eq_lem_28 B'' c) := ConvexMeasureNs72.convex_measure_eq_lem_6678 h_step_hyp_59080 hLc Prod.mk
  have h_le_hyp_1048 : Loc (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)) := ConvexMeasureNs72.convex_measure_eq_lem_6678 hLr h_step_hyp_51222 Prod.mk
  have h_step_hyp_41774 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) := convex_measure_eq_lem_3042 hLr
  have h_step_hyp_29844 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) := convex_measure_eq_lem_3042 hLc
  have h_step_hyp_49758 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') := convex_measure_eq_lem_3042 h_step_hyp_59080
  have h_step_hyp_23070 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') := convex_measure_eq_lem_3042 h_step_hyp_49070
  have h_le_hyp_672 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) := convex_measure_eq_lem_3042 h_step_hyp_51222
  have h_eq_hyp_4836 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r c)) := convex_measure_eq_lem_3042 h_step_hyp_55276
  have h_step_hyp_17698 : ConvexMeasureConeNs2 r (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) := convex_measure_eq_lem_6708 hLr
  have h_step_hyp_41160 : ConvexMeasureConeNs2 c (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) := convex_measure_eq_lem_6708 hLc
  have h_step_hyp_36934 : ConvexMeasureConeNs2 B' (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') := convex_measure_eq_lem_6708 h_step_hyp_49070
  have artinGaloisDef_710 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 r c) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r c)) := convex_measure_eq_lem_6708 h_step_hyp_55276
  have h_step_hyp_43394 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X' c) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) := h_step_hyp_41160.mono (inj_eq_lem_156 _ _)
  have h_step_hyp_35056 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B'' X') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') := (convex_measure_eq_lem_6708 h_step_hyp_59080).mono (convex_measure_eq_lem_7102 _ _)
  have h_step_hyp_23816 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') c) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) := (convex_measure_eq_lem_6708 h_step_hyp_51222).mono h_step_hyp_29218
  have h_step_hyp_52308 : IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') c) := by
    intro ω ω' h; simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h_step_hyp_4658 ω ω' (by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]; exact h.1)
  have h_step_hyp_35814 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B'' X') c) x := hxf.mono h_step_hyp_52308
  have h_step_hyp_2470 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B'' X') x := hxf.mono h_step_hyp_4658
  have h_step_hyp_6210 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B'' X') z := hzf.mono (inj_eq_lem_156 _ _)
  have h_step_hyp_2516 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X' c) y := hyf.mono h_fin_place_prod_eq_hyp_2
  have h_step_hyp_54584 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X' c) z := hzf.mono (convex_measure_eq_lem_7102 _ _)
  have sum_exists_of_lin_indep_lem : ConvexMeasureConeNs14 f := convex_measure_eq_lem_3976 core_arithmetic_eq_zero_lem_46
  have IsCombinatoricsGraphLePred60 : ConvexMeasureConeNs14 x := convex_measure_eq_lem_3976 hx0
  have ny : ConvexMeasureConeNs14 y := convex_measure_eq_lem_3976 hy0
  have nz : ConvexMeasureConeNs14 z := convex_measure_eq_lem_3976 h_step_hyp_21172
  have h_step_hyp_62756 : ConvexMeasureConeNs14 (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) :=
    convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx0, h_le_hyp_672.integrable_integral_eq_of_tendsto_lem, add_zero])
  have h_step_hyp_25756 : ConvexMeasureConeNs14 (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx0, h_step_hyp_49758.integrable_integral_eq_of_tendsto_lem, add_zero])
  have h_step_hyp_36118 : ConvexMeasureConeNs14 (z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_21172, h_step_hyp_49758.integrable_integral_eq_of_tendsto_lem, add_zero])
  have h_step_hyp_59158 : ConvexMeasureConeNs14 (y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy0, h_step_hyp_29844.integrable_integral_eq_of_tendsto_lem, add_zero])
  have combinatorics_graph_ne_zero_lem_376 : ConvexMeasureConeNs14 (z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) := convex_measure_eq_lem_3976 (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_21172, h_step_hyp_29844.integrable_integral_eq_of_tendsto_lem, add_zero])
  have hG := convex_measure_eq_zero_lem_1022 (W := A.toConvexMeasureNs210) h_step_hyp_18516
  have hFs := convex_measure_eq_zero_lem_1022 (W := A.toConvexMeasureNs210) IsCoreArithmeticLePred400
  have h_eq_hyp_4384 := convex_measure_eq_zero_lem_1022 (W := A.toConvexMeasureNs210) matrixDef_236
  have h_le_hyp_5402 := convex_measure_eq_zero_lem_1022 (W := A.toConvexMeasureNs210) h_step_hyp_10478
  have h1s : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B' c) (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)) := by
    intro ω ω' h
    have hc : c ω = c ω' := by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.2.2
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]; exact ⟨h_step_hyp_15180 ω ω' h, hc⟩
  have hbc : IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' c) = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)) := convex_measure_eq_lem_5488 h1s h_step_hyp_18696
  have h_step_hyp_60206 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 c B') (mvpoly_poly_eq_lem_28 B' c) := by
    intro ω ω' h; simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h_step_hyp_47704 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B' c) (mvpoly_poly_eq_lem_28 c B') := by
    intro ω ω' h; simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  have h_eq_hyp_5226 : IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 c B') = IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' c) := convex_measure_eq_lem_5488 h_step_hyp_60206 h_step_hyp_47704
  have hs1 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)) (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 r c)) := by
    intro ω ω' h; simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have det_eq_lem_132 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 r c)) (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)) := by
    intro ω ω' h; simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩
  have h_step_hyp_7748 : IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)) =
      IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r c) := by
    rw [convex_measure_eq_lem_5488 hs1 det_eq_lem_132]; exact (convex_measure_eq_zero_lem_1022 (W := A.toConvexMeasureNs210) h_step_hyp_2984).1
  have h_step_hyp_16176 : ∀ {Γ : Type} {Z : towerBound → Γ}, Loc Z → norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 Z) = √(H Z) := by
    intro Γ Z IsConvexMeasureExistsPred82
    rw [← convex_measure_eq_lem_5852 (W := A.toConvexMeasureNs210) IsConvexMeasureExistsPred82, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  have h_eq_hyp_6510 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) = H r :=
    convex_measure_eq_lem_470 h_le_hyp_1048 (convex_measure_eq_lem_7102 _ _)
  have h_eq_hyp_596 := convex_measure_le_lem_3684 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r)
  have h_eq_hyp_4960 := (abs_le.1 (abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)))
    (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r))).2
  have h_eq_hyp_4656 := (convex_measure_eq_lem_7626 (W := A.toConvexMeasureNs210) polynomialRingsDef_1182 IsCombinatoricsGraphLePred60 h_le_hyp_672 h_step_hyp_62756 h_step_hyp_35814 h_step_hyp_23816 h_step_hyp_17698 h_step_hyp_17698).2.1
  have h_step_hyp_35802 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) = H r := convex_measure_eq_lem_470 hLr (core_arithmetic_eq_lem_17244 _)
  have h_step_hyp_39996 : tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) = tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') := by
    rw [hG.1, convex_measure_eq_lem_500, convex_measure_eq_lem_5090, CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 coreArithmeticDef_2008 h_step_hyp_29844 h_step_hyp_41160 h_step_hyp_35056 h_step_hyp_2470, convex_measure_eq_lem_500]
  have h_step_hyp_9556 : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) =
      tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') + H r := by
    rw [hFs.1, convex_measure_eq_lem_5090, convex_measure_eq_lem_500, h_eq_hyp_4656, h_step_hyp_35802, h_step_hyp_39996]
  have h_step_hyp_42520 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) * dist (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r)
      (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ≤ √(H (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) * ε := by
    rw [h_step_hyp_16176 h_le_hyp_1048]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have witt_subspace_eq_lem_3180 : tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) ≤ o + ε * √(H (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) := by
    have c1 := convex_measure_eq_lem_500 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)))
    have c2 := convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r)
    linarith
  have h_ne_zero_hyp_718 : tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) = 0 := by
    have := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h_cont_hyp_88.symm h_step_hyp_29844 h_step_hyp_41160 (MatrixLinearNs370.Chain2.zmod_eventually_lem_12 W) hff
    rw [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at this
    rw [convex_measure_eq_lem_500]; exact this
  have matrix_linear_eq_zero_lem_1192 : 0 ≤ o + ε * √(H (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) := by positivity
  have h_step_hyp_18170 : tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 c B')) ≤ o + ε * √(H (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) := by
    rw [h_eq_hyp_5226, hbc]; exact witt_subspace_eq_lem_3180
  have h_step_hyp_43676 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X' c) c) (mvpoly_poly_eq_lem_28 X' c) := by
    intro ω ω' h; simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2⟩, h.2⟩
  have witt_subspace_le_lem_560 := WittSubspaceNs42.convex_measure_le_lem_3420 A (U := c) (V := B') (Z := mvpoly_poly_eq_lem_28 X' c) hLc h_step_hyp_49070 h_step_hyp_34980
    (matrixDef_236.symm) (IsMatrixLinearEqPred474.mono h_step_hyp_43676 (core_arithmetic_eq_lem_17244 _)) core_arithmetic_eq_zero_lem_46 hy0 h_step_hyp_2516 hΛ matrix_linear_eq_zero_lem_1192 h_ne_zero_hyp_124 h_le_hyp_854 h1 h_step_hyp_18170
    (by rw [h_ne_zero_hyp_718]; linarith)
  have prop_fld_2136 := convex_measure_le_lem_420 A matrixDef_236 f
  have h_step_hyp_57478 : tensorLiouvilleDef_126 (y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) = tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) := by
    rw [convex_measure_eq_lem_5090]; exact CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h_step_hyp_57400 h_step_hyp_23070 h_step_hyp_36934 h_step_hyp_2516 h_step_hyp_43394
  have h_eq_hyp_730 := (abs_le.1 (abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c)
    (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'))).2
  have h_step_hyp_22982 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) * dist (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ≤
      √(H c) * ε := by
    rw [h_step_hyp_16176 hLc]; exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
  have h_step_hyp_7304 : dist ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B' c)) ^ 2 ≤
      2 * (2 * Λ * (o + ε * √(H (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)))) + T / (2 * Λ) + ε * (1 + Λ) * √T + ε * √(H c)) := by
    have c1 := convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    have c2 := convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
    rw [h_ne_zero_hyp_718] at prop_fld_2136
    linarith
  have matrix_eq_zero_lem_198 := le_trans (le_abs_self _) (Real.abs_le_sqrt h_step_hyp_7304)
  have h_eq_hyp_8754 := (convex_measure_eq_lem_7626 (W := A.toConvexMeasureNs210) IsMatrixLinearEqPred474 ny h_step_hyp_29844 h_step_hyp_59158 h_step_hyp_2516 h_step_hyp_43394 h_step_hyp_36934 (MatrixLinearNs370.Chain2.zmod_eventually_lem_12 B')).2.2
  simp only [convex_measure_eq_lem_2852] at h_eq_hyp_8754
  have core_arithmetic_eq_lem_18972 : dist ((y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c)
      ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) ≤ ε := by
    have := convex_measure_eq_lem_7224 (y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B')
      (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c)
    rw [dist_self, add_zero] at this
    exact this.trans (by rw [dist_comm]; exact h1)
  have prop_fld_1418 := convex_measure_le_lem_420 A IsCoreArithmeticLePred400 f
  have h_step_hyp_35152 : tensorLiouvilleDef_126 (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) =
      tensorLiouvilleDef_126 x (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) := by
    rw [convex_measure_eq_lem_5090]; exact CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 polynomialRingsDef_1182.symm h_step_hyp_41774 h_step_hyp_17698 h_step_hyp_35814 h_step_hyp_23816
  have h_eq_hyp_2852 := (abs_le.1 (abs_le_lem_896 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))
    (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r))).2
  have h_step_hyp_5234 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) * dist (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ≤
      √(H (mvpoly_poly_eq_lem_28 B'' c)) * ε := by
    rw [h_step_hyp_16176 h_step_hyp_51222]; exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
  have h_step_hyp_23608 : dist ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))
      (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) ^ 2 ≤ 2 * (o + ε * √(H (mvpoly_poly_eq_lem_28 B'' c))) + 2 * ℓ := by
    have c1 := convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r)
    have c2 := convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r)
    linarith
  have h_eq_hyp_9174 := le_trans (le_abs_self _) (Real.abs_le_sqrt h_step_hyp_23608)
  have h_eq_hyp_5750 : dist ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))
      ((x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) ≤ ε := by
    have := convex_measure_eq_lem_7224 (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r)
      (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))
    rw [dist_self, add_zero] at this
    exact this.trans h2
  have h_eq_hyp_8178 := convex_measure_le_lem_420 A IsCoreArithmeticLePred400 x
  rw [h_step_hyp_35152, sub_self] at h_eq_hyp_8178
  have h_step_hyp_48712 : dist ((x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))
      (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) = 0 := by
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h_eq_hyp_8178 (sq_nonneg _))
  have h_eq_hyp_762 := (convex_measure_eq_lem_7626 (W := A.toConvexMeasureNs210) IsMatrixLinearEqZeroPred8 IsCombinatoricsGraphLePred60 h_step_hyp_49758 h_step_hyp_25756 h_step_hyp_2470 h_step_hyp_35056 (MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _) artinGaloisDef_710).2.2
  have h_eq_hyp_7746 := (convex_measure_eq_lem_7626 (W := A.toConvexMeasureNs210) IsMatrixLinearEqZeroPred8 nz h_step_hyp_49758 h_step_hyp_36118 h_step_hyp_6210 h_step_hyp_35056 (MatrixLinearNs370.Chain2.zmod_eventually_lem_12 _) artinGaloisDef_710).2.2
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at h_eq_hyp_762 h_eq_hyp_7746
  have h_step_hyp_646 : dist (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) (z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) ≤ δ := by
    rw [h_step_hyp_7748, h_eq_hyp_762, h_eq_hyp_7746]
    have := convex_measure_eq_lem_7224 (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'') (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r c)) (z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'')
      (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r c))
    rw [dist_self, add_zero] at this
    exact this.trans hC
  have h_eq_hyp_5500 := (convex_measure_eq_lem_7626 (W := A.toConvexMeasureNs210) IsMatrixLinearEqPred474 nz h_step_hyp_29844 combinatorics_graph_ne_zero_lem_376 h_step_hyp_54584 h_step_hyp_43394 (MatrixLinearNs370.Chain2.zmod_eventually_lem_12 B') h_step_hyp_36934).2.2
  simp only [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at h_eq_hyp_5500
  have h_le_hyp_11242 : z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)) = (z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B' := by
    rw [← hbc, h_eq_hyp_4384.1, convex_measure_eq_lem_5090 (IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B'), h_eq_hyp_5500]
  have h_le_hyp_2116 := WittSubspaceNs42.convex_measure_eq_lem_3472 A (X := mvpoly_poly_eq_lem_28 X' c) (c := B') h_step_hyp_34980 h_step_hyp_49070 IsMatrixLinearEqPred474
    (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hy0, h_step_hyp_29844.integrable_integral_eq_of_tendsto_lem, add_zero]) (by rw [FilteredRingGrading.convex_measure_eq_lem_1062, h_step_hyp_21172, h_step_hyp_29844.integrable_integral_eq_of_tendsto_lem, add_zero])
    (ConvexMeasureNs506.convex_measure_eq_lem_178 h_step_hyp_2516 h_step_hyp_43394) (ConvexMeasureNs506.convex_measure_eq_lem_178 h_step_hyp_54584 h_step_hyp_43394) 1
  simp only [one_smul] at h_le_hyp_2116
  rw [← h_le_hyp_2116, ← h_eq_hyp_8754, ← h_le_hyp_11242]
  rw [hbc] at matrix_eq_zero_lem_198
  have t1 := dist_triangle ((y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c)
    ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c) (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)))
  have t2 := dist_triangle (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)))
    ((f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))
    ((x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))
  have matrix_linear_le_lem_2088 := dist_triangle ((x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))
    (x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) (z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)))
  have matrix_linear_lt_lem_352 := dist_triangle ((y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c)
    (f ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c))) ((x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c))
  have matrix_linear_eq_lem_12402 := dist_triangle ((y ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 B') ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 c)
    ((x ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 r) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' c)) (z ⊞₂ IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 r (mvpoly_poly_eq_lem_28 B'' c)))
  rw [dist_comm] at h_eq_hyp_9174
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1888
