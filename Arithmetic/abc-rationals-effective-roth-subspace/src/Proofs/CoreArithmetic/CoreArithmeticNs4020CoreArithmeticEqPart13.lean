import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIff
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExists
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

open scoped NNReal
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

private theorem core_arithmetic_eq_lem_6256 {α β : Type} [Fintype α] [Fintype β] {V : towerBound → α} (h : MatrixLinearNs1134 V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : MatrixLinearNs1134 fun ω => f (V ω) :=
  CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem core_arithmetic_eq_lem_6144 {Γ Δ : Type} {K : Type} [Field K] {W : ConvexMeasureNs210 K} [W.IsDense] {Z : towerBound → Γ} {Z' : towerBound → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : ConvexMeasureConeNs14 x) (hx : ConvexMeasureConeNs2 Z x) (hy : ConvexMeasureConeNs2 Z' y) (hy' : ConvexMeasureConeNs2 Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [convex_measure_eq_lem_5090 y' (x ⊞₂ y), (convex_measure_eq_lem_3186 h hN hx hy hy').2]

theorem core_arithmetic_eq_lem_13902 : IsPrimeLePred50 := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', h_exp_le_hyp_114, ind⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ (j + 1))) hE.1
  have u : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E') := convex_measure_iff_lem_102.2 ⟨hE, h_exp_le_hyp_114, ind.symm⟩
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_78 (p := p) j
  have four : MatrixLinearNs1134 fun ω => ((zmodZmodDef_58 p 0 (E ω), zmodZmodDef_58 p 0 (E' ω)), (zmodZmodDef_138 p j (E ω), zmodZmodDef_138 p j (E' ω))) :=
    (CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 u ((zmod_exists_of_bij_lem j).prodMap (zmod_exists_of_bij_lem j))).comp
      (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm _ _ _ _))
  let N : towerBound → ZMod p := zmodZmodDef_58 p 0 ∘ E
  let N' : towerBound → ZMod p := zmodZmodDef_58 p 0 ∘ E'
  let L : towerBound → ZMod (p ^ j) := zmodZmodDef_138 p j ∘ E
  let L' : towerBound → ZMod (p ^ j) := zmodZmodDef_138 p j ∘ E'
  let S : towerBound → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 N (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S))) := core_arithmetic_eq_lem_6256 four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 N (mvpoly_poly_eq_lem_28 S L'))) := core_arithmetic_eq_lem_6256 four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 N (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L L'))) := core_arithmetic_eq_lem_6256 four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨h_step_hyp_52252, hA₁, iA⟩ := convex_measure_iff_lem_102.1 hA
  obtain ⟨h_step_hyp_40008, hA₂, h_step_hyp_52014⟩ := convex_measure_iff_lem_102.1 hA₁
  obtain ⟨h_step_hyp_4218, uS, -⟩ := convex_measure_iff_lem_102.1 hA₂
  obtain ⟨-, hB₁, abs_mem_lem_250⟩ := convex_measure_iff_lem_102.1 hB
  obtain ⟨-, -, iB'⟩ := convex_measure_iff_lem_102.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := convex_measure_iff_lem_102.1 hC
  obtain ⟨-, h_step_hyp_37756, h_step_hyp_43456⟩ := convex_measure_iff_lem_102.1 hC₁
  obtain ⟨h_step_hyp_19166, -, h_eq_hyp_8396⟩ := convex_measure_iff_lem_102.1 (CombinatoricsGraphVarNs.convex_measure_eq_lem_792 u)
  have h_step_hyp_31864 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 N' fun ω => E ω + E' ω) (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 N S)) := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (zmod_exists_of_bij_lem j).1 ?_⟩
    simp only [Prod.mk.injEq, zmod_eq_lem_190, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have h_step_hyp_62340 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 N S)) (mvpoly_poly_eq_lem_28 N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (zmodZmodDef_58 p 0) e.2
    have h := congrArg (zmodZmodDef_138 p j) e.2
    rw [zmod_eq_lem_190, zmod_eq_lem_190, e.1] at d
    have coreArithmeticDef_782 := add_right_cancel d
    rw [hκ, hκ, e.1, coreArithmeticDef_782] at h
    exact ⟨e.1, coreArithmeticDef_782, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (convex_measure_eq_lem_1760 g E)
    rw [smul_comm, hq.eqv g E hE]
  have h_step_hyp_462 : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (convex_measure_iff_lem_102 (E := zmodZmodDef_58 p 0 ∘ E) (E' := zmodZmodDef_138 p j ∘ E)).1
      (CombinatoricsGraphVarNs.convex_measure_prop_of_bij_lem_18 hE (zmod_exists_of_bij_lem j))
    show g • ρ • pre R q E = ρ • pre R q (convex_measure_eq_lem_1760 g E)
    rw [smul_comm, pre, pre, convex_measure_eq_lem_3814, smul_comm g R, convex_measure_eq_lem_5350 g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := IsMvpolyPolyIdealEqZeroPred12 W N'
  set Q := ρ • q L'
  set F' := l • IsMvpolyPolyIdealEqZeroPred12 W fun ω => E ω + E' ω with hF'
  have sum_le_lem_288 : ConvexMeasureConeNs14 a := convex_measure_eq_lem_3042 h_step_hyp_40008.1
  have fa : ConvexMeasureConeNs2 N' a := convex_measure_eq_lem_6708 h_step_hyp_40008.1
  have nb : ConvexMeasureConeNs14 (l • IsMvpolyPolyIdealEqZeroPred12 W N) := (convex_measure_eq_lem_3042 h_step_hyp_52252.1).smul l
  have fb : ConvexMeasureConeNs2 N (l • IsMvpolyPolyIdealEqZeroPred12 W N) := (closed_abs_eq_lem_2 N).1.smul l _ (convex_measure_eq_lem_6708 h_step_hyp_52252.1)
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : ConvexMeasureConeNs2 S (l • IsMvpolyPolyIdealEqZeroPred12 W S) := (closed_abs_eq_lem_2 S).1.smul l _ (convex_measure_eq_lem_6708 uS.1)
  have mvpolyPolyProdDef_12 : ConvexMeasureConeNs2 L' Q := (closed_abs_eq_lem_2 L').1.smul ρ _ (hq.eqv.polynomial_rings_exists_lem h_step_hyp_4218)
  have h_step_hyp_52440 : ConvexMeasureConeNs14 F' := (convex_measure_eq_lem_3042 h_step_hyp_19166.1).smul l
  have IsArtinGaloisExistsPred252 : ConvexMeasureConeNs2 (fun ω => E ω + E' ω) F' := (closed_abs_eq_lem_2 _).1.smul l _ (convex_measure_eq_lem_6708 h_step_hyp_19166.1)
  have h_step_hyp_49314 : IsConvexMeasureEqPred184 N' E' := fun _ _ e => congrArg (zmodZmodDef_58 p 0) e
  have h_step_hyp_14800 : IsConvexMeasureEqPred184 L' E' := fun _ _ e => congrArg (zmodZmodDef_138 p j) e
  have h_step_hyp_35110 : ∀ c : ℝ≥0, ConvexMeasureConeNs2 N' (c • a) := fun c => (closed_abs_eq_lem_2 N').1.smul c _ fa
  have artinGaloisDef_670 : ConvexMeasureConeNs2 E' (Q ⊞₂ s • a) := (closed_abs_eq_lem_2 E').1.box _ (mvpolyPolyProdDef_12.mono h_step_hyp_14800) _ ((h_step_hyp_35110 s).mono h_step_hyp_49314)
  have key : ρ • pre R q E' ⊞₂ F' = l • IsMvpolyPolyIdealEqZeroPred12 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S)) := by
    have h_step_hyp_32594 : Indep N' (mvpoly_poly_eq_lem_28 N S) := abs_mem_lem_250.mono (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 _) fun _ _ e => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • IsMvpolyPolyIdealEqZeroPred12 W N ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S) := by
      rw [hF', ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, ← (convex_measure_eq_zero_lem_1022 (h_eq_hyp_8396.symm.mono h_step_hyp_49314 (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 _))).1,
        convex_measure_eq_lem_5488 h_step_hyp_31864 h_step_hyp_62340, (convex_measure_eq_zero_lem_1022 h_step_hyp_32594).1, (convex_measure_eq_zero_lem_1022 (iB'.mono (CoreArithmeticNs3634.core_arithmetic_eq_lem_17244 _) (CoreArithmeticNs3634.convex_measure_eq_lem_7102 _ _))).1]
    have o₁ : IsConvexMeasureEqPred184 S (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : IsConvexMeasureEqPred184 N' (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have artinGaloisDef_346 : IsConvexMeasureEqPred184 L' (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have h_step_hyp_27692 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) (l • IsMvpolyPolyIdealEqZeroPred12 W S ⊞₂ l • a) := (closed_abs_eq_lem_2 _).1.box _ (linear_recurrence_eq_zero_of_submodule_matrix_lem_4.mono o₁) _ ((h_step_hyp_35110 l).mono o₂)
    have h_step_hyp_14456 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 N' (mvpoly_poly_eq_lem_28 L' S)) (Q ⊞₂ s • a) := (closed_abs_eq_lem_2 _).1.box _ (mvpolyPolyProdDef_12.mono artinGaloisDef_346) _ ((h_step_hyp_35110 s).mono o₂)
    have prod := (convex_measure_eq_lem_7626 h_step_hyp_52014 (sum_le_lem_288.smul l) (sum_le_lem_288.smul s) (by rw [convex_measure_mem_lem_142]; exact sum_le_lem_288.smul _) (h_step_hyp_35110 l) (h_step_hyp_35110 s)
      (linear_recurrence_eq_zero_of_submodule_matrix_lem_4.mono (CoreArithmeticNs3634.inj_eq_lem_156 _ _)) (mvpolyPolyProdDef_12.mono (CoreArithmeticNs3634.convex_measure_eq_lem_7102 _ _))).2.2
    rw [pre, convex_measure_eq_lem_5054, smul_smul, convex_measure_eq_lem_5090 _ Q, ← hs, ← CoreArithmeticNs2318.core_arithmetic_eq_lem_19598,
      convex_measure_eq_lem_5090 (Q ⊞₂ s • a ⊞₂ l • a) F', convex_measure_eq_lem_5090 (Q ⊞₂ s • a) (l • a),
      ← core_arithmetic_eq_lem_6144 h_eq_hyp_8396 h_step_hyp_52440 IsArtinGaloisExistsPred252 ((h_step_hyp_35110 l).mono h_step_hyp_49314) artinGaloisDef_670, convex_measure_eq_lem_5090 F' (l • a), split,
      core_arithmetic_eq_lem_6144 iA nb fb (linear_recurrence_eq_zero_of_submodule_matrix_lem_4.mono o₁) ((h_step_hyp_35110 l).mono o₂), core_arithmetic_eq_lem_6144 iA nb fb h_step_hyp_27692 h_step_hyp_14456, convex_measure_eq_lem_5090 (l • IsMvpolyPolyIdealEqZeroPred12 W S) (l • a),
      convex_measure_eq_lem_5090 Q (s • a), prod, convex_measure_mem_lem_142, add_comm l s, convex_measure_eq_lem_5090 (l • IsMvpolyPolyIdealEqZeroPred12 W S) Q]

  have fU : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 L L') (Q ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S) := (closed_abs_eq_lem_2 _).1.box _ (mvpolyPolyProdDef_12.mono (CoreArithmeticNs3634.inj_eq_lem_156 _ _)) _
    (linear_recurrence_eq_zero_of_submodule_matrix_lem_4.mono fun _ _ e => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have h_step_hyp_51430 : IsConvexMeasureEqPred184 E (mvpoly_poly_eq_lem_28 N L) := fun _ _ e => (zmod_exists_of_bij_lem j).1 e
  have h_step_hyp_47562 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 N L) E := fun _ _ e => by simp only [mvpoly_poly_eq_lem_28, N, L, Function.comp, e]
  calc exp_le_of_measurable_lem W l (fun E => ρ • pre R q E) E = absDef_484 E (ρ • pre R q E' ⊞₂ F') := convex_measure_eq_lem_2370 h_step_hyp_462 l u
    _ = absDef_484 (mvpoly_poly_eq_lem_28 N L) (l • IsMvpolyPolyIdealEqZeroPred12 W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S))) := by rw [key, convex_measure_eq_lem_4194 h_step_hyp_51430 h_step_hyp_47562]
    _ = l • IsMvpolyPolyIdealEqZeroPred12 W N ⊞₂ absDef_484 L (Q ⊞₂ l • IsMvpolyPolyIdealEqZeroPred12 W S) :=
      convex_measure_eq_lem_1420 iC h_step_hyp_43456 (CoreArithmeticNs3634.convex_measure_eq_lem_7102 _ _) nb fb (sum_le_lem_288.smul _) (h_step_hyp_35110 _) fU
    _ = pre l (exp_le_of_measurable_lem W l fun E => ρ • q E) E := by rw [pre, convex_measure_eq_lem_2370 eqv l h_step_hyp_37756]

end Arithmetic2.E.CoreArithmeticNs4020
