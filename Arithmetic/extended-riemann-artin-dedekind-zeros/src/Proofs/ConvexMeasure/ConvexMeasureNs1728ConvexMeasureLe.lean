module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmeticLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
public import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1728

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private theorem convex_measure_le_of_inj_lem_4 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : ConvexMeasureNs1988 w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y δ) {I : Finset CombinatoricsGraphNs16} (E : towerBound → Γ)
    (hE : MatrixLinearNs1134 E) (h_eq_hyp_6382 : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is E) :
    dist (y.Y E ⊞₂ θ • convexMeasureDef_424 w.A.toConvexMeasureNs210 I)
      (absDef_484 E (y.Y E ⊞₂ θ • convexMeasureDef_424 w.A.toConvexMeasureNs210 I)) ≤ 4 * δ := by
  obtain ⟨A, J, hIJ, hA, h_dvd_hyp_154⟩ := disjoint_exists_lem_62 G I
  have h_step_hyp_47916 : DependsOn E (I : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 h_eq_hyp_6382
  have h_step_hyp_48034 : DependsOn A (J : Set CombinatoricsGraphNs16) := CombinatoricsGraphNs104.card_eq_lem_652 h_dvd_hyp_154
  have h_step_hyp_8266 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E A) := convex_measure_iff_lem_102.2 ⟨hE, hA, convex_measure_prop_of_disjoint_lem_2 h_step_hyp_47916 h_step_hyp_48034 hIJ⟩
  let f : Γ × G → Γ × G := fun p => (p.1, p.2 + ι p.1)
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ⟨(q.1, q.2 - ι q.1), by simp [f]⟩⟩
    simp only [f, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  have h_step_hyp_29418 : MatrixLinearNs1134 (f ∘ mvpoly_poly_eq_lem_28 E A) := ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 h_step_hyp_8266 hf
  have h_lin_indep_not_hyp : DependsOn (mvpoly_poly_eq_lem_28 E A) ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    intro x x' hxx
    have h1 : E x = E x' := h_step_hyp_47916 fun i hi => hxx i (by simp [hi])
    have h2 : A x = A x' := h_step_hyp_48034 fun i hi => hxx i (by simp [hi])
    simp [mvpoly_poly_eq_lem_28, h1, h2]
  have h_step_hyp_4554 : DependsOn (f ∘ mvpoly_poly_eq_lem_28 E A) ((I ∪ J : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    intro x x' hxx
    simp only [Function.comp_apply]
    rw [h_lin_indep_not_hyp hxx]
  obtain ⟨ς, h_le_hyp_12106, h_step_hyp_45118⟩ := conj h_lin_indep_not_hyp h_step_hyp_4554 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h_step_hyp_8266 h_step_hyp_29418)
  have h_step_hyp_53346 : convex_measure_eq_lem_1760 ς E = E := by
    funext ω
    exact congrArg Prod.fst (congrFun h_step_hyp_45118 ω)
  have h_step_hyp_48530 : convex_measure_eq_lem_1760 ς A = fun ω => A ω + ι (E ω) := by
    funext ω
    exact congrArg Prod.snd (congrFun h_step_hyp_45118 ω)
  have h_step_hyp_7626 : MatrixLinearNs1134 (fun o => (A o, E o)) :=
    convex_measure_iff_lem_102.2 ⟨hA, hE, convex_measure_prop_of_disjoint_lem_2 h_step_hyp_48034 h_step_hyp_47916 hIJ.symm⟩
  have h_step_hyp_41426 := h.2 A E h_step_hyp_7626
  have core_arithmetic_eq_lem_15176 : ς • ((ConvexMeasureNs1988.coreArithmeticDef_2316 θ).Y A ⊞₂ y.Y E) =
      (ConvexMeasureNs1988.coreArithmeticDef_2316 θ).Y (fun o => A o + ι (E o)) ⊞₂ y.Y E := by
    rw [convex_measure_eq_lem_3814, (ConvexMeasureNs1988.coreArithmeticDef_2316 θ).eqv ς A hA, y.eqv ς E hE, h_step_hyp_53346, h_step_hyp_48530]
  have hdist : dist (ς • ((ConvexMeasureNs1988.coreArithmeticDef_2316 θ).Y A ⊞₂ y.Y E)) ((ConvexMeasureNs1988.coreArithmeticDef_2316 θ).Y A ⊞₂ y.Y E) ≤ δ := by
    rw [core_arithmetic_eq_lem_15176, dist_comm]
    exact h_step_hyp_41426
  have h_step_hyp_20758 : ConvexMeasureConeNs26 I (y.Y E) := ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (y.fix E hE) h_step_hyp_47916
  have h_step_hyp_12098 : ConvexMeasureConeNs2 A (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) := by
    have := (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) (Γ := G) 1).fix A hA
    simpa [ConvexMeasureNs1988.coreArithmeticDef_2316] using this
  have h_step_hyp_3030 : (WittSubspaceNs122.core_arithmetic_le_lem_6 (I ∪ J)).ArtinGaloisNs2186 (y.Y E) := by
    show ConvexMeasureConeNs26 (I ∪ J) ((1 : convexMeasureDef_312)⁻¹ • y.Y E)
    rw [inv_one, one_smul]
    exact h_step_hyp_20758.mono Finset.subset_union_left
  have h_step_hyp_8544 : (WittSubspaceNs122.core_arithmetic_le_lem_6 (I ∪ J)).ArtinGaloisNs2186 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A) := by
    show ConvexMeasureConeNs26 (I ∪ J) ((1 : convexMeasureDef_312)⁻¹ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A)
    rw [inv_one, one_smul]
    exact (ConvexMeasureConeNs2.convex_measure_prop_lem_1182 h_step_hyp_12098 h_step_hyp_48034).mono Finset.subset_union_right
  have hneg : convexMeasureDef_424 w.A.toConvexMeasureNs210 I = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 A ⊞₂ convexMeasureDef_424 w.A.toConvexMeasureNs210 (I ∪ J) :=
    ConvexMeasureNs878.GeneralPosition.convex_measure_eq_of_disjoint_lem_68 ⟨hA, h_dvd_hyp_154⟩ hIJ
  have hu0 : y.Y E ⊞₂ θ • convexMeasureDef_424 w.A.toConvexMeasureNs210 I =
      ((ConvexMeasureNs1988.coreArithmeticDef_2316 θ).Y A ⊞₂ y.Y E) ⊞₂ θ • convexMeasureDef_424 w.A.toConvexMeasureNs210 (I ∪ J) := by
    have key := ConvexMeasureNs878.convex_measure_eq_lem_928 h_step_hyp_3030 h_step_hyp_8544 θ
    simp only [WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6, one_smul] at key
    rw [hneg, key, convex_measure_eq_lem_5090 (y.Y E)]
    rfl
  have matrix_linear_mem_of_ideal_lem_42 : dist (ς • (y.Y E ⊞₂ θ • convexMeasureDef_424 w.A.toConvexMeasureNs210 I)) (y.Y E ⊞₂ θ • convexMeasureDef_424 w.A.toConvexMeasureNs210 I) ≤ δ := by
    rw [hu0, convex_measure_eq_lem_3814, smul_comm ς θ, CoreArithmeticConeNs.core_arithmetic_eq_lem_9108 h_le_hyp_12106]
    calc _ ≤ dist (ς • ((ConvexMeasureNs1988.coreArithmeticDef_2316 θ).Y A ⊞₂ y.Y E)) ((ConvexMeasureNs1988.coreArithmeticDef_2316 θ).Y A ⊞₂ y.Y E) +
          dist (θ • convexMeasureDef_424 w.A.toConvexMeasureNs210 (I ∪ J)) (θ • convexMeasureDef_424 w.A.toConvexMeasureNs210 (I ∪ J)) := convex_measure_eq_lem_7224 _ _ _ _
      _ ≤ δ := by rw [dist_self, add_zero]; exact hdist
  have h_step_hyp_23722 : ConvexMeasureConeNs26 I (y.Y E ⊞₂ θ • convexMeasureDef_424 w.A.toConvexMeasureNs210 I) :=
    (closed_disjoint_abs_exists_lem I).1.box _ h_step_hyp_20758 _ ((closed_disjoint_abs_exists_lem I).1.smul θ _ (CoreArithmeticConeNs.matrix_linear_eq_lem_10510 I))
  exact PolynomialRingsNs52.core_arithmetic_le_of_inj_disjoint_lem hIJ h_eq_hyp_6382 hA h_step_hyp_48034 hι h_le_hyp_12106 h_step_hyp_53346 h_step_hyp_48530 h_step_hyp_23722 matrix_linear_mem_of_ideal_lem_42

theorem convex_measure_le_of_inj_lem_10 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : ConvexMeasureNs1988 w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (ConvexMeasureNs1988.coreArithmeticDef_2316 θ) y δ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    ∃ B : WittSubspaceNs122, B.Is X ∧
      dist (y.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (absDef_484 X (y.Y X ⊞₂ θ • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)) ≤ 4 * δ := by
  have : Nonempty Γ := ⟨X (fun _ => 0)⟩
  obtain ⟨B₀, hB₀⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  obtain ⟨E, I, -, hE, h_eq_hyp_6382⟩ := disjoint_exists_lem_62 Γ (∅ : Finset CombinatoricsGraphNs16)
  obtain ⟨g, h_le_hyp_11190, -⟩ := CombinatoricsGraphNs104.convex_measure_eq_lem_752 hB₀ h_eq_hyp_6382 hX hE
  subst h_le_hyp_11190
  refine ⟨WittSubspaceNs122.move g (WittSubspaceNs122.core_arithmetic_le_lem_6 I), CombinatoricsGraphNs104.convex_measure_eq_lem_5722 h_eq_hyp_6382 g, ?_⟩
  have hneg : (WittSubspaceNs122.move g (WittSubspaceNs122.core_arithmetic_le_lem_6 I)).mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 = g • convexMeasureDef_424 w.A.toConvexMeasureNs210 I := by
    simp [WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.move, WittSubspaceNs122.core_arithmetic_le_lem_6]
  rw [hneg, ← y.eqv g E hE, ← smul_comm g θ, ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_4778, _root_.dist_smul]
  exact convex_measure_le_of_inj_lem_4 hι h E hE h_eq_hyp_6382

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1728
