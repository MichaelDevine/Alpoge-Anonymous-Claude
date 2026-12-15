module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs54ZmodPred16
public import Proofs.CoreArithmetic.CutOutInWeightAbsSum
public import Proofs.CoreArithmetic.CombinatoricsGraphNs894CoreArithmetic2930
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs502CombinatoricsGraph18
public import Proofs.CoreArithmetic.CoreArithmeticNs746CoreArithmeticEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1014

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CombinatoricsGraphNs54

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_eq_lem_15378 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → AbelianHeightsNs136}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (matrix_linear_le_lem_1054 : ConvexMeasureStruct16 w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) :
    ∃ s : AbelianHeightsNs16 w sc h η (Sum.elim P (convexMeasureDef_368 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      s.y = CombinatoricsGraphNs894.coreArithmeticDef_1378 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) matrix_linear_le_lem_1054.st.y := by
  refine ⟨{ ζ := fun
              | .inl i => matrix_linear_le_lem_1054.st.ζ (.inr i)
              | .inr i => matrix_linear_le_lem_1054.st.ζ (.inl i)
            good := fun
              | .inl i => matrix_linear_le_lem_1054.st.good (.inr i)
              | .inr i => matrix_linear_le_lem_1054.st.good (.inl i)
            y := CombinatoricsGraphNs894.coreArithmeticDef_1378 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) matrix_linear_le_lem_1054.st.y
            rat := convex_measure_prop_lem_496 (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) matrix_linear_le_lem_1054.st.rat
            sum_ne_zero_of_abs_lem := ?_ }, rfl⟩
  intro X hX
  have hX' := convex_measure_eq_lem_5558
    (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CombinatoricsGraphNs894.coreArithmeticDef_2930 (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e))) X hX
  have hn := matrix_linear_le_lem_1054.st.sum_ne_zero_of_abs_lem _ hX'
  have key := ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs746.core_arithmetic_eq_lem_1460 (Equiv.sumComm σ σ) (fun α => (matrix_linear_le_lem_1054.st.ζ α).toConvexMeasureNs1988) _ hX'
  rw [← key] at hn
  refine le_of_eq_of_le ?_ hn
  congr 1
  show ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ X = ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _
  unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
  congr 1
  funext k
  rcases k with i | i <;> rfl

theorem log_le_lem_518 {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → AbelianHeightsNs136}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (matrix_linear_le_lem_1054 : ConvexMeasureStruct16 w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    ∃ s : AbelianHeightsNs16 w sc h η (Sum.elim P (convexMeasureDef_368 θ K)) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) D R o ε,
      TensorLiouvilleNs16 s.y S Λ em ∧
      (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.ConvexMeasureNs1206 sc (Q k) (convexMeasureDef_770 h η P k.1),
          Le CoreArithmeticNs162.IsZmodZmodPropPred14 (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (J k).toArtinGaloisNs814.toConvexMeasureNs1988) (IsZmodPropPred8 N s.y)
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, ZmodLogZmodStruct w sc (2 ^ e₃) (convexMeasureDef_770 h η P k.1), (∀ k, ConvexMeasureNs1482.AbsZmodStruct2 (ζ k)) →
        Le (IsCoreArithmeticIffPred66 (CoreArithmeticNs162.polynomialRingsDef_384 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (IsZmodPropPred8 N s.y) (ConvexMeasureNs1988.coreArithmeticDef_34 fun k => (ζ k).toConvexMeasureNs1988) (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  obtain ⟨hk, hu⟩ := CombinatoricsGraphNs894.log_le_lem_498 matrix_linear_le_lem_1054 N
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_15378 matrix_linear_le_lem_1054
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    exact convex_measure_prop_lem_1650 (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) matrix_linear_le_lem_1054.mod
  · rw [hs]
    exact hk
  · rw [hs]
    exact hu

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.CoreArithmeticNs1014
