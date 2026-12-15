module
public import Proofs.CoreArithmetic.CoreArithmeticNs2200Box
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureExists
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

theorem convex_measure_eq_lem_6780 {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] :
    CoreArithmeticNs118 fun V : Box Q × Box N => IsZmodZmodEqPred20 V.1 V.2 := by
  intro c
  let f : {V : Box Q × Box N // IsZmodZmodEqPred20 V.1 V.2 = c} ≃ Box N :=
    { toFun := fun V => V.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (Q α)), d), by
        funext α; simp [IsZmodZmodEqPred20]⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        subst h
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        funext α
        simp [IsZmodZmodEqPred20]
      right_inv := fun d => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

def IsZmodZmodEqPred6 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (u : ℤ) : ConvexMeasureNs1988 w (Box Q) :=
  PolynomialRingsNs52.tensorLiouvilleDef_10 (e.wittSubspaceDef_454 u) (e.core_arithmetic_prop_lem_1088 u) (ConvexMeasureNs1988.coreArithmeticDef_34 J)

def matrixLinearDef_1364 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : ConvexMeasureNs1988 w (Box N) :=
  ConvexMeasureNs1988.proj (PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun V : Box Q × Box N => IsZmodZmodEqPred20 V.1 V.2) convex_measure_eq_lem_6780
    (IsZmodZmodEqPred6 e J u)))

def IsConvexMeasureLePred28 (N : σ → ℕ) (H J : ℝ) : Prop := ∀ π, H * J * N (e.lo π) ≤ N (e.up π)

def sumDef_196 (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ α, sumIntegralDef n (st α) (st α)

def sumDef_172 [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, (sumIntegralDef_12 n (st (e.up π)) - sumIntegralDef_12 n (st (e.lo π)))

def sumDef_504 [Fintype Pl] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ := ∑ π, IsPrimeSumIntegralNeZeroPred n (st (e.up π))

def sumDef_564 [Fintype Pl] [Fintype h_step_hyp_49496] (n : ℕ) (st : σ → ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ π, IsPrimeSumIntegralNeZeroPred n (st (e.lo π)) + ∑ i, IsPrimeSumIntegralNeZeroPred n (st (e (Sum.inr i)))

def IsConvexMeasureLePred78 (st : σ → ℕ → ℝ → ℝ≥0) : Prop :=
  ∀ π m μ, st (e.lo π) m μ ≤ st (e.up π) m μ ∧ st (e.up π) (m + 1) μ ≤ st (e.lo π) m μ ∧
    st (e.up π) m μ ≤ 1 ∧ (st (e.up π) m μ = st (e.lo π) m μ ∨ 1 / 2 ≤ (st (e.up π) m μ : ℝ) - st (e.lo π) m μ)

def IsZmodEqPred30 : Pl ⊕ h_step_hyp_49496 → σ := Sum.elim e.lo fun i => e (Sum.inr i)

def IsZmodEqPred40 {N : σ → ℕ} (v : ℤ) (Z : towerBound → Box N) : towerBound → ∀ π, ZMod (N (e.up π)) :=
  fun o π => e.wittSubspaceDef_454 v (Z o) (e.up π)

def IsZmodEqPred16 {N : σ → ℕ} (Z : towerBound → Box N) : towerBound → ∀ x, ZMod (N (IsZmodEqPred30 e x)) := fun o x => Z o (IsZmodEqPred30 e x)

end ArtinDedekindLSeries.PolynomialRingsNs34
