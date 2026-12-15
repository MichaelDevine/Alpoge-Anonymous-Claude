module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618AbsLeZmodPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

namespace CombinatoricsGraphNs232
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

def sumDef_86 (sc : CoreArithmeticNs3364) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, IsPrimeSumIntegralNeZeroPred sc.n (a (γ, τ'))

def IsSumEqPred42 (sc : CoreArithmeticNs3364) {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (γ : ν) : ℝ :=
  ∑ τ' : L ≃ₐ[ℚ] L, sumIntegralDef sc.n (a (γ, τ')) (a (γ, τ'))

structure ConvexMeasureNs1988 (sc : CoreArithmeticNs3364) (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)]
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (o : ℝ) where
  part : ∀ γ, (towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) → w.W.M.F
  eqv : ∀ γ, Eqv (part γ)
  coreArithmeticDef_824 : ∀ γ (X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)), MatrixLinearNs1134 X → ConvexMeasureConeNs14 (part γ X)
  fix : ∀ γ (X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)), MatrixLinearNs1134 X → MatrixLinearNs370.ConvexMeasureConeNs2 X (part γ X)
  prop_fld_2346 : ∀ X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ), (∀ γ, MatrixLinearNs1134 (X γ)) →
    w.ArtinGaloisNs2986 sc a (fun γ => w.artinGaloisDef_1058 1 (X γ)) (core_arithmetic_prop_lem_1546 Finset.univ fun γ => part γ (X γ))
  prop_fld_1568 : ∀ γ (X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)), MatrixLinearNs1134 X → |tensorLiouvilleDef_126 (part γ X) (IsMvpolyPolyIdealEqZeroPred12 w.W X) - sumDef_86 sc a γ| ≤ o
  neg_le : ∀ γ (X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)), MatrixLinearNs1134 X → ∀ B : WittSubspaceNs122, norm_integral_eq_of_measurable_lem (B.top w.W) ^ 2 ≤ sc.T ^ 2 →
    -sumDef_86 sc a γ - o ≤ tensorLiouvilleDef_126 (part γ X) (B.mvpoly_poly_eq_lem_14 w.W)
  gram : ∀ γ (X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)), MatrixLinearNs1134 X → |norm_integral_eq_of_measurable_lem (part γ X) ^ 2 - IsSumEqPred42 sc a γ| ≤ o
  finrank_abs_zmod_eq_lem : ∀ γ (X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)), MatrixLinearNs1134 X →
    norm_integral_eq_of_measurable_lem (part γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1

private theorem artin_galois_eq_zero_lem_200 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : sumIntegralDef n 0 b = 0 := by
  simp [sumIntegralDef]

private theorem artin_galois_eq_zero_lem_534 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) : sumIntegralDef n b 0 = 0 := by
  simp [sumIntegralDef]

private theorem artin_galois_eq_zero_lem_376 (n : ℕ) : IsPrimeSumIntegralNeZeroPred n 0 = 0 := by
  simp [IsPrimeSumIntegralNeZeroPred]

private theorem artin_galois_eq_lem_10236 (n : ℕ) (b : ℕ → ℝ → ℝ≥0) (h : ∀ m μ, b m μ = 0 ∨ b m μ = 1) :
    sumIntegralDef n b b = IsPrimeSumIntegralNeZeroPred n b := by
  unfold sumIntegralDef IsPrimeSumIntegralNeZeroPred
  refine Finset.sum_congr rfl fun m _ => ?_
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  rcases h m μ with h | h <;> simp [h]

private theorem artin_galois_eq_lem_1678 (sc : CoreArithmeticNs3364) {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (matrix_linear_le_lem_662 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) (γ : ν) : IsSumEqPred42 sc a γ = sumDef_86 sc a γ := by
  classical
  have hg : ∀ τ' τ'', sumIntegralDef sc.n (a (γ, τ')) (a (γ, τ'')) =
      if τ'' = β then (if τ' = β then IsPrimeSumIntegralNeZeroPred sc.n (a (γ, β)) else 0) else 0 := by
    intro τ' τ''
    split_ifs with h h'
    · rw [h, h', artin_galois_eq_lem_10236 _ _ (matrix_linear_le_lem_662 γ)]
    · rw [hβ γ τ' h', artin_galois_eq_zero_lem_200]
    · rw [hβ γ τ'' h, artin_galois_eq_zero_lem_534]
  unfold IsSumEqPred42 sumDef_86
  simp_rw [hg]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_eq_single β (fun b _ hb =>  by rw [hβ γ b hb, artin_galois_eq_zero_lem_376])
    (fun h => absurd (Finset.mem_univ _) h)]

variable {w} {sc : CoreArithmeticNs3364} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}

def ConvexMeasureNs1988.IsConvexMeasureExistsPred2 (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a o) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun γ => Λ.part γ (X γ)

theorem ConvexMeasureNs1988.artin_galois_eq_lem_7010 (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a o) {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : ∀ γ, MatrixLinearNs1134 (X γ)) :
    w.ArtinGaloisNs2986 sc a (fun γ => w.artinGaloisDef_1058 1 (X γ)) (Λ.IsConvexMeasureExistsPred2 X) :=
  Λ.prop_fld_2346 X hX

theorem ConvexMeasureNs1988.card_abs_sum_le_lem_30 (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a o) (β : L ≃ₐ[ℚ] L) (hβ : ∀ γ τ', τ' ≠ β → a (γ, τ') = 0)
    (matrix_linear_le_lem_662 : ∀ γ m μ, a (γ, β) m μ = 0 ∨ a (γ, β) m μ = 1) {X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)}
    (hX : MatrixLinearNs1134 (fun t γ => X γ t)) :
    |norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 - ∑ γ, sumDef_86 sc a γ| ≤ Fintype.card ν * o := by
  obtain ⟨hU, hI⟩ := convex_measure_iff_lem_316.mp hX
  have hx : ∀ γ, ConvexMeasureConeNs14 (Λ.part γ (X γ)) ∧ MatrixLinearNs370.ConvexMeasureConeNs2 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.coreArithmeticDef_824 γ (X γ) (hU γ), Λ.fix γ (X γ) (hU γ)⟩
  have hn : norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 = ∑ γ, norm_integral_eq_of_measurable_lem (Λ.part γ (X γ)) ^ 2 :=
    (IsMvpolyPolyEqPred34 (h := w.toConvexMeasureReductionNs) hI hx hx).2.1
  have hg : ∀ γ, IsSumEqPred42 sc a γ = sumDef_86 sc a γ := artin_galois_eq_lem_1678 sc β hβ matrix_linear_le_lem_662
  rw [hn, ← Finset.sum_sub_distrib]
  calc |∑ γ, (norm_integral_eq_of_measurable_lem (Λ.part γ (X γ)) ^ 2 - sumDef_86 sc a γ)|
      ≤ ∑ γ, |norm_integral_eq_of_measurable_lem (Λ.part γ (X γ)) ^ 2 - sumDef_86 sc a γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h_sum_hyp_148 : ν, o := Finset.sum_le_sum fun γ _ => by rw [← hg γ]; exact Λ.gram γ (X γ) (hU γ)
    _ = Fintype.card ν * o := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable (w)

structure ArtinGaloisNs2060 (prop_fld_1632 : CoreArithmeticNs3364) (σ : L ≃ₐ[ℚ] L) (κ : Type) (IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0) (β c : ℝ) where
  IsPolyLtPred : ∀ (α : κ) (N : ℕ) [NeZero N], prop_fld_1632.Y ^ prop_fld_1632.n * (β * prop_fld_1632.T) ^ c ≤ N →
    (Fintype.card w.D : ℝ) * Real.log N ≤ prop_fld_1632.T → w.ConvexMeasureNs1206 prop_fld_1632 σ N (IsComplexAnalyticMemPred2 α)

variable {w}

def ArtinGaloisNs2060.ConvexMeasureNs1540 {prop_fld_1632 : CoreArithmeticNs3364} {σ : L ≃ₐ[ℚ] L} {κ : Type} {IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (_U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ IsComplexAnalyticMemPred2 β c) (N : κ → ℕ) : Prop :=
  ∀ α, N α ≠ 0 ∧ prop_fld_1632.Y ^ prop_fld_1632.n * (β * prop_fld_1632.T) ^ c ≤ N α ∧ (Fintype.card w.D : ℝ) * Real.log (N α) ≤ prop_fld_1632.T

def ArtinGaloisNs2060.artinGaloisDef_1594 {prop_fld_1632 : CoreArithmeticNs3364} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] {IsComplexAnalyticMemPred2 : κ → ℕ → ℝ → ℝ≥0} {β c : ℝ}
    (U : w.ArtinGaloisNs2060 prop_fld_1632 σ κ IsComplexAnalyticMemPred2 β c) (N : κ → ℕ) (hN : U.ConvexMeasureNs1540 N) (X : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 Finset.univ fun α =>
    haveI : NeZero (N α) := ⟨(hN α).1⟩
    (U.IsPolyLtPred α (N α) (hN α).2.1 (hN α).2.2).Y (X α)

end CombinatoricsGraphNs232

end AnalyticZeroFree.Field.Quantitative
