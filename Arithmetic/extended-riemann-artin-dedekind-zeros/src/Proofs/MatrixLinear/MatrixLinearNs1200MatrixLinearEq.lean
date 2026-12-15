module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1200
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

private theorem matrix_linear_eq_of_zmod_lem_60 {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (k : ℕ) {E : towerBound → ZMod (p ^ 1)} (hE : MatrixLinearNs1134 E) :
    AnalyticZeroFree.primeZmodDef_20 S 1 (k • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 γ) E = (k : ℝ≥0) • S.G γ 1 1 E := by
  unfold AnalyticZeroFree.primeZmodDef_20
  rw [Finset.range_one, convex_measure_mem_lem_64]
  have h1 : (k • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 γ) 0 - (k • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 γ) (0 + 1) = (k : ℝ≥0) • γ := by
    funext μ
    simp [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, nsmul_eq_mul]
  have h2 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((k : ℝ≥0) • γ) = (k : ℝ≥0) • γ := by
    funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, hγ.2 μ hμ]
  rw [h1, h2]
  exact S.matrix_linear_eq_lem_7334 hγ _ le_rfl hE

omit [Fact p.Prime] in
private theorem matrix_linear_le_lem_1298 {a : IsSubmoduleIffPred42 p 0} {d : ℕ} (ha : a ∈ PlacedTensorLiouville.MatrixLinearNs1650.low p 0 d) :
    PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42 a 1 ≤ PlacedTensorLiouville.MatrixLinearNs1650.low p 0 d := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [Fact p.Prime] in
private theorem supp_mem_lem_12 {l d : ℕ} (h : l < d) : (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0) ∈ PlacedTensorLiouville.MatrixLinearNs1650.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem matrix_linear_eq_of_zmod_lem_84 {γ : ℝ → ℝ≥0} (hγ : CombinatoricsGraphNs812 p γ) (k : Fin (r + 1) → ℕ) (A : Fin (r + 1) → IsSubmoduleIffPred42 p 0)
    (hA : ∀ α, IsPrimeIffPred22 (A α)) (E : towerBound → Fin (r + 1) → ZMod (p ^ 1))
    (hE : ∀ α, (fun ω => E ω α) = polynomial_rings_iff_lem_218 ι (A α)) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S 1 (fun α => k α • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 γ) E =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (k α : ℝ≥0) • S.IsMatrixLinearExistsPred640 γ ι (PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42 (A α) 1) := by
  unfold AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem
  congr 1
  funext α
  have h_eq_hyp_4118 : MatrixLinearNs1134 fun ω => E ω α := by
    rw [hE α]
    exact matrix_linear_eq_lem_4522 (hA α)
  rw [matrix_linear_eq_of_zmod_lem_60 S hγ _ h_eq_hyp_4118, S.matrix_linear_eq_lem_13140 hγ (hA α) le_rfl, hE α]

private theorem matrix_linear_eq_lem_12532 (l : ℕ) : IsPrimeIffPred22 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p 0) := by
  rw [matrix_linear_iff_lem_298]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [zmodZmodDef_66, zmodZmodDef_58] at h1

private def primeSumZmodDef_6 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : IsSubmoduleIffPred42 p 0 :=
  ∑ l : Fin (r + 1), (matrixDef_820 r (v : ZMod (p ^ (0 + 1))) α l) • (convexMeasureDef_40 (l : ℕ) : IsSubmoduleIffPred42 p 0)

omit [Fact p.Prime] in
private theorem matrix_linear_ne_lem_94 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (primeSumZmodDef_6 (p := p) r v α) (α : ℕ) = 1 := by
  unfold primeSumZmodDef_6
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixDef_820]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem matrix_linear_eq_lem_12900 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : IsPrimeIffPred22 (primeSumZmodDef_6 (p := p) r v α) := by
  rw [matrix_linear_iff_lem_298]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [zmodZmodDef_66, Finsupp.mapRange_apply, matrix_linear_ne_lem_94, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [zmodZmodDef_58] at h1

omit [Fact p.Prime] in
private theorem matrix_linear_prop_lem_764 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    primeSumZmodDef_6 (p := p) r v α ∈ PlacedTensorLiouville.MatrixLinearNs1650.low p 0 (r + 1) := by
  unfold primeSumZmodDef_6
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (supp_mem_lem_12 l.2)

omit [Fact p.Prime] in
private theorem zmod_eq_lem_390 (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => sumDef_528 (v : ZMod (p ^ 1)) (val_iff_lem_8 ι r ω) α) = polynomial_rings_iff_lem_218 ι (primeSumZmodDef_6 (p := p) r v α) := by
  funext ω
  unfold primeSumZmodDef_6 polynomial_rings_iff_lem_218
  rw [MatrixLinearNs2036.sum_mem_lem_1086]
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, sumDef_528, Matrix.mulVec, dotProduct, ConvexMeasureNs560.val_iff_lem_8]

theorem matrix_linear_exists_lem_164 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (v : Node2) :
    ∃ (c : Fin (r + 1) → ℝ≥0) (N : Fin (r + 1) → CoreArithmeticNs3798 p 0), (∀ i, N i ≤ low p 0 (r + 1)) ∧
      IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v = core_arithmetic_prop_lem_1546 Finset.univ fun i => c i • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (N i) := by
  have hγ : CombinatoricsGraphNs812 p (artinGaloisDef_1432 U) := convex_measure_eq_of_measurable_lem_10 hUo.measurableSet hUI
  cases v with
  | none =>
    refine ⟨fun α => ((r - (Fin.rev α : ℕ) : ℕ) : ℝ≥0), fun α => PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42 (convexMeasureDef_40 (α : ℕ)) 1,
      fun α => matrix_linear_le_lem_1298 (supp_mem_lem_12 α.2), ?_⟩
    exact matrix_linear_eq_of_zmod_lem_84 S hγ (fun α => r - (Fin.rev α : ℕ)) (fun α => convexMeasureDef_40 (α : ℕ))
      (fun α => matrix_linear_eq_lem_12532 α) (val_iff_lem_8 ι r) (fun α => rfl)
  | some v =>
    refine ⟨fun α => ((r - (α : ℕ) : ℕ) : ℝ≥0), fun α => PlacedTensorLiouville.MatrixLinearNs1650.mvpolyPolyDef_42 (primeSumZmodDef_6 r v α) 1,
      fun α => matrix_linear_le_lem_1298 (matrix_linear_prop_lem_764 r v α), ?_⟩
    exact matrix_linear_eq_of_zmod_lem_84 S hγ (fun α => r - (α : ℕ)) (primeSumZmodDef_6 r v) (matrix_linear_eq_lem_12900 r v) _ (zmod_eq_lem_390 v)

end ArtinDedekindLSeries.ConvexMeasureNs188.MatrixLinearNs1200
