module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8
public import Proofs.ConvexMeasure.ConvexMeasureNs2132ArtinGaloisLe
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs1650DerivNormEqPart2

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560.MatrixLinearFrameNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

section Frame
variable {R : Type} [CommRing R]

private def IsMatrixSumMatrixLtPred (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun l =>
    if h : l < r + 1 then ∑ k, M ⟨l, h⟩ k • Finsupp.single (k : ℕ) (1 : R) else Finsupp.single l 1

private theorem sum_eq_of_matrix_lem_60 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (l : Fin (r + 1)) :
    IsMatrixSumMatrixLtPred M (Finsupp.single (l : ℕ) 1) = ∑ k, M l k • Finsupp.single (k : ℕ) (1 : R) := by
  simp only [IsMatrixSumMatrixLtPred, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rfl
  · exact absurd l.isLt h

private theorem matrix_linear_eq_of_matrix_lem_428 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) {l : ℕ} (hl : r + 1 ≤ l) :
    IsMatrixSumMatrixLtPred M (Finsupp.single l 1) = Finsupp.single l (1 : R) := by
  simp only [IsMatrixSumMatrixLtPred, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · exact absurd hl (not_le.2 h)
  · rfl

private theorem matrix_linear_eq_of_matrix_lem_148 (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    IsMatrixSumMatrixLtPred A ∘ₗ IsMatrixSumMatrixLtPred B = IsMatrixSumMatrixLtPred (B * A) := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [sum_eq_of_matrix_lem_60, sum_eq_of_matrix_lem_60, map_sum]
    simp only [map_smul, sum_eq_of_matrix_lem_60, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  · rw [matrix_linear_eq_of_matrix_lem_428 _ (not_lt.1 hl), matrix_linear_eq_of_matrix_lem_428 _ (not_lt.1 hl), matrix_linear_eq_of_matrix_lem_428 _ (not_lt.1 hl)]

private theorem matrix_exists_lem_30 : IsMatrixSumMatrixLtPred (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [sum_eq_of_matrix_lem_60]
    simp [Matrix.one_apply]
  · exact matrix_linear_eq_of_matrix_lem_428 _ (not_lt.1 hl)

end Frame

private def finPlaceAbsDef (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) : MatrixLinearNs806 p 0 :=
  ⟨LinearEquiv.ofLinearMap (IsMatrixSumMatrixLtPred C) (IsMatrixSumMatrixLtPred C⁻¹)
      (by rw [matrix_linear_eq_of_matrix_lem_148, Matrix.nonsing_inv_mul _ hC, matrix_exists_lem_30])
      (by rw [matrix_linear_eq_of_matrix_lem_148, Matrix.mul_nonsing_inv _ hC, matrix_exists_lem_30]),
    Filter.eventually_atTop.2 ⟨r + 1, fun _ hn => matrix_linear_eq_of_matrix_lem_428 C hn⟩⟩

omit [Fact p.Prime] in
private theorem sum_eq_of_matrix_det_lem_18 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) : MatrixLinearNs370.matrix_linear_exists_lem (finPlaceAbsDef C hC) l = ∑ k, C l k • (convexMeasureDef_40 (k : ℕ) : IsSubmoduleIffPred42 p 0) :=
  sum_eq_of_matrix_lem_60 C l

omit [Fact p.Prime] in
private theorem sum_mem_lem_544 {κ : Type} (s : Finset κ) (f : κ → IsSubmoduleIffPred42 p 0) (ω : towerBound) :
    polynomial_rings_iff_lem_218 ι (∑ k ∈ s, f k) ω = ∑ k ∈ s, polynomial_rings_iff_lem_218 ι (f k) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_rings_iff_lem_218, sum_eq_lem_32]
  | insert a s ha ih =>
    simp only [polynomial_rings_iff_lem_218] at ih ⊢
    simp only [Finset.sum_insert ha, zmod_eq_lem_1160, ih]

omit [Fact p.Prime] in
private theorem matrix_linear_eq_of_matrix_det_lem_150 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) (ω : towerBound) : polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (finPlaceAbsDef C hC) l) ω = (C *ᵥ val_iff_lem_8 (p := p) ι r ω) l := by
  rw [sum_eq_of_matrix_det_lem_18, sum_mem_lem_544]
  simp only [Matrix.mulVec, dotProduct, ConvexMeasureNs560.val_iff_lem_8]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [polynomial_rings_iff_lem_218, norm_eq_lem_112]

omit [Fact p.Prime] in
private theorem matrix_linear_eq_of_matrix_det_lem_4 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) :
    MatrixLinearNs1650.prod_eq_lem_8 (finPlaceAbsDef C hC) (fun _ : Fin (r + 1) => 1) = low p 0 (r + 1) := by
  have hln : ∀ a : IsSubmoduleIffPred42 p 0, mvpolyPolyDef_42 a 1 = Submodule.span _ {a} := fun a => by simp [mvpolyPolyDef_42]
  simp only [MatrixLinearNs1650.prod_eq_lem_8, hln]
  rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range, low, Finsupp.supported_eq_span_single]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    dsimp only
    rw [sum_eq_of_matrix_det_lem_18]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k : ℕ), k.isLt, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have e : Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)) = ∑ l, C⁻¹ i l • MatrixLinearNs370.matrix_linear_exists_lem (finPlaceAbsDef C hC) l := by
      have h := congrArg (fun f => f (Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)))) (matrix_linear_eq_of_matrix_lem_148 C C⁻¹)
      simp only [LinearMap.comp_apply, Matrix.nonsing_inv_mul _ hC, matrix_exists_lem_30, LinearMap.id_apply] at h
      rw [← h, sum_eq_of_matrix_lem_60, map_sum]
      simp only [map_smul]
      rfl
    dsimp only
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem matrix_linear_eq_of_matrix_det_lem_96 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))} (hC : IsUnit C.det) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S 1 (artinGaloisDef_1596 r 1 (artinGaloisDef_1432 U)) (fun ω => C *ᵥ val_iff_lem_8 (p := p) ι r ω) =
      (r : ℝ≥0) • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
  have hF : (fun ω => C *ᵥ val_iff_lem_8 (p := p) ι r ω) =
      fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (finPlaceAbsDef C hC) l) ω := by
    funext ω l
    exact (matrix_linear_eq_of_matrix_det_lem_150 C hC l ω).symm
  have hU : MatrixLinearNs1134 fun ω (l : Fin (r + 1)) => polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (finPlaceAbsDef C hC) l) ω :=
    matrix_linear_eq_of_zmod_lem_106 (finPlaceAbsDef C hC) (r + 1)
  have hV : artinGaloisDef_1596 r 1 (artinGaloisDef_1432 U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U) := by
    funext i k μ
    simp [artinGaloisDef_1596, nsmul_eq_mul]
  have hst : ∀ _ : Fin (r + 1), AnalyticZeroFree.ConvexMeasureNs1910 1 (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) := fun _ =>
    AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [hF, hV, AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_190 S hst _ hU, ← matrix_linear_eq_of_matrix_det_lem_4 C hC, S.matrix_linear_exists_lem_846 h_step_hyp_7150.pf (fun _ => le_rfl)]
  congr 1
  simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, WittSubspaceNs1120.deriv_norm_eq_zero_of_supp_lem]
  refine convex_measure_eq_lem_5068 fun α _ => ?_
  have hc : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by simpa using AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_mem_lem_494 (p := p) hUI 1
  simp [AnalyticZeroFree.primeZmodDef_20, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hc]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560.MatrixLinearFrameNs
