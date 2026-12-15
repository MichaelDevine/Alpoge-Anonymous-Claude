module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic2646
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs604
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_mem_lem_710 (w : CombinatoricsGraphNs232 L) (B : WittSubspaceNs122) : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) 0 := by
  rw [(artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs B).polynomial_rings_iff_lem_330]; simp

theorem artin_galois_prop_lem_980 (w : CombinatoricsGraphNs232 L) (B : WittSubspaceNs122) (l : List w.W.M.F)
    (h : ∀ x ∈ l, FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) x) :
    FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => simpa using artin_galois_mem_lem_710 w B
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact artin_galois_prop_lem_1184 w.toConvexMeasureReductionNs B (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem artin_galois_prop_lem_174 (w : CombinatoricsGraphNs232 L) (B : WittSubspaceNs122) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (u i)) : FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  exact artin_galois_prop_lem_980 w B _ fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h i

theorem artin_galois_eq_zero_lem_366 (w : CombinatoricsGraphNs232 L) (B : WittSubspaceNs122) (l : List w.W.M.F)
    (h : ∀ x ∈ l, FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) x) (h0 : ∀ x ∈ l, tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) x = 0) :
    tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (l.foldr (· ⊞₂ ·) 0) = 0 := by
  have h_eq_hyp_3362 := (artin_galois_eq_lem_10388 w.toConvexMeasureReductionNs B).symm
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl := artin_galois_prop_lem_980 w B l fun x hx => h x (by simp [hx])
    simp only [List.foldr_cons]
    rw [h_eq_hyp_3362.convex_measure_eq_lem_5946 (h a (by simp)).symm hl.symm, h0 a (by simp),
      ih (fun x hx => h x (by simp [hx])) (fun x hx => h0 x (by simp [hx])), add_zero]

theorem artin_galois_eq_zero_lem_618 (w : CombinatoricsGraphNs232 L) (B : WittSubspaceNs122) {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (u i)) (h0 : ∀ i, tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (u i) = 0) :
    tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (core_arithmetic_prop_lem_1546 s u) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  refine artin_galois_eq_zero_lem_366 w B _ (fun x hx => ?_) fun x hx => ?_ <;>
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    first | exact h i | exact h0 i

theorem artin_galois_prop_lem_1876 {w : CombinatoricsGraphNs232 L} {c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.ConvexMeasureNs1540 N) (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (hL : MatrixLinearNs1134 (fun o α => CoreArithmeticNs428 α o)) (α : κ) (B : WittSubspaceNs122)
    (hB : B.Is (CoreArithmeticNs428 α)) (hoff : B.IsConvexMeasureLePred66 (fun o (β : {β // β ≠ α}) => CoreArithmeticNs428 β o)) :
    FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428) := by
  haveI := w.toConvexMeasureReductionNs.toExt.artin_galois_eq_lem_1964
  obtain ⟨hu, -⟩ := convex_measure_iff_lem_316.1 hL
  obtain ⟨Λ, matrix_linear_exists_lem_288, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428 = core_arithmetic_prop_lem_1546 Finset.univ fun γ => Λ.part γ (CoreArithmeticNs428 γ) := (matrix_linear_exists_lem_288 CoreArithmeticNs428 hL).symm
  rw [e]
  refine artin_galois_prop_lem_174 w B _ _ fun γ => ?_
  by_cases hγ : γ = α
  · subst hγ
    exact artin_galois_eq_lem_4182 w.toConvexMeasureReductionNs B (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB (Λ.fix γ _ (hu γ)))
  · have core_arithmetic_eq_lem_15176 : B.IsConvexMeasureLePred66 (CoreArithmeticNs428 γ) := by
      refine ⟨hoff.1.comp (fun t => t ⟨γ, hγ⟩), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this ⟨γ, hγ⟩
    exact (convex_measure_eq_lem_5446 w.toConvexMeasureReductionNs B (Λ.coreArithmeticDef_824 γ _ (hu γ)) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (Λ.fix γ _ (hu γ)) core_arithmetic_eq_lem_15176)).1

theorem artin_galois_eq_lem_8152 {w : CombinatoricsGraphNs232 L} {c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (N : κ → ℕ) [∀ α, NeZero (N α)]
    (hN : K.U.ConvexMeasureNs1540 N) (CoreArithmeticNs428 : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (hL : MatrixLinearNs1134 (fun o α => CoreArithmeticNs428 α o)) (B : WittSubspaceNs122)
    (hoff : B.IsConvexMeasureLePred66 (fun o α => CoreArithmeticNs428 α o)) :
    FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428) ∧ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428) = 0 := by
  haveI := w.toConvexMeasureReductionNs.toExt.artin_galois_eq_lem_1964
  obtain ⟨hu, -⟩ := convex_measure_iff_lem_316.1 hL
  obtain ⟨Λ, matrix_linear_exists_lem_288, -⟩ := K.good κ N id Function.injective_id hN
  have e : K.U.artinGaloisDef_1594 N hN CoreArithmeticNs428 = core_arithmetic_prop_lem_1546 Finset.univ fun γ => Λ.part γ (CoreArithmeticNs428 γ) := (matrix_linear_exists_lem_288 CoreArithmeticNs428 hL).symm
  have hk : ∀ γ, FilteredRingGrading.WittSubspacePointsNs4 (B.top w.W) (B.mvpoly_poly_eq_lem_14 w.W) (Λ.part γ (CoreArithmeticNs428 γ)) ∧ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 w.W) (Λ.part γ (CoreArithmeticNs428 γ)) = 0 := by
    intro γ
    have core_arithmetic_eq_lem_15176 : B.IsConvexMeasureLePred66 (CoreArithmeticNs428 γ) := by
      refine ⟨hoff.1.comp (fun t => t γ), fun x y hxy => ?_⟩
      have := hoff.2 hxy
      simp only [Setoid.ker_def] at this ⊢
      exact congrFun this γ
    have h3 := convex_measure_eq_lem_5446 w.toConvexMeasureReductionNs B (Λ.coreArithmeticDef_824 γ _ (hu γ)) (ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (Λ.fix γ _ (hu γ)) core_arithmetic_eq_lem_15176)
    exact ⟨h3.1, h3.2.2⟩
  rw [e]
  exact ⟨artin_galois_prop_lem_174 w B _ _ fun γ => (hk γ).1,
    artin_galois_eq_zero_lem_618 w B _ _ (fun γ => (hk γ).1) fun γ => (hk γ).2⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs604
