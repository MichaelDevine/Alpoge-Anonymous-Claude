module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisMemPart9
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.CoreArithmetic.FieldRingArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_inj_lem_20 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {matrix_linear_eq_lem_3834 : ℝ}
    (Λ : w.ConvexMeasureNs1988 sc ν AlgebraicNumbers a matrix_linear_eq_lem_3834) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) (hinj : Function.Injective pos)
    (hpos : ∀ α, K.IsLogCardNeZeroPred2 (AlgebraicNumbers (pos α))) (ω : ℕ) [NeZero ω] (W : κ → towerBound → convexMeasureDef_696 w.D ω)
    (h_le_hyp_4652 : MatrixLinearNs1134 (fun o => ((fun γ => X γ o), (fun α => W α o)))) :
    tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 hpos) fun α => X (pos α)))
             (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 (IsArtinGaloisPropPred70 w X pos W))) =
      tensorLiouvilleDef_126 (w.primeDef_126 p (K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 hpos) (artinGaloisDef_1612 w X pos W)))
        (w.primeDef_126 p (Λ.IsConvexMeasureExistsPred2 X)) := by
  classical
  obtain ⟨h_step_hyp_11428, h_prod_eq_hyp_8, h_step_hyp_26658⟩ := convex_measure_iff_lem_102.mp h_le_hyp_4652
  have h_det_hyp_82 : ∀ γ, MatrixLinearNs1134 (X γ) := (convex_measure_iff_lem_316.mp h_step_hyp_11428).1
  let h_eq_hyp_3276 : (κ → convexMeasureDef_696 w.D ω) → ∀ γ, convexMeasureDef_696 w.D (AlgebraicNumbers γ) := fun u γ =>
    if h : ∃ α, pos α = γ then zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (AlgebraicNumbers γ) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (u h.choose)) else 0
  obtain ⟨g, hg, h_mem_hyp_906⟩ := combinatorics_graph_eq_lem_4516 h_step_hyp_11428 h_step_hyp_26658 fun u => Equiv.addRight (h_eq_hyp_3276 u)
  have h_eq_hyp_3916 : ∀ γ, convex_measure_eq_lem_1760 g (X γ) = IsArtinGaloisPropPred70 w X pos W γ := by
    intro γ
    funext o
    have h1 : convex_measure_eq_lem_1760 g (X γ) o = X γ o + h_eq_hyp_3276 (fun α => W α o) γ := congrFun (congrFun hg o) γ
    rw [h1]
    unfold IsArtinGaloisPropPred70
    simp only [h_eq_hyp_3276]
    split_ifs with h
    · rfl
    · exact add_zero _
  have h_nat_deg_le_hyp_114 : ∀ α, convex_measure_eq_lem_1760 g (W α) = W α := fun α => by
    funext o
    exact congrFun (congrFun h_mem_hyp_906 o) α
  have h_eq_hyp_1210 : ∀ α, convex_measure_eq_lem_1760 g (artinGaloisDef_1612 w X pos W α) = X (pos α) := by
    intro α
    funext o
    have hex : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    have hch : hex.choose = α := hinj hex.choose_spec
    have h1 : X (pos α) (g.1.symm o) = coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X (pos α) o) (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (W α o)) := by
      have h := congrFun (h_eq_hyp_3916 (pos α)) o
      rw [show IsArtinGaloisPropPred70 w X pos W (pos α) = w.zmodDef_188 1 (X (pos α)) (w.artinGaloisDef_1058 1 (W α)) by
        unfold IsArtinGaloisPropPred70; rw [dif_pos hex, hch]] at h
      exact h
    have h2 : W α (g.1.symm o) = W α o := congrFun (h_nat_deg_le_hyp_114 α) o
    show coreArithmeticDef_818 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X (pos α) (g.1.symm o)) (-core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (W α (g.1.symm o))) = X (pos α) o
    rw [h1, h2]
    simp only [coreArithmeticDef_818]
    rw [add_assoc, ← combinatorics_graph_eq_lem_3650, add_neg_cancel, core_arithmetic_eq_zero_lem_828, add_zero]
  have hUf : ∀ α, MatrixLinearNs1134 (artinGaloisDef_1612 w X pos W α) := by
    intro α
    have h : convex_measure_eq_lem_1760 g⁻¹ (X (pos α)) = artinGaloisDef_1612 w X pos W α := by
      rw [← h_eq_hyp_1210 α]
      funext o
      simp [convex_measure_eq_lem_1760, Equiv.Perm.inv_def]
    rw [← h]
    exact (h_det_hyp_82 (pos α)).convex_measure_eq_lem_1760 g⁻¹
  have hu : g • K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 hpos) (artinGaloisDef_1612 w X pos W) =
      K.U.artinGaloisDef_1594 (fun α => AlgebraicNumbers (pos α)) (K.artin_galois_prop_lem_2710 hpos) fun α => X (pos α) := by
    simp only [CombinatoricsGraphNs232.ArtinGaloisNs2060.artinGaloisDef_1594, abs_eq_lem_178]
    congr 1
    funext α
    rw [CombinatoricsGraphNs232.ArtinGaloisNs814.eqv _ g _ (hUf α), h_eq_hyp_1210 α]
  have core_arithmetic_eq_lem_15176 : g • Λ.IsConvexMeasureExistsPred2 X = Λ.IsConvexMeasureExistsPred2 (IsArtinGaloisPropPred70 w X pos W) := by
    simp only [CombinatoricsGraphNs232.ConvexMeasureNs1988.IsConvexMeasureExistsPred2, abs_eq_lem_178]
    congr 1
    funext γ
    rw [Λ.eqv γ g (X γ) (h_det_hyp_82 γ), h_eq_hyp_3916 γ]
  rw [← hu, ← core_arithmetic_eq_lem_15176, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureReductionNs.convex_measure_eq_lem_7158, ConvexMeasureReductionNs.convex_measure_eq_lem_7158, ConvexMeasureNs210.convex_measure_eq_lem_6266]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
