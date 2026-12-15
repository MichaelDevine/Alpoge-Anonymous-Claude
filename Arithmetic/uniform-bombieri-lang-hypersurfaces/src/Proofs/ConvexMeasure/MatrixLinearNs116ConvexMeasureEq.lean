import Proofs.PolynomialRings.MatrixLinearNs896Cone2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs896
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {ι : Type} [Fintype ι] {W : ι → X → ℂ}

theorem convex_measure_eq_lem_418 {k : ℕ} (hW : ∀ i, U.MatrixLinearNs1264 (W i)) (A : (ι → ℂ) →ₗ[ℂ] Fin k → ℂ) (j : Fin k) :
    U.MatrixLinearNs1264 fun x => A (fun i => W i x) j := by
  classical
  refine polynomial_rings_eq_lem_742 (sum_eq_lem_1558 (s := Finset.univ) fun i _ =>
    polynomial_rings_eq_lem_1782 (hW i) (polynomial_rings_eq_lem_2060 (A (Pi.single i 1) j))) fun x _ => ?_
  have h : (fun i => W i x) = ∑ i, W i x • (Pi.single i 1 : ι → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp only [h, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem mvpoly_poly_exists_lem_122 (sh : IsMvpolyPolyDerivNeZeroPred) (al : Algebraic2) (hU : U.IsMatrixLinearEqPred1430) (hW : ∀ i, U.MatrixLinearNs1264 (W i)) {a : ι}
    {b : Fin n → ι} (hi : U.Indep (W ∘ b) (W a)) : ∃ (A : (ι → ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ) (C : ℝ),
      U.Indep (fun (j : Fin n) x => A (fun i => W i x) j.succ) (fun x => A (fun i => W i x) 0) ∧
        ∀ x ∈ U.Ω, ‖fun i => W i x‖ ≤ C * ‖A fun i => W i x‖ := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨k, A, C, hA, hC, hk⟩ := norm_exists_of_mvpoly_poly_lem_14 (Z := cone_2 U W) ⟨_, x₀, hx₀, 0, rfl⟩
    (mvpoly_poly_eq_zero_lem_64 sh hU fun i => (hW i).1)
  have h₁ : n + 1 ≤ k := hk (n + 1) (Fin.cons a b)
    ((polynomial_rings_iff_lem_482 W (LinearMap.funLeft ℂ ℂ (Fin.cons a b : Fin (n + 1) → ι))).2 hi)
  have h₂ : ¬ n + 2 ≤ k := fun hle => by
    have hA' : MatrixLinearNs2034 (cone_2 U W) (LinearMap.funLeft ℂ ℂ (Fin.castLE hle) ∘ₗ A) :=
      hA.comp (Fin.castLE_injective hle)
    exact (al n X U _ hU (convex_measure_eq_lem_418 hW _ 0)).1 _ (fun j => convex_measure_eq_lem_418 hW _ j.succ)
      ((polynomial_rings_iff_lem_482 W _).1 hA')
  obtain rfl : k = n + 1 := by omega
  exact ⟨A, C, (polynomial_rings_iff_lem_482 W A).1 hA, fun x hx => norm_le_lem_472 hC hx⟩

private theorem norm_eq_lem_348 {y : Fin (n + 1) → ℂ} {t : Fin n → ℂ} (h : y 0 ≠ 0)
    (ht : ∀ j, t j = y j.succ / y 0) : ‖y 0‖ ^ 2 * (1 + matrixNormSumDef t) = matrixNormSumDef y := by
  have h₀ : ‖y 0‖ ≠ 0 := norm_ne_zero_iff.2 h
  simp only [matrixNormSumDef, Fin.sum_univ_succ, mul_add, mul_one, Finset.mul_sum, ht, norm_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by field_simp

private theorem norm_sum_le_lem_44 {κ : Type} [Fintype κ] {v : ι → ℂ} {w : κ → ℂ} {C : ℝ} (h : ‖v‖ ≤ C * ‖w‖) :
    matrixNormSumDef v ≤ Fintype.card ι * C ^ 2 * matrixNormSumDef w :=
  calc matrixNormSumDef v ≤ Fintype.card ι * ‖v‖ ^ 2 := norm_sum_le_lem_158 v
    _ ≤ Fintype.card ι * (C * ‖w‖) ^ 2 := by gcongr
    _ = Fintype.card ι * C ^ 2 * ‖w‖ ^ 2 := by ring
    _ ≤ Fintype.card ι * C ^ 2 * matrixNormSumDef w := by gcongr; exact norm_le_lem_1186 w

end MatrixLinearNs896

theorem convex_measure_eq_lem_3820 : IsPolynomialRingsEqPred1252 := by
  intro sh _ al re n X _ U ι _ W a b hU hW hi
  obtain ⟨A, C, hA, hC⟩ := MatrixLinearNs896.mvpoly_poly_exists_lem_122 sh al hU hW hi
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨V, J, hV, h⟩ := (re n X U (fun _ => 1) hU (polynomial_rings_eq_lem_2060 1) ⟨x₀, hx₀, one_ne_zero⟩).2 _ _
    (fun j => MatrixLinearNs896.convex_measure_eq_lem_418 hW A j.succ) (MatrixLinearNs896.convex_measure_eq_lem_418 hW A 0) hA
  refine ⟨V, J, _, Fintype.card ι * C ^ 2 + Fintype.card (Fin (n + 1)) * ‖A.toContinuousLinearMap‖ ^ 2, hV,
    MatrixLinearNs896.convex_measure_eq_lem_418 hW A 0, fun x hx => ?_⟩
  obtain ⟨-, h₀, hp⟩ := h x hx
  rw [MatrixLinearNs896.norm_eq_lem_348 h₀ hp]
  have h₁ := MatrixLinearNs896.norm_sum_le_lem_44 (hC x (convex_measure_subset_lem_22 hV hx))
  have h₂ := MatrixLinearNs896.norm_sum_le_lem_44 (A.toContinuousLinearMap.le_opNorm fun i => W i x)
  refine ⟨h₀, h₁.trans ?_, h₂.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (polynomial_rings_le_lem_1180 _)
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (polynomial_rings_le_lem_1180 _)

end Arithmetic2.MilnorWood.MatrixLinearNs116
