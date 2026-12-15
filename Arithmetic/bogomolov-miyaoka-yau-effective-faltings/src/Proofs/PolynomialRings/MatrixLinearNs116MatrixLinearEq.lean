import Proofs.PolynomialRings.MatrixLinearNs116MatrixLinear2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1866

private theorem matrix_linear_eq_of_mvpoly_poly_lem_282 {n : ℕ} {X : Type} (U : MatrixLinearNs626 X (n + 1)) (L : Space2 (n + 1) × Space2 (n + 1))
    (s : Space2 1) : MvPolynomial.eval s (U.poly_eq_lem_2 L).Δ = MvPolynomial.eval (L.1 + s 0 • L.2) U.Δ := by
  simp only [MatrixLinearNs626.poly_eq_lem_2, MvPolynomial.aeval_eq_bind₁]
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  simp only [RingHom.coe_coe]
  rw [MvPolynomial.aeval_bind₁]
  congr 2
  funext i
  simp [mul_comm]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_858 {n : ℕ} {X : Type} {U V : MatrixLinearNs626 X n} (h₁ : U.Ω = V.Ω) (h₂ : U.p = V.p)
    (h₃ : ∀ z, MvPolynomial.eval z U.Δ = MvPolynomial.eval z V.Δ) : U = V := by
  cases U
  cases V
  simp only [MatrixLinearNs626.mk.injEq]
  exact ⟨h₁, h₂, MvPolynomial.funext h₃⟩

private theorem polynomial_rings_eq_lem_4382 (z : Space2 1) : (0 : Space2 1) + z 0 • (1 : Space2 1) = z := by
  funext i
  simp [Subsingleton.elim i 0]

theorem sum_eq_lem_1250 (X : Type) (C : MatrixLinearNs626 X 1) : C.poly_eq_lem_2 (0, 1) = C := by
  refine polynomial_rings_eq_of_mvpoly_poly_lem_858 ?_ ?_ fun z => ?_
  · ext x
    exact ⟨fun h => h.1, fun h => ⟨h, (polynomial_rings_eq_lem_4382 (C.p x)).symm⟩⟩
  · funext x i
    exact congrArg (C.p x) (Subsingleton.elim _ _)
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_282, polynomial_rings_eq_lem_4382]

theorem sum_eq_lem_2290 {n : ℕ} (X : Type) (U : MatrixLinearNs626 X (n + 2)) (a : Space2 (n + 2)) (L : Space2 (n + 1) × Space2 (n + 1)) :
    (U.slice a).poly_eq_lem_2 L =
      U.poly_eq_lem_2 (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * L.1 i) L.1, Fin.cons (∑ i, a (Fin.succ i) * L.2 i) L.2) := by
  refine polynomial_rings_eq_of_mvpoly_poly_lem_858 ?_ rfl fun z => ?_
  · ext x
    have e := sum_eq_lem_1210 a L.1 L.2 (U.p x (Fin.last (n + 1)))
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := (polynomial_rings_iff_lem_272 U a x).1 h₁
      exact ⟨h₃, (h₄.symm.trans (congrArg (matrix_linear_prop_lem_2 a) h₂)).trans e⟩
    · rintro ⟨h₁, h₂⟩
      have h₃ : U.p x = matrix_linear_prop_lem_2 a (L.1 + U.p x (Fin.last (n + 1)) • L.2) := h₂.trans e.symm
      have h₄ : (U.slice a).p x = L.1 + U.p x (Fin.last (n + 1)) • L.2 :=
        (congrArg Fin.tail h₃).trans (diff_eq_lem_82 _ _)
      exact ⟨(polynomial_rings_iff_lem_272 U a x).2 ⟨h₁, by rw [h₄, ← h₃]⟩, h₄⟩
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_282, matrix_linear_eq_of_mvpoly_poly_lem_282, mvpoly_poly_sum_eq_lem_36, sum_eq_lem_1210]
    rfl

end ConvexMeasureNs1866

end Arithmetic2.MilnorWood.MatrixLinearNs116
