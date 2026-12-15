module

public import Proofs.MatrixLinear.MatrixLinearNs370MvpolyPolyIdeal

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
namespace PolynomialRingsNs356
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 CoreArithmeticNs170.Sub ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

abbrev sumMatrixDef_2 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (MatrixLinearNs166 q) :=
  IsMatrixLinearIffPred80 q (CoreArithmeticNs112.complex_analytic_mem_lem g fun j => z.step (R - j))

theorem sum_mem_lem_1322 {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : matrixLinearDef_900 A = ∑ j ∈ Finset.range e, a j) :
    IsCoreArithmeticLePred112 A = ∑ j ∈ Finset.range e, (M.mass_2 - a j) := by
  simp [IsCoreArithmeticLePred112, h, card_eq_lem_38]

theorem core_arithmetic_eq_of_matrix_det_lem_22 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) {q : ℕ}
    (hq : 2 * R ≤ q) : IsCoreArithmeticLePred112 (sumMatrixDef_2 g z R q) = q * polynomialRingsDef_558 z R - matrixPrimeZmodDef z R := by
  rw [sum_mem_lem_1424, ← sum_mem_lem_1460 hz hq]
  refine Finset.sum_congr rfl fun d _ => sum_mem_lem_1322 ?_
  rw [CoreArithmeticNs112.complex_analytic_mem_lem, MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 (MatrixLinearNs254.matrix_det_ne_zero_lem_46 (det_ne_zero_of_matrix_lem_50 hg _)), sum_eq_lem_2432,
    Finset.sum_range fun j => matrixLinearDef_900 (z.step (R - j))]

variable [Infinite K]

theorem sum_eq_lem_70 {k : ℕ} (D : Data2 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.PolynomialRingsNs1248 ≤ q) :
    ∑ v, IsCoreArithmeticLePred112 (sumMatrixDef_2 (D.g v) (D.z v) (D.R v) q) - IsCoreArithmeticLePred112 (⨅ v, sumMatrixDef_2 (D.g v) (D.z v) (D.R v) q) =
      matrixPrimeZmodDef (D.matrixLinearDef_38.convex_measure_eq_lem_120 s) D.PolynomialRingsNs1248 - ∑ v, matrixPrimeZmodDef (D.z v) (D.R v) := by
  have hR : ∀ v, 2 * D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁ : IsCoreArithmeticLePred112 (⨅ v, sumMatrixDef_2 (D.g v) (D.z v) (D.R v) q) =
      q * polynomialRingsDef_558 (D.matrixLinearDef_38.convex_measure_eq_lem_120 s) D.PolynomialRingsNs1248 - matrixPrimeZmodDef (D.matrixLinearDef_38.convex_measure_eq_lem_120 s) D.PolynomialRingsNs1248 := by
    rw [matrix_linear_eq_lem_3566, sum_mem_lem_1424, ← sum_mem_lem_1460 (D.convex_measure_eq_lem_882 hs) hq]
    exact Finset.sum_congr rfl fun d _ => sum_mem_lem_1322 (D.sum_mem_lem_2044 hs (d + 1))
  have h₂ : polynomialRingsDef_558 (D.matrixLinearDef_38.convex_measure_eq_lem_120 s) D.PolynomialRingsNs1248 = ∑ v, polynomialRingsDef_558 (D.z v) (D.R v) := by
    simp only [polynomialRingsDef_558, D.sum_eq_lem_2154 hs, Data2.PolynomialRingsNs1248, Nat.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => core_arithmetic_eq_of_matrix_det_lem_22 (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_sum_zmod_le_lem : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_congr (Equiv.refl (Option (ZMod p)))).trans (by simp)

theorem sum_eq_of_zmod_lem_2 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, ConvexMeasureNs836 (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, IsCoreArithmeticLePred112 (sumMatrixDef_2 (matrixDef_26 (linear_recurrence_le_lem p t)) (y t) R q) - IsCoreArithmeticLePred112 (⨅ t, sumMatrixDef_2 (matrixDef_26 (linear_recurrence_le_lem p t)) (y t) R q) =
      matrixPrimeZmodDef (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, matrixPrimeZmodDef (y t) R := by
  let e : OnePoint (ZMod p) ≃ Fin (zmodZmodDef_272 p K).card :=
    (Equiv.ofBijective (fun t => (⟨linear_recurrence_le_lem p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩ : zmodZmodDef_272 p K))
      ⟨fun _ _ h => (linear_recurrence_le_lem p).injective (congrArg Subtype.val h), fun v => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 v.2
        exact ⟨t, Subtype.ext ht⟩⟩).trans (zmodZmodDef_272 p K).equivFin
  let D := cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R
  have he : ∀ t, ((zmodZmodDef_272 p K).equivFin.symm (e t)).1 = linear_recurrence_le_lem p t := fun t =>
    congrArg Subtype.val ((zmodZmodDef_272 p K).equivFin.symm_apply_apply _)
  have hg : ∀ t, D.g (e t) = matrixDef_26 (linear_recurrence_le_lem p t) := fun t => congrArg matrixDef_26 (he t)
  have hz : ∀ t, D.z (e t) = y t := fun t => by
    simp only [D, cardDef_34, zmodZmodDef_100, he, Function.leftInverse_invFun (linear_recurrence_le_lem p).injective t, (hy t).convex_measure_eq_lem_3002]
  have hR : D.PolynomialRingsNs1248 = (p + 1) * R := by
    rw [Data2.PolynomialRingsNs1248, ← e.sum_comp, ← card_sum_zmod_le_lem]
    simp [D, cardDef_34]
  have h := sum_eq_lem_70 D (convex_measure_ne_zero_lem_80 OnePoint.infty) (hR ▸ hq)
  rw [← e.sum_comp, ← e.sum_comp, ← e.iInf_comp, hR] at h
  simp only [hg, hz, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
