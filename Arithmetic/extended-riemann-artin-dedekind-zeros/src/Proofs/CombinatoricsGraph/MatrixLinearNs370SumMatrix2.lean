module
public import Proofs.MatrixLinear.MatrixLinearNs370MvpolyPolyIdealPart2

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
  rw [IsCoreArithmeticLePred112, h, card_eq_lem_38, Fintype.card_fin, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

theorem core_arithmetic_eq_of_matrix_det_lem_22 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) {q : ℕ}
    (hq : 2 * R ≤ q) : IsCoreArithmeticLePred112 (sumMatrixDef_2 g z R q) = q * polynomialRingsDef_558 z R - matrixPrimeZmodDef z R := by
  refine (sum_mem_lem_1424 _ _).trans ((Finset.sum_congr rfl fun d _ => sum_mem_lem_1322 ?_).trans (sum_mem_lem_1460 hz hq))
  rw [CoreArithmeticNs112.complex_analytic_mem_lem, MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 (MatrixLinearNs254.matrix_det_ne_zero_lem_46 (det_ne_zero_of_matrix_lem_50 hg _)), sum_eq_lem_2432,
    Fin.sum_univ_eq_sum_range (fun j => matrixLinearDef_900 (z.step (R - j)))]

variable [Infinite K]

theorem sum_eq_lem_70 {k : ℕ} (D : Data2 M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.PolynomialRingsNs1248 ≤ q) :
    ∑ v, IsCoreArithmeticLePred112 (sumMatrixDef_2 (D.g v) (D.z v) (D.R v) q) - IsCoreArithmeticLePred112 (⨅ v, sumMatrixDef_2 (D.g v) (D.z v) (D.R v) q) =
      matrixPrimeZmodDef (D.matrixLinearDef_38.convex_measure_eq_lem_120 s) D.PolynomialRingsNs1248 - ∑ v, matrixPrimeZmodDef (D.z v) (D.R v) := by
  have hR v : 2 * D.R v ≤ q :=
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (by simp) (Finset.mem_univ v))).trans hq
  rw [Finset.sum_congr rfl fun v _ => core_arithmetic_eq_of_matrix_det_lem_22 (D.det v) (D.int v) (hR v), matrix_linear_eq_lem_3566, sum_mem_lem_1424]
  simp only [show ∀ e, (⨅ v, CoreArithmeticNs112.complex_analytic_mem_lem (D.g v) (fun j => (D.z v).step (D.R v - j)) e) = D.polynomialRingsDef_1168 e from fun _ => rfl]
  rw [Finset.sum_congr rfl fun d _ => sum_mem_lem_1322 (D.sum_mem_lem_2044 hs (d + 1)), sum_mem_lem_1460 (D.convex_measure_eq_lem_882 hs) hq]
  rw [show polynomialRingsDef_558 (D.matrixLinearDef_38.convex_measure_eq_lem_120 s) D.PolynomialRingsNs1248 = ∑ v, polynomialRingsDef_558 (D.z v) (D.R v) by simp only [polynomialRingsDef_558, D.sum_eq_lem_2154 hs, Data2.PolynomialRingsNs1248,
    Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_mul], Finset.sum_sub_distrib, Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem card_sum_zmod_le_lem : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem sum_eq_of_zmod_lem_2 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, ConvexMeasureNs836 (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, IsCoreArithmeticLePred112 (sumMatrixDef_2 (matrixDef_26 (linear_recurrence_le_lem p t)) (y t) R q) - IsCoreArithmeticLePred112 (⨅ t, sumMatrixDef_2 (matrixDef_26 (linear_recurrence_le_lem p t)) (y t) R q) =
      matrixPrimeZmodDef (cardDef_78 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, matrixPrimeZmodDef (y t) R := by
  classical
  let σ : OnePoint (ZMod p) ≃ ↥(zmodZmodDef_272 p K) := Equiv.ofBijective
    (fun t => ⟨linear_recurrence_le_lem p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩)
    ⟨fun t t' h => (linear_recurrence_le_lem p).injective (congrArg Subtype.val h), fun w => by
      obtain ⟨t, -, ht⟩ := Finset.mem_map.1 w.2
      exact ⟨t, Subtype.ext ht⟩⟩
  let e : Fin (zmodZmodDef_272 p K).card ≃ OnePoint (ZMod p) := (zmodZmodDef_272 p K).equivFin.symm.trans σ.symm
  have he v : ((zmodZmodDef_272 p K).equivFin.symm v).1 = linear_recurrence_le_lem p (e v) := (congrArg Subtype.val (σ.apply_symm_apply _)).symm
  set D := cardDef_34 (zmodZmodDef_272 p K) (zmodZmodDef_100 p y) R with hD
  have hg v : D.g v = matrixDef_26 (linear_recurrence_le_lem p (e v)) := by simp only [D, cardDef_34, he]
  have hz v : D.z v = y (e v) := by
    simp only [D, cardDef_34, he, zmodZmodDef_100, Function.leftInverse_invFun (linear_recurrence_le_lem p).injective (e v), (hy (e v)).convex_measure_eq_lem_3002]
  have hR v : D.R v = R := rfl
  have h_eq_hyp_1778 : D.PolynomialRingsNs1248 = (p + 1) * R := by
    change ∑ _ : Fin (zmodZmodDef_272 p K).card, R = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, zmodZmodDef_272, Finset.card_map, Finset.card_univ,
      card_sum_zmod_le_lem]
  have key := sum_eq_lem_70 D (convex_measure_ne_zero_lem_80 (OnePoint.infty : OnePoint K)) (q := q) (by rw [h_eq_hyp_1778]; exact hq)
  simp only [hg, hz, hR, h_eq_hyp_1778] at key
  rw [cardDef_78, ← hD]
  convert key using 2 <;> try exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  · exact congrArg IsCoreArithmeticLePred112 (e.iInf_comp (g := fun t => sumMatrixDef_2 (matrixDef_26 (linear_recurrence_le_lem p t)) (y t) R q)).symm
  · push_cast; ring

end PolynomialRingsNs356
end PlacedTensorLiouville.MatrixLinearNs370
