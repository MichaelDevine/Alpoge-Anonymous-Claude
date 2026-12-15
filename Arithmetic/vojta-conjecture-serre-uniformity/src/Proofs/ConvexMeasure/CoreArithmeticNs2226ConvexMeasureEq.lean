import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026 CoreArithmeticNs170.Sub

namespace ConvexMeasureNs132
variable (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem convex_measure_eq_lem_3680 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, arithmeticAction A.M.W (matrixDef_274 A.F e) x = fun k => x (e.symm k) :=
    matrix_linear_eq_of_matrix_lem_370 e.symm _ (fun k => by simp [matrixDef_274]) fun k i hi => by
      simp only [matrixDef_274, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (submodule_iff_lem_212 fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem convex_measure_eq_zero_lem_890 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => submodule_iff_lem_212 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toConvexMeasureNs210.ConvexMeasureNs104 S := eq S ▸ CoreArithmeticNs170.ConvexMeasureNs104.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 hS hS)
  rw [eq (CoreArithmeticNs170.Sub.map _ _), ← eq S, A.dg.convex_measure_eq_lem_4092 S S hS hS] at h
  linarith

theorem sum_eq_lem_538 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S j)) →
    A.dg.deg (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S j)) → A.dg.deg (CoreArithmeticNs170.Sub.coreArithmeticDef_34 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine convex_measure_eq_lem_3680 A ((Equiv.refl ι).prodCongr e) (CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 fun j => hS (e j)) fun x => ?_
    rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_6]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (convex_measure_eq_zero_lem_890 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.convex_measure_eq_lem_4092 _ _ (hS none) (CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine convex_measure_eq_lem_3680 A e (CoreArithmeticNs170.ConvexMeasureNs104.convex_measure_eq_lem_4092 (hS none) (CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 hS')) fun x => ?_
    rw [matrix_linear_iff_lem_6, matrix_linear_iff_lem_678, matrix_linear_iff_lem_6, Option.forall]
    rfl

theorem sum_eq_lem_778 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toConvexMeasureNs210.ConvexMeasureNs104 (U j)) :
    A.dg.deg (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem U) = ∑ j, A.dg.deg (U j) := by
  rw [← sum_eq_lem_538 A ι U h]
  refine convex_measure_eq_lem_3680 A (Equiv.uniqueProd ι Unit) (CoreArithmeticNs170.ConvexMeasureNs104.coreArithmeticDef_34 h) fun x => ?_
  rw [matrix_linear_iff_lem_6, ConvexMeasureNs2026.matrix_linear_iff_lem_502]
  rfl

theorem sum_mem_lem_338 (y : A.M.F) {R : ℕ} (hy : ConvexMeasureNs836 y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.deg_ne_lem (y.step ((R : ℝ) - j)) := by
  rw [ConvexMeasureReductionNs.D, hy.sum_integral_mem_lem_10 A.deg_ne_lem A.matrix_linear_eq_zero_lem_1686 A.matrix_log_prime_eq_zero_lem,
    CoreArithmeticFieldNs48.sum_mem_lem_2178 R fun a => A.deg_ne_lem (y.step a)]

end ConvexMeasureNs132

open ConvexMeasureNs132 in
theorem convex_measure_eq_lem_3050 : ConvexMeasureNs132 := by
  intro A k E
  rw [CoreArithmeticFieldNs48.lam, sum_eq_lem_778 A (U := fun i : CoreArithmeticFieldNs48.ConvexMeasureNs1754 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sum_mem_lem_338 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
