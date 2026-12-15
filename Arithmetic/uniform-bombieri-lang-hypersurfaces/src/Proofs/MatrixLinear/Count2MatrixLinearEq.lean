import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs2440

theorem matrix_linear_eq_lem_192 (l : CoreArithmeticNs134) (sc : IsMatrixLinearLePred40) (pc : MatrixLinearStruct260) {X : Type} [TopologicalSpace X]
    (C : MatrixLinearNs626 X 1) (B : X → ℝ) (m : ℕ) (hC : C.IsMvpolyPolyAbsNeZeroPred2) (hB : C.MatrixLinearNs220 B) (hm : 1 ≤ m) :
    dim (C.matrix_linear_eventually_lem_2 (B + ((m + 1 : ℕ) : ℝ) • C.α)) = dim (C.matrix_linear_eventually_lem_2 (B + (m : ℝ) • C.α)) + C.deg_ne_lem := by
  have h1 := sc 0 X C B m hC hB hm
  have h2 := (l.slice 0 X C hC).1
  obtain ⟨a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := (h1.and h2).exists
  obtain ⟨hs, hd, -⟩ := (l.slice 0 X C hC).2 a matrix_linear_eq_lem_2406
  rw [polynomial_rings_lt_lem_106, pc X _ _ hs, hd]

theorem sum_mem_lem_2 {k : ℕ} (β : Fin k → Option ℂ) (e : Fin k → ℕ) (a : Fin k → ℤ) :
    ∑ i, (2 * (a i - matrixLinearDef_1244 (β i) (e i)) + e i - 1) =
      2 * ∑ i, a i - ∑ i, matrixLinearDef_1244 (β i) (e i) + 2 * ∑ i with β i = none, (e i : ℤ) := by
  have key : ∀ i, 2 * (a i - matrixLinearDef_1244 (β i) (e i)) + e i - 1 =
      2 * a i - matrixLinearDef_1244 (β i) (e i) + 2 * if β i = none then (e i : ℤ) else 0 := by
    intro i
    cases β i <;> simp [matrixLinearDef_1244] <;> ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_filter]

end MatrixLinearNs2440

theorem MatrixLinearNs2440 : IsMatrixLinearEqPred1838 := by
  intro l sc pc om lc X _ C k β e σ r B m hC hE hB hm
  obtain ⟨-, -, -, -, -, h_val_hyp_4, -, -, h_eq_hyp_1204⟩ := l.matrix_linear_prop_of_norm_lem_16 1 X C hC
  obtain ⟨-, -, h_step_hyp_30152, -, IsPolyCoeffNatDegLePred6, hsum, -⟩ := l.val_fld_3106 X C k β e σ r hC hE
  have hInt : C.MatrixLinearNs48 B := ⟨B, 0, hB, h_val_hyp_4, by simp⟩
  choose a ha using fun i => h_step_hyp_30152 B i hInt
  have hcont : ContinuousOn B C.Ω := (h_eq_hyp_1204 B (Submodule.subset_span hB)).1
  have h_eq_hyp_3906 : C.degree_2 B = -∑ i, (a i : ℝ) :=
    (l.degree X C hC).1 _ _ (IsPolyCoeffNatDegLePred6 B (fun i => (a i : ℝ)) hcont ha)
  have hnone : ∑ i with β i = none, e i = C.deg_ne_lem := hsum none (by simp)
  have h_step_hyp_58850 := (om X C k β e σ r B hC hE hcont).2 a
  have h_eq_hyp_6426 := lc X C k β e σ r (fun i => a i - matrixLinearDef_1244 (β i) (e i)) hC hE
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ M : ℕ in atTop, 2 * (dim (C.matrix_linear_eventually_lem_2 (B + (M : ℝ) • C.α)) : ℤ) =
      2 * M * C.deg_ne_lem - 2 * ∑ i, a i + ∑ i, matrixLinearDef_1244 (β i) (e i) := by
    filter_upwards [h_eq_hyp_6426] with M hM
    rw [h_step_hyp_58850 M ha, hM, MatrixLinearNs2440.sum_mem_lem_2]
    have : (∑ i with β i = none, (e i : ℤ)) = C.deg_ne_lem := by exact_mod_cast hnone
    rw [this]
    ring
  set g : ℕ → ℤ := fun j => 2 * (dim (C.matrix_linear_eventually_lem_2 (B + (j : ℝ) • C.α)) : ℤ) - 2 * j * C.deg_ne_lem with hg
  have core_arithmetic_exists_lem_630 : ∀ j, g (m + j) = g m := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih, ← add_assoc]
      simp only [hg]
      rw [MatrixLinearNs2440.matrix_linear_eq_lem_192 l sc pc C B (m + j) hC hB (by omega)]
      push_cast
      ring
  obtain ⟨M, hM, h_step_hyp_27176⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and (eventually_ge_atTop m)).exists
  have h_le_hyp_15442 : g M = g m := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h_step_hyp_27176
    exact core_arithmetic_exists_lem_630 j
  have IsConvexMeasureExistsPred82 : 2 * (dim (C.matrix_linear_eventually_lem_2 (B + (m : ℝ) • C.α)) : ℤ) =
      2 * m * C.deg_ne_lem - 2 * ∑ i, a i + ∑ i, matrixLinearDef_1244 (β i) (e i) := by
    simp only [hg] at h_le_hyp_15442
    linarith
  have hR := congrArg (fun z : ℤ => (z : ℝ)) IsConvexMeasureExistsPred82
  push_cast at hR
  rw [h_eq_hyp_3906]
  linarith

end Arithmetic2.MilnorWood.Count2
