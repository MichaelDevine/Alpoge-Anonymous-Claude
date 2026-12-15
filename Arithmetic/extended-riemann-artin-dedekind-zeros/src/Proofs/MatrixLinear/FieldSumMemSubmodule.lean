module
public import Proofs.CoreArithmetic.FieldMatrixLinearNs1482

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem sum_mem_of_submodule_lem_2 {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {κ : Type} [DecidableEq κ]
    (p : κ → Submodule R W) (g : κ → W) (h : ∀ i, g i ∈ p i) (s : Finset κ) : ∑ i ∈ s, g i ∈ s.sup p := by
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.sup_insert]
  exact Submodule.add_mem_sup (h i) ih

def IsMatrixLePred2 (R : Type) [CommRing R] {κ : Type} [DecidableEq κ] (i : κ) : Matrix κ Unit R :=
  Matrix.of fun k _ => if k = i then 1 else 0

theorem matrix_linear_eq_lem_9954 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (A : M.Sub κ) :
    A ≤ Finset.univ.sup fun i : κ => (A.map (IsCoreArithmeticExistsPred526 R fun _ : Unit => i)).map (IsMatrixLePred2 R i) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11370]
  intro x hx
  have hx' : x = ∑ i, arithmeticAction M.W (IsMatrixLePred2 R i) (arithmeticAction M.W (IsCoreArithmeticExistsPred526 R fun _ : Unit => i) x) := by
    funext k
    simp [arithmeticAction, IsMatrixLePred2, matrix_linear_eq_lem_7196, Finset.sum_apply, ite_smul, IsCoreArithmeticExistsPred526]
  rw [hx']
  refine sum_mem_of_submodule_lem_2 _ _ (fun i => ?_) _
  simp only [CoreArithmeticNs170.Sub.matrix_eq_lem_12]
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)

namespace CoreArithmeticStableNs
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (h_ne_hyp_174 : CoreArithmeticStableNs T ω f)

theorem matrix_linear_eq_lem_4038 {κ : Type} [Fintype κ] {ι : Type} [DecidableEq ι] (s : Finset ι)
    (A : ι → h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub κ) : h_ne_hyp_174.J κ (s.sup A) = s.sup fun i => h_ne_hyp_174.J κ (A i) := by
  refine Finset.induction_on s (by simp [h_ne_hyp_174.core_arithmetic_eq_lem_368]) ?_
  intro i s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, h_ne_hyp_174.core_arithmetic_eq_lem_650, ih]

def matrixLinearDef_1018 (B : MatrixLinearNs1482 T ω f) : h_ne_hyp_174.Q.toCoreArithmeticNs170.Sub Unit := h_ne_hyp_174.IsIdealPrimeIffPred4 (B.u Unit)

theorem matrix_linear_eq_lem_2152 (B : MatrixLinearNs1482 T ω f) : h_ne_hyp_174.J Unit (h_ne_hyp_174.matrixLinearDef_1018 B) = B.u Unit :=
  h_ne_hyp_174.core_arithmetic_eq_lem_3298 (B.schemes_curves_eq_lem_248 Unit)

theorem matrix_linear_eq_lem_8206 (B : MatrixLinearNs1482 T ω f) (κ : Type) [Fintype κ] :
    h_ne_hyp_174.J κ ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ) = B.u κ := by
  classical
  apply le_antisymm
  · calc h_ne_hyp_174.J κ ((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ) ≤ h_ne_hyp_174.J κ (Finset.univ.sup fun i : κ =>
          (((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ).map (IsCoreArithmeticExistsPred526 ℤ fun _ : Unit => i)).map (IsMatrixLePred2 ℤ i)) :=
          (h_ne_hyp_174.J κ).monotone (matrix_linear_eq_lem_9954 _)
      _ ≤ B.u κ := by
        rw [h_ne_hyp_174.matrix_linear_eq_lem_4038]
        refine Finset.sup_le fun i _ => ?_
        rw [h_ne_hyp_174.abs_lt_lem_276]
        have h1 : h_ne_hyp_174.J Unit (((h_ne_hyp_174.matrixLinearDef_1018 B).pow κ).map (IsCoreArithmeticExistsPred526 ℤ fun _ : Unit => i)) ≤ B.u Unit := by
          rw [← h_ne_hyp_174.matrix_linear_eq_lem_2152 B]
          refine (h_ne_hyp_174.J Unit).monotone ?_
          rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.submodule_le_lem_2]
          exact Finset.inf_le (Finset.mem_univ i)
        exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h1 : matrixMatrixDef_244 T ω _ _ ≤ matrixMatrixDef_244 T ω _ _).trans (B.op _)
  · have hX := h_ne_hyp_174.core_arithmetic_eq_lem_3298 (B.schemes_curves_eq_lem_248 κ)
    rw [← hX]
    refine (h_ne_hyp_174.J κ).monotone ?_
    rw [CoreArithmeticNs170.Sub.submodule_le_lem_2]
    refine Finset.le_inf fun i _ => ?_
    rw [← CoreArithmeticNs170.Sub.matrix_iff_lem_18, ← (h_ne_hyp_174.J Unit).le_iff_le, h_ne_hyp_174.abs_lt_lem_276, hX, h_ne_hyp_174.matrix_linear_eq_lem_2152]
    exact B.op _

end CoreArithmeticStableNs

end AnalyticZeroFree.Field
