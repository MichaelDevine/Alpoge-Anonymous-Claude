module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
public import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.MatrixLinearElementsNs
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : CoreArithmeticNs170.{u} R}

theorem matrix_linear_iff_lem_1110 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.convexMeasureDef_624 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  classical
  have h : arithmeticAction M.W (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then (1 : R) else 0) x =
      fun p => x p.swap :=
    matrix_linear_eq_of_matrix_lem_370 Prod.swap _ (fun _ => by simp) (fun p q h => by
      rw [ite_eq_right_iff]; rintro rfl; simp at h) x
  exact and_congr matrix_linear_iff_lem_6 (matrix_linear_iff_of_matrix_lem.trans (h ▸ matrix_linear_iff_lem_6))

theorem abs_lt_lem_558 (S : M.Sub ι) (T : M.Sub κ) :
    T.convexMeasureDef_624 S = (S.convexMeasureDef_624 T).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Equiv.prodComm ι κ)) :=
  submodule_iff_lem_212 fun x => by rw [matrix_linear_iff_lem_450, matrix_linear_iff_lem_1110, matrix_linear_iff_lem_1110]; exact and_comm

theorem matrix_abs_lt_lem_22 (T : M.Sub κ) : (⊥ : M.Sub ι).convexMeasureDef_624 T = ⊥ :=
  submodule_iff_lem_212 fun x => by
    simp only [matrix_linear_iff_lem_1110, submodule_iff_lem_2]
    refine ⟨fun h => funext fun p => congrFun (h.1 p.2) p.1, ?_⟩
    rintro rfl
    exact ⟨fun _ => rfl, fun _ => T.1.zero_mem⟩

open Classical in
def matrixMatrixDef_238 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem matrix_linear_eq_of_matrix_lem_374 (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    arithmeticAction M.W (matrixMatrixDef_238 κ t) x p = arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  rw [matrix_sum_iff_lem_12, matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [matrixMatrixDef_238, ite_smul, zero_smul]
  exact (Finset.sum_eq_single p.2 (fun b _ hb => ite_eq_right_iff.2 fun h => (hb h.symm).elim)
    (by simp)).trans (ite_eq_left_iff.2 fun h => (h rfl).elim)

theorem matrix_linear_eq_of_matrix_lem_774 (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (matrixMatrixDef_238 κ t)).map (matrixMatrixDef_238 κ s) = X.map (matrixMatrixDef_238 κ (s * t)) := by
  have h (y : ι × κ → M.W) :
      arithmeticAction M.W (matrixMatrixDef_238 κ s * matrixMatrixDef_238 κ t) y = arithmeticAction M.W (matrixMatrixDef_238 κ (s * t)) y := by
    funext p; simp only [core_arithmetic_eq_lem_24950, matrix_linear_eq_of_matrix_lem_374]
  rw [matrix_eq_lem_46]
  exact submodule_iff_lem_212 fun y => by simp only [polynomial_rings_iff_lem_6, h]

theorem matrix_linear_le_of_matrix_lem (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.convexMeasureDef_624 T).map (matrixMatrixDef_238 κ t) ≤ (S.map t).convexMeasureDef_624 T := by
  rw [convex_measure_iff_lem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := polynomial_rings_iff_lem_6.1 hy
  rw [matrix_linear_iff_lem_1110] at hx ⊢
  refine ⟨fun k => polynomial_rings_iff_lem_6.2 ⟨_, hx.1 k, funext fun j => (matrix_linear_eq_of_matrix_lem_374 t x (j, k)).symm⟩,
    fun j => ?_⟩
  have e : (fun k => arithmeticAction M.W (matrixMatrixDef_238 κ t) x (j, k)) = ∑ i, t j i • fun k => x (i, k) := by
    funext k; rw [matrix_linear_eq_of_matrix_lem_374, matrix_sum_iff_lem_12]; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx.2 i)

theorem matrix_linear_eq_of_matrix_lem_328 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.convexMeasureDef_624 T ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_238 κ t) ⊥ = (S ⊓ tensorLiouvilleDef_10 t ⊥).convexMeasureDef_624 T :=
  submodule_iff_lem_212 fun x => by
    have h : arithmeticAction M.W (matrixMatrixDef_238 κ t) x = 0 ↔ ∀ k, arithmeticAction M.W t (fun i => x (i, k)) = 0 := by
      simp only [funext_iff, Prod.forall, matrix_linear_eq_of_matrix_lem_374, Pi.zero_apply]
      exact forall_comm
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_1110, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, h, forall_and]
    tauto

theorem matrix_eq_lem_764 [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R)
    (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ tensorLiouvilleDef_10 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ tensorLiouvilleDef_10 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← submodule_matrix_eq_lem_14, submodule_matrix_abs_lt_lem, Matrix.fromCols_mul_fromRows, matrix_eq_lem_46, Matrix.fromRows_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, add_zero]
  refine submodule_iff_lem_212 fun y => ?_
  simp only [polynomial_rings_iff_lem_6]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [matrix_eq_lem_2080, matrix_eq_lem_2080, submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 (matrix_linear_iff_lem_16.1 hx).2), matrix_eq_zero_lem_84]

theorem matrix_eq_lem_1282 (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ tensorLiouvilleDef_10 k ⊥ ⊓ tensorLiouvilleDef_10 p ⊥ = n ⊓ tensorLiouvilleDef_10 (Matrix.fromRows k p) ⊥ :=
  submodule_iff_lem_212 fun x => by
    simp [matrix_eq_lem_2080, funext_iff, Sum.forall, and_assoc]

theorem matrix_linear_prop_lem_994 [DecidableEq ι'] :
    tensorLiouvilleDef_10 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  submodule_iff_lem_212 fun x => by
    simp [matrix_eq_lem_2080, funext_iff, Sum.forall]

end Elements

section h_step_hyp_42970
variable {M : ConvexMeasureNs826.{u} R}

theorem matrix_linear_eq_lem_11374 (S : M.Sub ι) (T : M.Sub κ) :
    matrixLinearDef_900 (M := M) (T.convexMeasureDef_624 S) = matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) := by
  rw [abs_lt_lem_558]; exact core_arithmetic_eq_lem_11262 _ _

def IsMatrixEqPred (T : M.Sub κ) (S : M.Sub ι) : Prop := matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = matrixLinearDef_900 S * matrixLinearDef_900 T

theorem matrix_linear_prop_of_matrix_lem_24 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) =
      matrixLinearDef_900 (M := M) ((S.convexMeasureDef_624 T).map (matrixMatrixDef_238 κ t)) + matrixLinearDef_900 (M := M) ((S ⊓ tensorLiouvilleDef_10 t ⊥).convexMeasureDef_624 T) := by
  rw [← matrix_linear_eq_of_matrix_lem_328]; exact convex_measure_eq_of_matrix_lem_64 _ _

variable {T : M.Sub κ}

theorem matrix_linear_prop_of_matrix_lem_4 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : IsMatrixEqPred T S)
    (hK : IsMatrixEqPred T (S ⊓ tensorLiouvilleDef_10 t ⊥)) :
    matrixLinearDef_900 (M := M) ((S.convexMeasureDef_624 T).map (matrixMatrixDef_238 κ t)) = matrixLinearDef_900 (M := M) (S.map t) * matrixLinearDef_900 T := by
  have h := congrArg (· * matrixLinearDef_900 T) (convex_measure_eq_of_matrix_lem_64 (M := M) t S)
  simp only [MatrixLinearElementsNs.IsMatrixEqPred] at hS hK h
  linarith [matrix_linear_prop_of_matrix_lem_24 t S T]

theorem matrix_linear_prop_of_matrix_lem_134 (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : IsMatrixEqPred T n)
    (hK : IsMatrixEqPred T (n ⊓ tensorLiouvilleDef_10 (π * q) ⊥)) (hq : IsMatrixEqPred T (n.map q)) :
    matrixLinearDef_900 (M := M) ((n.map q ⊓ tensorLiouvilleDef_10 π ⊥).convexMeasureDef_624 T) ≤ matrixLinearDef_900 (M := M) (n.map q ⊓ tensorLiouvilleDef_10 π ⊥) * matrixLinearDef_900 T := by
  have h1 := matrix_linear_prop_of_matrix_lem_4 (π * q) hn hK
  rw [← matrix_linear_eq_of_matrix_lem_774] at h1
  have h2 := tendsto_mono_exists_lem_2.monotone (matrix_le_lem_6 (matrixMatrixDef_238 κ π) (matrix_linear_le_of_matrix_lem q n T))
  have h3 := congrArg (· * matrixLinearDef_900 T) (convex_measure_eq_of_matrix_lem_64 (M := M) π (n.map q))
  simp only [MatrixLinearElementsNs.IsMatrixEqPred, matrix_eq_lem_46] at hq h3
  linarith [matrix_linear_prop_of_matrix_lem_24 π (n.map q) T]

theorem matrix_linear_prop_of_matrix_lem_208 {n : M.Sub ι}
    (submoduleDef_120 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), IsMatrixEqPred T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), IsMatrixEqPred T (n ⊓ tensorLiouvilleDef_10 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : IsMatrixEqPred T ((n ⊓ tensorLiouvilleDef_10 k ⊥).map p) := by
  classical
  set X := (n ⊓ tensorLiouvilleDef_10 k ⊥).map p
  have hn : IsMatrixEqPred T n := by simpa [Sub.matrix_eq_lem] using submoduleDef_120 (1 : Matrix ι ι R)
  have hK := kernels (Matrix.fromRows k p)
  rw [← matrix_eq_lem_1282] at hK
  have ge := tendsto_mono_exists_lem_2.monotone (matrix_linear_le_of_matrix_lem p (n ⊓ tensorLiouvilleDef_10 k ⊥) T)
  rw [matrix_linear_prop_of_matrix_lem_4 p (kernels k) hK] at ge
  have le := matrix_linear_prop_of_matrix_lem_134 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R))
    (Matrix.fromRows k p) hn (by simpa [Matrix.fromCols_mul_fromRows] using kernels k)
    (submoduleDef_120 _)
  rw [matrix_eq_lem_764, core_arithmetic_prop_of_matrix_lem_88 matrix_linear_prop_lem_994] at le
  have e := matrix_linear_prop_of_matrix_lem_24 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T
  rw [matrix_linear_prop_lem_994, inf_bot_eq, matrix_abs_lt_lem_22, convex_measure_eq_zero_lem_754, add_zero] at e
  have m := tendsto_mono_exists_lem_2.monotone
    (matrix_linear_le_of_matrix_lem (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T)
  exact le_antisymm (by linarith) ge

end h_step_hyp_42970

end PlacedTensorLiouville.LiouvilleMeasureExtraction.MatrixLinearElementsNs
