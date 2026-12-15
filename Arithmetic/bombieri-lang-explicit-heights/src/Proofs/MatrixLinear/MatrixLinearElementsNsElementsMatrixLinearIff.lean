module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart5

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
  refine and_congr matrix_linear_iff_lem_6 (matrix_linear_iff_of_matrix_lem.trans ?_)
  rw [matrix_linear_eq_of_matrix_lem_370 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact matrix_linear_iff_lem_6

theorem abs_lt_lem_558 (S : M.Sub ι) (T : M.Sub κ) : T.convexMeasureDef_624 S = (S.convexMeasureDef_624 T).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Equiv.prodComm ι κ)) :=
  submodule_iff_lem_212 fun _ => matrix_linear_iff_lem_1110.trans <| and_comm.trans <| Iff.symm <| matrix_linear_iff_lem_450.trans matrix_linear_iff_lem_1110

theorem matrix_abs_lt_lem_22 (T : M.Sub κ) : (⊥ : M.Sub ι).convexMeasureDef_624 T = ⊥ :=
  bot_unique fun _ hx => submodule_iff_lem_2.2 <| funext fun p => congrFun (submodule_iff_lem_2.1 ((matrix_linear_iff_lem_1110.1 hx).1 p.2)) p.1

open Classical in
def matrixMatrixDef_238 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem matrix_linear_eq_of_matrix_lem_374 (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    arithmeticAction M.W (matrixMatrixDef_238 κ t) x p = arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  rw [matrix_sum_iff_lem_12, matrix_sum_iff_lem_12, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [matrixMatrixDef_238, hk.symm]) (by simp)]
  simp [matrixMatrixDef_238]

theorem matrix_linear_eq_of_matrix_lem_774 (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (matrixMatrixDef_238 κ t)).map (matrixMatrixDef_238 κ s) = X.map (matrixMatrixDef_238 κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      arithmeticAction M.W (matrixMatrixDef_238 κ s) (arithmeticAction M.W (matrixMatrixDef_238 κ t) x) = arithmeticAction M.W (matrixMatrixDef_238 κ (s * t)) x := fun x => by
    funext p
    simp only [matrix_linear_eq_of_matrix_lem_374, core_arithmetic_eq_lem_24950]
  refine submodule_iff_lem_212 fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem matrix_linear_le_of_matrix_lem (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.convexMeasureDef_624 T).map (matrixMatrixDef_238 κ t) ≤ (S.map t).convexMeasureDef_624 T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := matrix_linear_iff_lem_1110.1 hx
  simp only [matrix_linear_iff_lem_1110, matrix_linear_eq_of_matrix_lem_374]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => arithmeticAction M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [matrix_sum_iff_lem_12]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem matrix_linear_eq_of_matrix_lem_328 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.convexMeasureDef_624 T ⊓ tensorLiouvilleDef_10 (matrixMatrixDef_238 κ t) ⊥ = (S ⊓ tensorLiouvilleDef_10 t ⊥).convexMeasureDef_624 T :=
  submodule_iff_lem_212 fun x => by
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_lem_1110, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, funext_iff, matrix_linear_eq_of_matrix_lem_374, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem matrix_eq_lem_764 [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ tensorLiouvilleDef_10 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ tensorLiouvilleDef_10 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← submodule_matrix_eq_lem_14, submodule_matrix_abs_lt_lem, matrix_eq_lem_46]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have statement_type_bridge : ∀ x ∈ (n ⊓ tensorLiouvilleDef_10 k ⊥).1,
      arithmeticAction M.W (Matrix.fromRows k p) x = arithmeticAction M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [matrix_eq_lem_2080, matrix_eq_lem_2080, matrix_eq_zero_lem_84, submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hx.2)]
  exact submodule_iff_lem_212 fun y => exists_congr fun x => and_congr_right fun hx => by rw [statement_type_bridge x hx]

theorem matrix_eq_lem_1282 (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ tensorLiouvilleDef_10 k ⊥ ⊓ tensorLiouvilleDef_10 p ⊥ = n ⊓ tensorLiouvilleDef_10 (Matrix.fromRows k p) ⊥ :=
  submodule_iff_lem_212 fun x => by
    simp only [matrix_linear_iff_lem_16, matrix_linear_iff_of_matrix_lem, submodule_iff_lem_2, matrix_eq_lem_2080, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem matrix_linear_prop_lem_994 [DecidableEq ι'] :
    tensorLiouvilleDef_10 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => submodule_iff_lem_2.2 <| funext fun i => by
    simpa [matrix_eq_lem_2080] using congrFun (submodule_iff_lem_2.1 (matrix_linear_iff_of_matrix_lem.1 hx)) (.inr i)

end Elements

section h_step_hyp_42970
variable {M : ConvexMeasureNs826.{u} R}

theorem matrix_linear_eq_lem_11374 (S : M.Sub ι) (T : M.Sub κ) : matrixLinearDef_900 (M := M) (T.convexMeasureDef_624 S) = matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) := by
  rw [abs_lt_lem_558, core_arithmetic_eq_lem_11262]

def IsMatrixEqPred (T : M.Sub κ) (S : M.Sub ι) : Prop := matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) = matrixLinearDef_900 S * matrixLinearDef_900 T

theorem matrix_linear_prop_of_matrix_lem_24 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) =
      matrixLinearDef_900 (M := M) ((S.convexMeasureDef_624 T).map (matrixMatrixDef_238 κ t)) + matrixLinearDef_900 (M := M) ((S ⊓ tensorLiouvilleDef_10 t ⊥).convexMeasureDef_624 T) := by
  rw [← matrix_linear_eq_of_matrix_lem_328, ← convex_measure_eq_of_matrix_lem_64]

theorem matrix_linear_prop_of_matrix_lem_38 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    matrixLinearDef_900 (M := M) (S.convexMeasureDef_624 T) ≤ matrixLinearDef_900 (M := M) ((S.map t).convexMeasureDef_624 T) + matrixLinearDef_900 (M := M) ((S ⊓ tensorLiouvilleDef_10 t ⊥).convexMeasureDef_624 T) := by
  rw [matrix_linear_prop_of_matrix_lem_24 t]
  exact add_le_add_left (tendsto_mono_exists_lem_2.monotone (matrix_linear_le_of_matrix_lem t S T)) _

variable {T : M.Sub κ}

theorem matrix_linear_prop_of_matrix_lem_4 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : IsMatrixEqPred T S) (hK : IsMatrixEqPred T (S ⊓ tensorLiouvilleDef_10 t ⊥)) :
    matrixLinearDef_900 (M := M) ((S.convexMeasureDef_624 T).map (matrixMatrixDef_238 κ t)) = matrixLinearDef_900 (M := M) (S.map t) * matrixLinearDef_900 T := by
  have e := matrix_linear_prop_of_matrix_lem_24 t S T
  rw [hS, hK, convex_measure_eq_of_matrix_lem_64 t S] at e
  linarith

theorem matrix_linear_prop_of_matrix_lem_66 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : IsMatrixEqPred T S) (hK : IsMatrixEqPred T (S ⊓ tensorLiouvilleDef_10 t ⊥)) :
    matrixLinearDef_900 (M := M) (S.map t) * matrixLinearDef_900 T ≤ matrixLinearDef_900 (M := M) ((S.map t).convexMeasureDef_624 T) :=
  (matrix_linear_prop_of_matrix_lem_4 t hS hK).ge.trans (tendsto_mono_exists_lem_2.monotone (matrix_linear_le_of_matrix_lem t S T))

theorem matrix_linear_prop_of_matrix_lem_134 (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : IsMatrixEqPred T n)
    (hK : IsMatrixEqPred T (n ⊓ tensorLiouvilleDef_10 (π * q) ⊥)) (hq : IsMatrixEqPred T (n.map q)) :
    matrixLinearDef_900 (M := M) ((n.map q ⊓ tensorLiouvilleDef_10 π ⊥).convexMeasureDef_624 T) ≤ matrixLinearDef_900 (M := M) (n.map q ⊓ tensorLiouvilleDef_10 π ⊥) * matrixLinearDef_900 T := by
  have image : matrixLinearDef_900 (M := M) (n.map (π * q)) * matrixLinearDef_900 T ≤ matrixLinearDef_900 (M := M) (((n.map q).convexMeasureDef_624 T).map (matrixMatrixDef_238 κ π)) := by
    rw [← matrix_linear_prop_of_matrix_lem_4 _ hn hK, ← matrix_linear_eq_of_matrix_lem_774]
    exact tendsto_mono_exists_lem_2.monotone (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (matrix_linear_le_of_matrix_lem q n T))
  have e := matrix_linear_prop_of_matrix_lem_24 π (n.map q) T
  rw [hq, convex_measure_eq_of_matrix_lem_64 π (n.map q), CoreArithmeticNs170.Sub.matrix_eq_lem_46] at e
  linarith

theorem matrix_linear_prop_of_matrix_lem_208 {n : M.Sub ι}
    (submoduleDef_120 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), IsMatrixEqPred T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), IsMatrixEqPred T (n ⊓ tensorLiouvilleDef_10 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : IsMatrixEqPred T ((n ⊓ tensorLiouvilleDef_10 k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (matrix_linear_prop_of_matrix_lem_66 p (kernels k) (by rw [matrix_eq_lem_1282]; exact kernels _))
  have hn : IsMatrixEqPred T n := by simpa using submoduleDef_120 (1 : Matrix ι ι R)
  have upper := matrix_linear_prop_of_matrix_lem_134 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (submoduleDef_120 _)
  rw [matrix_eq_lem_764, core_arithmetic_prop_of_matrix_lem_88 matrix_linear_prop_lem_994] at upper
  have lower := matrix_linear_prop_of_matrix_lem_38 (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ tensorLiouvilleDef_10 k ⊥).map p) T
  rw [matrix_linear_prop_lem_994, inf_bot_eq, matrix_abs_lt_lem_22, convex_measure_eq_zero_lem_754, add_zero] at lower
  exact lower.trans upper

end h_step_hyp_42970

end PlacedTensorLiouville.LiouvilleMeasureExtraction.MatrixLinearElementsNs
