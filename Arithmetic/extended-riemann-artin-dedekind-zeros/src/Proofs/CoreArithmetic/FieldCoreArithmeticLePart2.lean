module
public import Proofs.CoreArithmetic.FieldMatrixMatrix244
public import Proofs.CoreArithmetic.FieldIntegersMatrixLinear726
public import Proofs.ConvexMeasure.ConvexMeasureNs56ConvexMeasureMemPart2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem core_arithmetic_le_of_matrix_lem_78 (t : Matrix κ' κ O) (c : O) (N : ℕ) :
    matrixMatrixDef_244 T ω t (matrixDef_708 T ω c (T.o.pow (κ × D)) ⊔ T.tensorPower N (T.o.pow (κ × D))) ≤
      matrixDef_708 T ω c (T.o.pow (κ' × D)) ⊔ T.tensorPower N (T.o.pow (κ' × D)) := by
  classical
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  have h_step_hyp_752 : T.o.pow (κ' × D) ∈ T.C (κ' × D) := Closed2.convex_measure_le_lem_3976
  have hmo : (T.o.pow (κ × D)).map (matrixDef_8 ω t) ≤ T.o.pow (κ' × D) := ConvexMeasureNs56.core_arithmetic_le_of_matrix_lem_12 _ le_rfl
  simp only [matrixDef_708, matrixMatrixDef_244]
  rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
  refine sup_le_sup ?_ ?_
  · have e : matrixDef_8 ω t * matrixDef_8 ω (c • (1 : Matrix κ κ O)) = matrixDef_8 ω (c • (1 : Matrix κ' κ' O)) * matrixDef_8 ω t := by
      rw [← matrix_linear_prop_lem_2382, ← matrix_linear_prop_lem_2382, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, e, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hmo
  · rw [← Closed2.convex_measure_eq_of_matrix_lem_154 _ _ h_step_hyp_12022]
    exact (Closed2.submodule_abs_le_lem_32 _ (T.matrix_mem_fld_2 _ _ h_step_hyp_12022) h_step_hyp_752).2 hmo

theorem core_arithmetic_le_of_matrix_prime_lem_8 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) (t : Matrix κ' κ O) :
    matrixMatrixDef_244 T ω t (u κ) ≤ u κ' := by
  have h_mem_hyp_2970 : u κ ∈ T.C (κ × D) := (hu κ).1
  refine Closed2.convex_measure_le_lem_3230 (T.matrix_mem_fld_2 _ _ h_mem_hyp_2970) (hu κ').1 fun n => ?_
  simp only [Closed2.coreArithmeticDef_804]
  rw [(hu κ').2 n]
  calc matrixMatrixDef_244 T ω t (u κ) ≤ matrixMatrixDef_244 T ω t (u κ ⊔ T.tensorPower n (T.o.pow (κ × D))) :=
        CoreArithmeticNs170.Sub.matrix_le_lem_6 _ le_sup_left
    _ = matrixMatrixDef_244 T ω t (matrixDef_708 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.tensorPower n (T.o.pow (κ × D))) := by
        rw [(hu κ).2 n]
    _ ≤ _ := core_arithmetic_le_of_matrix_lem_78 T ω t (ε n) n

theorem core_arithmetic_eq_of_prime_lem_88 {P : Nat.Primes} (hT : T.MatrixLinearNs P) {ε : ℕ → O} (hε : IsIdealMemPred8 P ε)
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} (hu : CoreArithmeticStruct310 T ω ε u) {Γ : Type} [Group Γ]
    (a : T.ConvexMeasureNs1594 Γ) (g : Γ) : a.app g (u κ) = u κ := by
  have h_step_hyp_12022 : T.o.pow (κ × D) ∈ T.C (κ × D) := Closed2.convex_measure_le_lem_3976
  have h_mem_hyp_2970 : u κ ∈ T.C (κ × D) := (hu κ).1
  have h_step_hyp_36276 : a.app g (u κ) ∈ T.C (κ × D) := a.mem g _ h_mem_hyp_2970
  have h_le_hyp_860 : ∀ n : ℕ, T.coreArithmeticDef_804 n (a.app g (u κ)) = T.coreArithmeticDef_804 n (u κ) := by
    intro n
    have h_lt_hyp_808 : T.tensorPower n (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.submodule_lt_lem_10 _ _ h_step_hyp_12022
    have hsC : matrixDef_708 T ω (ε n) (T.o.pow (κ × D)) ∈ T.C (κ × D) := T.matrix_mem_fld_2 _ _ h_step_hyp_12022
    simp only [Closed2.coreArithmeticDef_804]
    calc a.app g (u κ) ⊔ T.tensorPower n (T.o.pow (κ × D)) = a.app g (u κ ⊔ T.tensorPower n (T.o.pow (κ × D))) := by
          rw [a.sup g _ h_mem_hyp_2970 _ h_lt_hyp_808, a.convex_measure_mem_lem_80]
      _ = a.app g (matrixDef_708 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.tensorPower n (T.o.pow (κ × D))) := by
          rw [(hu κ).2 n]
      _ = matrixDef_708 T ω (ε n) (T.o.pow (κ × D)) ⊔ T.tensorPower n (T.o.pow (κ × D)) := by
          rw [a.sup g _ hsC _ h_lt_hyp_808, a.convex_measure_mem_lem_80]
          congr 1
          simp only [matrixDef_708, matrixMatrixDef_244]
          rw [a.map g _ _ h_step_hyp_12022, a.o g]
      _ = u κ ⊔ T.tensorPower n (T.o.pow (κ × D)) := ((hu κ).2 n).symm
  exact le_antisymm (Closed2.convex_measure_le_lem_3230 h_step_hyp_36276 h_mem_hyp_2970 fun n => (h_le_hyp_860 n).symm ▸ le_sup_left)
    (Closed2.convex_measure_le_lem_3230 h_mem_hyp_2970 h_step_hyp_36276 fun n => (h_le_hyp_860 n) ▸ le_sup_left)

end AnalyticZeroFree.Field
