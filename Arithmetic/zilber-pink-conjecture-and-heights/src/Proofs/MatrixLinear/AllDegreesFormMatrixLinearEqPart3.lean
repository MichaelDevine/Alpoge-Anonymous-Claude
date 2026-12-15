import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticEqPart5

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

section h_step_hyp_40734
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem matrix_linear_eq_lem_10456 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    lin_indep_eq_lem b (IsCoreArithmeticExistsPred526 𝔽 f) = IsCoreArithmeticExistsPred526 ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [lin_indep_eq_lem, IsCoreArithmeticExistsPred526, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end h_step_hyp_40734

namespace WittSubspaceNs156
variable {T T' : Closed2} {n : Type} [Fintype n] [DecidableEq n] (h : WittSubspaceNs156 T T' n) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem card_iff_lem_50 (S : T'.Sub ι) : T'.ConvexMeasureNs26 S ↔ T.ConvexMeasureNs26 (h.e ι S) := by
  unfold Closed2.ConvexMeasureNs26
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.tensorPower, ← h.tensorPower, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem card_eq_lem_384 (S : T'.Sub ι) : T.artinGaloisDef_56 (h.e ι S) = Fintype.card n * T'.artinGaloisDef_56 S := by
  unfold Closed2.artinGaloisDef_56
  rw [← h.o ι, ← h.tensorPower, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem witt_subspace_eq_zero_of_prime_lem_2 {ℓ : ℕ} (hT : T.MatrixLinearNs ℓ) : T'.MatrixLinearNs ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, finrank_matrix_lt_lem_4, h.tensorPower]
  exact hT _ ((h.mem S).1 hS) q hq

theorem matrix_linear_eq_lem_3066 (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.convex_measure_eq_lem_4092 S') = (h.e ι S).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, (h.e _).map_inf, h.comap, h.comap, matrix_lt_lem_130, matrix_lt_lem_130]

theorem matrix_linear_eq_lem_10182 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [CoreArithmeticNs170.Sub.matrix_mem_lem_262] using h.o Unit

end WittSubspaceNs156

namespace MatrixLinearStableNs
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : ConvexMeasureNs826.{0} ℚ}
  {N : ConvexMeasureNs826.{0} 𝔽} (st : MatrixLinearStableNs b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_linear_eq_lem_3066 (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.convex_measure_eq_lem_4092 S') = (st.e ι S).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_10700, map_inf, st.comap, st.comap, matrix_linear_eq_lem_10456, matrix_linear_eq_lem_10456]

theorem matrix_linear_eq_of_matrix_lem_1086 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matrixMatrixDef_262 𝔽 t)) = (st.e ι S).map (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 n t)) := by
  rw [st.map, core_arithmetic_eq_of_matrix_lem_664]

theorem matrix_linear_eq_of_matrix_lem_1408 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 t)) = (st.e κ S).tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (matrixMatrixDef_176 n t)) := by
  rw [st.comap, core_arithmetic_eq_of_matrix_lem_664]

end MatrixLinearStableNs

theorem matrix_eq_lem_1802 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_12, matrix_eq_zero_lem_30, polynomial_rings_mem_lem_82, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end Arithmetic2.AllDegreesForm
