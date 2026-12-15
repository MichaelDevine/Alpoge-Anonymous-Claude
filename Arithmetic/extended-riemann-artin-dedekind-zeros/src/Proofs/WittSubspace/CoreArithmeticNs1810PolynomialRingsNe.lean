module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852
public import Proofs.WittSubspace.WittSubspaceNs1044WittSubspaceEq
public import Proofs.CombinatoricsGraph.WittSubspaceNs1044PolyCoeffEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

namespace WittSubspaceNs1044

variable {A : MatrixLinearNs110} {k : ℕ}

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 (F : WittSubspaceNs1028 A k) (v : Fin k) : F.matrix_linear_eq_lem_10600 v ≠ 0 := by
  unfold WittSubspaceNs1028.matrix_linear_eq_lem_10600 WittSubspaceNs1028.polyProdDef_6
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem inj_eq_lem_476 (F : WittSubspaceNs1028 A k) : Function.Injective F.MatrixLinearNs16.mulVec := by
  intro x y hxy
  funext core_arithmetic_iff_lem_206
  obtain ⟨Q, hQ⟩ := matrix_eq_lem_1796 F core_arithmetic_iff_lem_206.2
  have h := congrArg Q.mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
  have hc : F.matrix_linear_eq_lem_10600 core_arithmetic_iff_lem_206.2 ^ (2 * (2 * F.MatrixLinearNs1918)) ≠ 0 := pow_ne_zero _ (polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 F core_arithmetic_iff_lem_206.2)
  have h2 := congrFun (smul_right_injective _ hc h) core_arithmetic_iff_lem_206.1
  simpa [Matrix.mulVec, dotProduct, IsCoreArithmeticExistsPred526] using h2

theorem log_sum_prod_ne_zero_lem {ι : Type} [Fintype ι] {U U' : A.M.Sub ι} (h : U ≤ U') : ConvexMeasureNs826.matrixLinearDef_900 U ≤ ConvexMeasureNs826.matrixLinearDef_900 U' := by
  unfold ConvexMeasureNs826.matrixLinearDef_900
  refine ENNReal.toReal_mono (ConvexMeasureNs826.core_arithmetic_ne_of_matrix_lem _ _) ?_
  have h1 := CoreArithmeticNs3730.convex_measure_le_lem_3536 _ U' ⊥ U
  rwa [inf_eq_right.2 h, inf_comm, A.M.prop_fld_2318] at h1

end WittSubspaceNs1044

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

theorem witt_subspace_le_of_prime_lem_36 (ℓ : Nat.Primes) (T T' : Fin k → A.M.Sub (Fin (2 * F.MatrixLinearNs1918))) (v : Fin k)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 T) ≤ A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 T') +
      ENNReal.ofReal (F.padicValMatrixPrimeDef ℓ v * (ConvexMeasureNs826.matrixLinearDef_900 (T v) - ConvexMeasureNs826.matrixLinearDef_900 (T' v))) := by
  obtain ⟨Q, hQ⟩ := WittSubspaceNs1044.matrix_eq_lem_1796 F v
  have hd := WittSubspaceNs1044.polynomial_rings_ne_zero_of_mvpoly_poly_lem_18 F v
  have h := WittSubspaceNs1044.padic_val_le_of_matrix_prime_lem_2 ℓ F.MatrixLinearNs16 Q (pow_ne_zero (2 * (2 * F.MatrixLinearNs1918)) hd) v hQ T T' hoff hle
  have he : (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v ^ (2 * (2 * F.MatrixLinearNs1918))) : ℝ) = F.padicValMatrixPrimeDef ℓ v := by
    haveI := Fact.mk ℓ.2
    have hp : padicValInt ℓ (F.matrix_linear_eq_lem_10600 v ^ (2 * (2 * F.MatrixLinearNs1918))) = 2 * (2 * F.MatrixLinearNs1918) * padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) := by
      simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [hp]
    unfold WittSubspaceNs1028.padicValMatrixPrimeDef
    push_cast
    ring
  rwa [he] at h

theorem sum_le_of_prime_lem_46 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * F.MatrixLinearNs1918)
    {B : ℕ → MatrixLinearNs1896 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).ConvexMeasureNs128) :
    A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (F.wittSubspaceDef_330 b B) ≤
      A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 F.S + ENNReal.ofReal (∑ v, F.padicValMatrixPrimeDef ℓ v * F.delta b B v) := by
  classical
  let U : Finset (Fin k) → Fin k → A.M.Sub (Fin (2 * F.MatrixLinearNs1918)) := fun s w =>
    if w ∈ s then F.AbsAbsVariant b B w ⊓ matrixDef_52 (F.E.z w) F.MatrixLinearNs1918 else F.AbsAbsVariant b B w
  have he0 : ∀ v, 0 ≤ F.padicValMatrixPrimeDef ℓ v := fun v => by
    unfold WittSubspaceNs1028.padicValMatrixPrimeDef
    positivity
  have core_arithmetic_exists_lem_828 : ∀ v, 0 ≤ F.delta b B v := fun v =>
    sub_nonneg.2 (WittSubspaceNs1044.log_sum_prod_ne_zero_lem inf_le_left)
  have core_arithmetic_exists_lem_630 : ∀ s : Finset (Fin k), A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U ∅)) ≤
      A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U s)) + ENNReal.ofReal (∑ v ∈ s, F.padicValMatrixPrimeDef ℓ v * F.delta b B v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hoff : ∀ w, w ≠ a → U (insert a s) w = U s w := fun w hw => by
        simp only [U, Finset.mem_insert, hw, false_or]
      have hle : U (insert a s) a ≤ U s a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        exact inf_le_left
      have hlg : ConvexMeasureNs826.matrixLinearDef_900 (U s a) - ConvexMeasureNs826.matrixLinearDef_900 (U (insert a s) a) = F.delta b B a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        rfl
      have h1 := F.witt_subspace_le_of_prime_lem_36 ℓ (U s) (U (insert a s)) a hoff hle
      rw [hlg] at h1
      calc A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U ∅))
          ≤ A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U s)) + ENNReal.ofReal (∑ v ∈ s, F.padicValMatrixPrimeDef ℓ v * F.delta b B v) := ih
        _ ≤ A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U (insert a s))) + ENNReal.ofReal (F.padicValMatrixPrimeDef ℓ a * F.delta b B a) +
            ENNReal.ofReal (∑ v ∈ s, F.padicValMatrixPrimeDef ℓ v * F.delta b B v) := add_le_add h1 le_rfl
        _ = A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U (insert a s))) +
            ENNReal.ofReal (∑ v ∈ insert a s, F.padicValMatrixPrimeDef ℓ v * F.delta b B v) := by
          rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (he0 a) (core_arithmetic_exists_lem_828 a))
            (Finset.sum_nonneg fun v _ => mul_nonneg (he0 v) (core_arithmetic_exists_lem_828 v)), Finset.sum_insert ha]
  have h0 : CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U ∅) = F.wittSubspaceDef_330 b B := by
    unfold WittSubspaceNs1028.wittSubspaceDef_330
    congr 1
  have hS : CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U Finset.univ) ≤ F.S := CoreArithmeticNs170.Sub.matrix_linear_le_lem_38 fun w => by
    simp only [U, Finset.mem_univ, if_true]
    exact inf_le_right
  rw [← h0]
  calc A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U ∅))
      ≤ A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 (CoreArithmeticNs170.Sub.coreArithmeticDef_34 (U Finset.univ)) +
          ENNReal.ofReal (∑ v, F.padicValMatrixPrimeDef ℓ v * F.delta b B v) := core_arithmetic_exists_lem_630 Finset.univ
    _ ≤ A.matrixMatrixPrimeDef ℓ F.MatrixLinearNs16 F.S + ENNReal.ofReal (∑ v, F.padicValMatrixPrimeDef ℓ v * F.delta b B v) :=
        add_le_add (witt_subspace_le_of_matrix_prime_lem_8 ℓ (WittSubspaceNs1044.inj_eq_lem_476 F) hS) le_rfl

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
