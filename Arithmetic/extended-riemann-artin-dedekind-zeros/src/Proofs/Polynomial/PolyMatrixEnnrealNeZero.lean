module

public import Proofs.Polynomial.PolyMatrixFinset15
public import Proofs.Matrix.MatrixSubmoduleEnnrealEq8
public import Proofs.Polynomial.PolyMatrixFinsetEq3

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

namespace AuxNs5911

variable {A : aux_sym_279} {k : ℕ}

theorem aux_ne_zero_lem_217 (F : AuxNs5834 A k) (v : Fin k) : F.aux_sym_8326 v ≠ 0 := by
  unfold AuxNs5834.aux_sym_8326 AuxNs5834.polyFinsetProdDef_3
  rw [Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem matrix_injective_lem_24 (F : AuxNs5834 A k) : Function.Injective F.AuxNs51.mulVec := by
  intro x y hxy
  funext aux_sym_1850
  obtain ⟨Q, hQ⟩ := matrix_eq_lem_202 F aux_sym_1850.2
  have h := congrArg Q.mulVec hxy
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
  have hc : F.aux_sym_8326 aux_sym_1850.2 ^ (2 * (2 * F.aux_sym_7579)) ≠ 0 := pow_ne_zero _ (aux_ne_zero_lem_217 F aux_sym_1850.2)
  have h2 := congrFun (smul_right_injective _ hc h) aux_sym_1850.1
  simpa [Matrix.mulVec, dotProduct, aux_sym_10991] using h2

theorem aux_sym_6850 {ι : Type} [Fintype ι] {U U' : A.M.Sub ι} (h : U ≤ U') : aux_sym_3844.aux_sym_6360 U ≤ aux_sym_3844.aux_sym_6360 U' := by
  unfold aux_sym_3844.aux_sym_6360
  refine ENNReal.toReal_mono (aux_sym_3844.aux_ne_lem_71 _ _) ?_
  have h1 := AuxStruct318.aux_le_lem_8682 _ U' ⊥ U
  rwa [inf_eq_right.2 h, inf_comm, A.M.fld_2898] at h1

end AuxNs5911

namespace AuxNs5834

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)

theorem ennreal_le_lem_19 (ℓ : Nat.Primes) (T T' : Fin k → A.M.Sub (Fin (2 * F.aux_sym_7579))) (v : Fin k)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 T) ≤ A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 T') +
      ENNReal.ofReal (F.auxDef_12490 ℓ v * (aux_sym_3844.aux_sym_6360 (T v) - aux_sym_3844.aux_sym_6360 (T' v))) := by
  obtain ⟨Q, hQ⟩ := AuxNs5911.matrix_eq_lem_202 F v
  have hd := AuxNs5911.aux_ne_zero_lem_217 F v
  have h := AuxNs5911.ennreal_le_of_matrix_lem_2 ℓ F.AuxNs51 Q (pow_ne_zero (2 * (2 * F.aux_sym_7579)) hd) v hQ T T' hoff hle
  have he : (padicValInt ℓ (F.aux_sym_8326 v ^ (2 * (2 * F.aux_sym_7579))) : ℝ) = F.auxDef_12490 ℓ v := by
    haveI := Fact.mk ℓ.2
    have hp : padicValInt ℓ (F.aux_sym_8326 v ^ (2 * (2 * F.aux_sym_7579))) = 2 * (2 * F.aux_sym_7579) * padicValInt ℓ (F.aux_sym_8326 v) := by
      simp only [padicValInt, Int.natAbs_pow, padicValNat.pow]
    rw [hp]
    unfold AuxNs5834.auxDef_12490
    push_cast
    ring
  rwa [he] at h

theorem ennreal_sum_le_lem_4 (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (h_step_25814 : b ∣ 2 * F.aux_sym_7579)
    {B : ℕ → AuxNs4727 A.M} (hB : Antitone B) (hfin : ∀ i, (B i).AuxNs586) :
    A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (F.auxDef_3948 b B) ≤
      A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 F.S + ENNReal.ofReal (∑ v, F.auxDef_12490 ℓ v * F.delta b B v) := by
  classical
  let U : Finset (Fin k) → Fin k → A.M.Sub (Fin (2 * F.aux_sym_7579)) := fun s w =>
    if w ∈ s then F.aux_sym_8519 b B w ⊓ aux_sym_640 (F.E.z w) F.aux_sym_7579 else F.aux_sym_8519 b B w
  have he0 : ∀ v, 0 ≤ F.auxDef_12490 ℓ v := fun v => by
    unfold AuxNs5834.auxDef_12490
    positivity
  have aux_sym_6653 : ∀ v, 0 ≤ F.delta b B v := fun v =>
    sub_nonneg.2 (AuxNs5911.aux_sym_6850 inf_le_left)
  have aux_sym_5024 : ∀ s : Finset (Fin k), A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 (U ∅)) ≤
      A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 (U s)) + ENNReal.ofReal (∑ v ∈ s, F.auxDef_12490 ℓ v * F.delta b B v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hoff : ∀ w, w ≠ a → U (insert a s) w = U s w := fun w hw => by
        simp only [U, Finset.mem_insert, hw, false_or]
      have hle : U (insert a s) a ≤ U s a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        exact inf_le_left
      have hlg : aux_sym_3844.aux_sym_6360 (U s a) - aux_sym_3844.aux_sym_6360 (U (insert a s) a) = F.delta b B a := by
        simp only [U, Finset.mem_insert, true_or, if_true, ha, if_false]
        rfl
      have h1 := F.ennreal_le_lem_19 ℓ (U s) (U (insert a s)) a hoff hle
      rw [hlg] at h1
      calc A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 (U ∅))
          ≤ A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 (U s)) + ENNReal.ofReal (∑ v ∈ s, F.auxDef_12490 ℓ v * F.delta b B v) := ih
        _ ≤ A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 (U (insert a s))) + ENNReal.ofReal (F.auxDef_12490 ℓ a * F.delta b B a) +
            ENNReal.ofReal (∑ v ∈ s, F.auxDef_12490 ℓ v * F.delta b B v) := add_le_add h1 le_rfl
        _ = A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 (U (insert a s))) +
            ENNReal.ofReal (∑ v ∈ insert a s, F.auxDef_12490 ℓ v * F.delta b B v) := by
          rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg (he0 a) (aux_sym_6653 a))
            (Finset.sum_nonneg fun v _ => mul_nonneg (he0 v) (aux_sym_6653 v)), Finset.sum_insert ha]
  have h0 : AuxStruct26.Sub.aux_decl_151 (U ∅) = F.auxDef_3948 b B := by
    unfold AuxNs5834.auxDef_3948
    congr 1
  have hS : AuxStruct26.Sub.aux_decl_151 (U Finset.univ) ≤ F.S := AuxStruct26.Sub.aux_le_lem_84 fun w => by
    simp only [U, Finset.mem_univ, if_true]
    exact inf_le_right
  rw [← h0]
  calc A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 (U ∅))
      ≤ A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 (AuxStruct26.Sub.aux_decl_151 (U Finset.univ)) +
          ENNReal.ofReal (∑ v, F.auxDef_12490 ℓ v * F.delta b B v) := aux_sym_5024 Finset.univ
    _ ≤ A.matrixEnnrealNnrealDef_2 ℓ F.AuxNs51 F.S + ENNReal.ofReal (∑ v, F.auxDef_12490 ℓ v * F.delta b B v) :=
        add_le_add (le_of_matrix_lem_197 ℓ (AuxNs5911.matrix_injective_lem_24 F) hS) le_rfl

end AuxNs5834

end aux_sym_10207.aux_sym_4778
