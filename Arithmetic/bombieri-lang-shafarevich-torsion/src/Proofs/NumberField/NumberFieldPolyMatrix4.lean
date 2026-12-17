import Proofs.NumberField.NumberFieldMatrixLog3

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033 Polynomial

namespace AuxNs3790

variable {K : Type} [Field K]

def auxDef_2267 (e : ℕ) : Fin (e + 1) ≃ Unit ⊕ Fin e where
  toFun i := Fin.cases (Sum.inl ()) Sum.inr i
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := by cases i using Fin.cases <;> simp
  right_inv x := by rcases x with _ | j <;> simp

theorem aux_eq_lem_16502 (e : ℕ) : aux_sym_2775 K (auxDef_2267 e).symm * aux_sym_2775 K (auxDef_2267 e) = 1 := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_2775, Matrix.one_apply, eq_comm]

theorem aux_eq_lem_14471 (e : ℕ) : aux_sym_2775 K (auxDef_2267 e) * aux_sym_2775 K (auxDef_2267 e).symm = 1 := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_2775, Matrix.one_apply, eq_comm]

theorem aux_eq_lem_7278 (e : ℕ) :
    aux_sym_9362 K (aux_sym_2340 Unit (Fin e)) * aux_sym_2775 K (auxDef_2267 e) = aux_sym_8762 ((0 : K), 1) (e + 1) := by
  ext u i
  cases i using Fin.cases <;> simp [Matrix.mul_apply, aux_sym_2340, aux_sym_2775, auxDef_2267, aux_sym_8762, aux_sym_9362]

theorem aux_eq_lem_903 (e : ℕ) :
    aux_sym_2775 K (auxDef_2267 e).symm * aux_sym_9362 K (aux_sym_8832 Unit (Fin e)) = auxDef_4167 (1 : K) 0 e := by
  ext i j
  simp [Matrix.mul_apply, aux_sym_8832, aux_sym_2775, auxDef_2267, auxDef_4167, aux_sym_9362, Fin.ext_iff, eq_comm]
  split_ifs <;> simp_all

theorem coeff_eq_lem_69 (a : K) (n : ℕ) (i j : Fin n) :
    matrixDef_277 (matrixDef_184 a) n i j = ((X + C a) ^ (j : ℕ)).coeff i := by
  simp [matrixDef_277, polyMatrixDef_9, matrixDef_184]

theorem aux_eq_lem_3144 (a : K) (n : ℕ) :
    matrixDef_277 (matrixDef_184 a) n * matrixDef_277 (matrixDef_184 (-a)) n = 1 := by
  rw [← eq_of_matrix_lem_552, ← matrix_eq_lem_212 n]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixDef_184]

theorem aux_eq_lem_13755 (a : K) (n : ℕ) :
    matrixDef_277 (matrixDef_184 (-a)) n * matrixDef_277 (matrixDef_184 a) n = 1 := by
  simpa using aux_eq_lem_3144 (-a) n

theorem aux_lem_32570 (a : K) (e : ℕ) :
    matrixDef_277 (matrixDef_184 a) (e + 1) * auxDef_4167 (1 : K) 0 e = auxDef_4167 1 a e * matrixDef_277 (matrixDef_184 a) e := by
  ext i j
  have aux_sym_8921 : ((X + C a) ^ (j : ℕ)).natDegree < e := by
    rw [natDegree_pow, natDegree_X_add_C]
    simp
  have lhs : (matrixDef_277 (matrixDef_184 a) (e + 1) * auxDef_4167 (1 : K) 0 e) i j = ((X + C a) ^ ((j : ℕ) + 1)).coeff i := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
    · simp [coeff_eq_lem_69, auxDef_4167]
    · intro k _ hk
      have : (k : ℕ) ≠ j + 1 := fun h => hk (Fin.ext (by simpa using h))
      simp [auxDef_4167, this]
    · simp
  rw [lhs, pow_succ', Matrix.mul_apply]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' ((X + C a) ^ (j : ℕ)) aux_sym_8921, Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_eq_lem_69, aux_sym_1805, polyMatrixCoeffDef_3, mul_left_comm, coeff_C_mul, mul_comm]
  simp

end AuxNs3790

open AuxNs3790

theorem aux_lem_19828 : AuxNs3790 := by
  intro A k E s hs e
  have hσ : ∀ n, aux_sym_137 (matrixDef_277 (matrixDef_184 s) n) = matrixDef_277 (matrixDef_184 (s : A.F)) n := by
    intro n
    rw [aux_sym_137, eq_of_matrix_ring_hom_lem_38]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixDef_184]
  have h_step_36073 : ∀ n, A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 n) := fun n => (E.aux_lem_23312 (fun v => (E.fin v).2) n n).2
  have h_step_45987 : A.B.toAuxStruct53.AuxNs457 (auxDef_12954 E s (e + 1)) := AuxStruct26.AuxNs457.map _ (h_step_36073 _)
  have h_step_39233 : A.B.toAuxStruct53.AuxNs457 ((auxDef_12954 E s (e + 1)).map (aux_sym_2775 A.F (auxDef_2267 e))) :=
    AuxStruct26.AuxNs457.map _ h_step_45987
  have h_step_26491 := A.dg.cut _ h_step_39233
  have aux_sym_8919 := A.dg.reindex (auxDef_2267 e) _ h_step_45987
  have h_step_13495 : 0 ≤ A.B.aux_sym_358 (aux_sym_2340 Unit (Fin e)) ((auxDef_12954 E s (e + 1)).map (aux_sym_2775 A.F (auxDef_2267 e))) :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h_step_43446 : ((auxDef_12954 E s (e + 1)).map (aux_sym_2775 A.F (auxDef_2267 e))).map (aux_sym_9362 A.F (aux_sym_2340 Unit (Fin e))) =
      (E.aux_decl_973 (e + 1)).map (aux_sym_8762 ((s : A.F), 1) (e + 1)) := by
    rw [auxDef_12954, hσ, AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.aux_eq_lem_195, aux_eq_lem_7278, of_matrix_lem_360]
    simp [matrixDef_184]
  have hoff : E.aux_sym_10349 (-(s : A.F), -1) := by
    refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
    have h := hs.2 v
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378] at h ⊢
    intro h'
    exact h (by linear_combination -h')
  have aux_sym_10493 : ((auxDef_12954 E s (e + 1)).map (aux_sym_2775 A.F (auxDef_2267 e))).aux_sym_254 (aux_sym_9362 A.F (aux_sym_8832 Unit (Fin e))) =
      auxDef_12954 E s e := by
    rw [AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_14471 e) (aux_eq_lem_16502 e), AuxStruct26.Sub.aux_eq_lem_255,
      aux_eq_lem_903, auxDef_12954, auxDef_12954, hσ, hσ,
      AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_3144 _ _) (aux_eq_lem_13755 _ _),
      AuxStruct26.Sub.eq_of_matrix_lem_882 (aux_eq_lem_3144 _ _) (aux_eq_lem_13755 _ _),
      AuxStruct26.Sub.aux_eq_lem_255, aux_lem_32570, ← AuxStruct26.Sub.aux_eq_lem_255, aux_sym_10033.AuxStruct29.aux_eq_lem_15587 _ hoff]
  have hcard : ((Fintype.card (Unit ⊕ Fin e) : ℕ) : ℝ) = e + 1 := by simp [add_comm]
  rw [aux_sym_8919, h_step_43446, aux_sym_10493, hcard] at h_step_26491
  unfold AuxStruct6.aux_sym_377
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
