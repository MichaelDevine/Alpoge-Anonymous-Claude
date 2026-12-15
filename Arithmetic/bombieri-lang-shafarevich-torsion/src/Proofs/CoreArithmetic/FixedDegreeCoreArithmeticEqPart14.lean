import Proofs.WittSubspace.FixedDegreeDefsMatrixMatrix268

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Matrix
open Arithmetic2.One (lead)

namespace CoreArithmeticNs3116
variable {F ι : Type} [Field F] {s : ℕ}

theorem core_arithmetic_eq_of_matrix_lem_230 [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * matrixMatrixDef_268 V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [matrixMatrixDef_268, Matrix.mul_apply]

theorem convex_measure_nonempty_lem (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem core_arithmetic_nonempty_of_matrix_inj_lem [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have coeff_ne_zero_of_val_lem : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact coeff_ne_zero_of_val_lem (hV (funext fun i => (hι ⟨i⟩).elim))

theorem core_arithmetic_lt_of_sum_lem_2 (j : Fin (s + 1)) (f : Fin s → ℝ) :
    ∑ k : Fin j, f (Fin.castLE j.is_le k) = ∑ k : Fin s with k.val < j.val, f k := by
  refine Finset.sum_nbij (fun k => Fin.castLE j.is_le k) ?_ ?_ ?_ ?_
  · intro k _
    simp [Fin.castLE, k.isLt]
  · intro a _ b _ h
    exact Fin.castLE_injective _ h
  · intro k hk
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
    exact ⟨⟨k.val, hk⟩, by simp, rfl⟩
  · intro k _
    rfl

end CoreArithmeticNs3116

open CoreArithmeticNs3116 in
theorem core_arithmetic_eq_lem_5742 : CoreArithmeticNs3116 := by
  intro h_step_hyp_51402 val_fld_1746 F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨h_step_hyp_61112, val_fld_5000, log_height_finrank_log_le_lem_8⟩ := h_step_hyp_51402 F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := core_arithmetic_nonempty_of_matrix_inj_lem V hSt.1
  have key := val_fld_1746 F ι j (matrixMatrixDef_268 V C j) Φ S h_step_hyp_61112 val_fld_5000 T o o' ?_ ?_
  · rw [← core_arithmetic_lt_of_sum_lem_2 j (fun k => Real.log (infPlaceFinPlaceMatrixDef V (fun i => C i k)))]
    simpa only [log_height_finrank_log_le_lem_8] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := convex_measure_nonempty_lem τ₀ j τ
    have h := ho w hw τ'
    rw [core_arithmetic_eq_of_matrix_lem_230, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := convex_measure_nonempty_lem τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, matrixMatrixDef_268, Matrix.submatrix_submatrix] using h

end Arithmetic2.FixedDegree
