import Proofs.NumberField.NumberFieldPlaceMatrix2

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module Matrix
open aux_sym_5167.One (lead)

namespace AuxNs5341
variable {F ι : Type} [Field F] {s : ℕ}

theorem eq_of_matrix_lem_246 [Fintype ι] (A : Matrix ι ι F) (V : Matrix ι (Fin s) F)
    (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    A * matrixDef_315 V C j = (A * (V * C)).submatrix id (Fin.castLE j.is_le) := by
  ext i k
  simp [matrixDef_315, Matrix.mul_apply]

theorem aux_lem_131 (τ₀ : Fin s → ι) (j : Fin (s + 1)) (τ : Fin j → ι) :
    ∃ τ' : Fin s → ι, τ' ∘ Fin.castLE j.is_le = τ := by
  refine ⟨fun k => if h : k.val < j.val then τ ⟨k.val, h⟩ else τ₀ k, ?_⟩
  funext k
  simp [Fin.castLE, k.isLt]

theorem nonempty_of_matrix_lem [Fintype ι] (V : Matrix ι (Fin s) F) (hV : Function.Injective V.mulVec) :
    Nonempty (Fin s → ι) := by
  by_cases hι : Nonempty ι
  · exact ⟨fun _ => hι.some⟩
  · rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs
      exact ⟨Fin.elim0⟩
    · exfalso
      have aux_sym_8036 : (Pi.single (⟨0, hs⟩ : Fin s) (1 : F) : Fin s → F) ≠ 0 := by
        intro h
        have := congrFun h ⟨0, hs⟩
        simp at this
      exact aux_sym_8036 (hV (funext fun i => (hι ⟨i⟩).elim))

theorem sum_lem_119 (j : Fin (s + 1)) (f : Fin s → ℝ) :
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

end AuxNs5341

open AuxNs5341 in
theorem aux_lem_7418 : AuxNs5341 := by
  intro h_step_45528 aux_sym_3059 F ι _ _ _ _ s V Φ S hSt C hC j T o o' ho ho'
  obtain ⟨h_step_54071, aux_sym_8203, aux_sym_2965⟩ := h_step_45528 F ι s V Φ S hSt C hC j
  obtain ⟨τ₀⟩ := nonempty_of_matrix_lem V hSt.1
  have key := aux_sym_3059 F ι j (matrixDef_315 V C j) Φ S h_step_54071 aux_sym_8203 T o o' ?_ ?_
  · rw [← sum_lem_119 j (fun k => Real.log (placeMatrixISupDef V (fun i => C i k)))]
    simpa only [aux_sym_2965] using key
  · intro w hw τ
    obtain ⟨τ', hτ'⟩ := aux_lem_131 τ₀ j τ
    have h := ho w hw τ'
    rw [eq_of_matrix_lem_246, Matrix.submatrix_submatrix, ← hτ']
    simpa [lead] using h
  · intro w τ
    obtain ⟨τ', hτ'⟩ := aux_lem_131 τ₀ j τ
    have h := ho' w τ'
    rw [← hτ']
    simpa [lead, matrixDef_315, Matrix.submatrix_submatrix] using h

end aux_sym_5167.AuxNs1036
