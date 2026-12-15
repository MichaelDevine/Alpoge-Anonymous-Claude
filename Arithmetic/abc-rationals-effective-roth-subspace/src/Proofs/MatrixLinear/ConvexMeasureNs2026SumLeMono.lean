module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4

@[expose] public section

namespace PlacedTensorLiouville.ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem sum_le_of_mono_lem (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) : (sum_eq_of_has_deriv_lem U).map T ≤ sum_eq_of_has_deriv_lem U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 U _).2 fun i => ?_
  have e : (fun _ : Unit => arithmeticAction M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [arithmeticAction]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((matrix_linear_iff_lem_502 U x).1 hx j))

theorem matrix_linear_eq_of_mono_lem_6 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (sum_eq_of_has_deriv_lem U).tensorLiouvilleDef_10 T = sum_eq_of_has_deriv_lem U := by
  refine le_antisymm (fun x hx => (matrix_linear_iff_lem_502 U x).2 fun i => ?_) fun x hx => sum_le_of_mono_lem hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => arithmeticAction M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [arithmeticAction, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((matrix_linear_iff_lem_502 U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end PlacedTensorLiouville.ConvexMeasureNs2026
