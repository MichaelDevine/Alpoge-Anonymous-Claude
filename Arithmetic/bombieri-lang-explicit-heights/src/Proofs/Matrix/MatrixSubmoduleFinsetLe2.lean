module

public import Proofs.Measure.MeasurePolyFilter

@[expose] public section

namespace aux_sym_4249.aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {n : ℕ} {U : Fin n → M.Sub Unit} {T : Matrix (Fin n) (Fin n) K}

theorem aux_le_lem_9292 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) : (aux_sym_3244 U).map T ≤ aux_sym_3244 U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (aux_iff_lem_857 U _).2 fun i => ?_
  have e : (fun _ : Unit => aux_sym_47 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [aux_sym_47]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((aux_iff_lem_857 U x).1 hx j))

theorem aux_eq_lem_8513 (hU : Monotone U) (hT : ∀ i j, i < j → T i j = 0) (hd : ∀ i, T i i ≠ 0) :
    (aux_sym_3244 U).aux_sym_254 T = aux_sym_3244 U := by
  refine le_antisymm (fun x hx => (aux_iff_lem_857 U x).2 fun i => ?_) fun x hx => aux_le_lem_9292 hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e : (fun _ : Unit => x i) = (T i i)⁻¹ • ((fun _ : Unit => aux_sym_47 M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _ : Unit => x j) := by
      funext u
      simp [aux_sym_47, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((aux_iff_lem_857 U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _

end aux_sym_4249.aux_sym_10033
