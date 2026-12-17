module
public import Proofs.MvPolynomial.MvpolyPolyFinset24

@[expose] public section

namespace aux_sym_5167.AuxNs288.AuxNs3840
open MvPolynomial aux_sym_5167.AuxNs288.AuxNs4518

private lemma mvpoly_lem_174 (f : aux_sym_3199) (hf : f ≠ 0) : AuxNs103 f 1 f.totalDegree := by
  have hw : ∀ m : Fin 2 →₀ ℕ, wt 1 m = ((m.sum fun _ e => e : ℕ) : ℚ) := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hw]
    exact_mod_cast le_totalDegree hm
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      fun s => s.sum fun _ e => e
    exact ⟨m, hm, by rw [hw, totalDegree, he]⟩

theorem aux_sym_9550 : auxDef_1092 := by
  intro aux_sym_5603 hRoot h_step_17875 hOdd aux_sym_9179 hEven f a aux_sym_8921 ha hirr
  have hf : f ≠ 0 := by
    rintro rfl
    simp at aux_sym_8921
  have htop := mvpoly_lem_174 f hf
  rcases Nat.eq_zero_or_pos (aux_sym_199 f 1 f.totalDegree a) with h0 | hpos
  · exact Or.inl (aux_sym_5603 f a aux_sym_8921 ha h0)
  have hnr : ¬ ((1 : ℚ).num = 1 ∧ ∃ r : ℚ, a ^ (1 : ℚ).den = r) := by
    rintro ⟨-, r, hr⟩
    exact hirr ⟨r, by simpa using hr.symm⟩
  rcases hRoot f 1 f.totalDegree a htop one_pos le_rfl ha hpos hnr with
    h | ⟨h, -⟩ | ⟨-, hμ, aux_sym_2099⟩ | ⟨-, hμ, hk, aux_sym_2099⟩ | ⟨hμ, -⟩
  · exact Or.inl (h_step_17875 f 1 f.totalDegree a htop one_pos le_rfl ha hpos h)
  · norm_num at h
  · set k := aux_sym_199 f 1 f.totalDegree a with h_step_4589
    rw [hμ] at htop h_step_4589
    exact Or.inl (hOdd f k a htop ha hirr aux_sym_2099 hpos h_step_4589.symm)
  · set k := aux_sym_199 f 1 f.totalDegree a with h_step_4589
    rw [hμ] at htop h_step_4589
    rcases aux_sym_9179 f k a htop aux_sym_2099 hk h_step_4589.symm with h_step_12496 | ⟨b, hb⟩
    · exact Or.inr h_step_12496
    · exact Or.inl (hEven f k a b hirr aux_sym_2099 hk hb)
  · have : (f.totalDegree : ℚ) = 2 := hμ
    have : f.totalDegree = 2 := by exact_mod_cast this
    omega

end aux_sym_5167.AuxNs288.AuxNs3840
