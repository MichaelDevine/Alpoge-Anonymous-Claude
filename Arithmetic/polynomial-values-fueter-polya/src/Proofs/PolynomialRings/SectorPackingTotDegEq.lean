module
public import Proofs.PolynomialRings.SectorPacking

@[expose] public section

namespace Arithmetic2.Deduction.SectorPacking
open MvPolynomial Arithmetic2.Deduction.BinaryValues

private lemma tot_deg_eq_lem_18 (f : BinaryPolynomial) (hf : f ≠ 0) : CoreArithmeticNs54 f 1 f.totalDegree := by
  have hw : ∀ m : Fin 2 →₀ ℕ, wt 1 m = ((m.sum fun _ e => e : ℕ) : ℚ) := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hw]
    exact_mod_cast le_totalDegree hm
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      fun s => s.sum fun _ e => e
    exact ⟨m, hm, by rw [hw, totalDegree, he]⟩

theorem polynomial_rings_ne_zero_lem_430 : IsPolynomialRingsEqPred72 := by
  intro zmodZmodDef_144 hRoot h_step_hyp_20206 hOdd formHeight hEven f a IsPolyCoeffNatDegLePred6 ha hirr
  have hf : f ≠ 0 := by
    rintro rfl
    simp at IsPolyCoeffNatDegLePred6
  have htop := tot_deg_eq_lem_18 f hf
  rcases Nat.eq_zero_or_pos (sumDef_10 f 1 f.totalDegree a) with h0 | hpos
  · exact Or.inl (zmodZmodDef_144 f a IsPolyCoeffNatDegLePred6 ha h0)
  have hnr : ¬ ((1 : ℚ).num = 1 ∧ ∃ r : ℚ, a ^ (1 : ℚ).den = r) := by
    rintro ⟨-, r, hr⟩
    exact hirr ⟨r, by simpa using hr.symm⟩
  rcases hRoot f 1 f.totalDegree a htop one_pos le_rfl ha hpos hnr with
    h | ⟨h, -⟩ | ⟨-, hμ, artin_galois_exists_of_submodule_matrix_lem⟩ | ⟨-, hμ, hk, artin_galois_exists_of_submodule_matrix_lem⟩ | ⟨hμ, -⟩
  · exact Or.inl (h_step_hyp_20206 f 1 f.totalDegree a htop one_pos le_rfl ha hpos h)
  · norm_num at h
  · set k := sumDef_10 f 1 f.totalDegree a with h_step_hyp_5224
    rw [hμ] at htop h_step_hyp_5224
    exact Or.inl (hOdd f k a htop ha hirr artin_galois_exists_of_submodule_matrix_lem hpos h_step_hyp_5224.symm)
  · set k := sumDef_10 f 1 f.totalDegree a with h_step_hyp_5224
    rw [hμ] at htop h_step_hyp_5224
    rcases formHeight f k a htop artin_galois_exists_of_submodule_matrix_lem hk h_step_hyp_5224.symm with h_step_hyp_14172 | ⟨b, hb⟩
    · exact Or.inr h_step_hyp_14172
    · exact Or.inl (hEven f k a b hirr artin_galois_exists_of_submodule_matrix_lem hk hb)
  · have : (f.totalDegree : ℚ) = 2 := hμ
    have : f.totalDegree = 2 := by exact_mod_cast this
    omega

end Arithmetic2.Deduction.SectorPacking
