module
public import Proofs.MvPolynomial.MvpolyPolyPrime

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs3439

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

theorem aux_lem_17360 : auxDef_7460 := by
  intro h_step_46459 𝒞 p _ k _ x g w P hI hP hg aux_sym_8036 hw
  by_contra! aux_sym_6647
  have hpos : ∀ y, 0 < 𝒞.wt y → (x (.inr y)).coeff 0 = 0 :=
    h_step_46459 𝒞 k (fun l => (x l).coeff 0) (fun G hG => coeff_aeval_eq_zero_of_mvpoly_lem_3 (hI G hG)) aux_sym_6647
  rw [P.as_sum, map_sum] at aux_sym_8036
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
  rw [ev, aeval_monomial] at hsne
  have aux_sym_1515 : ∀ v ∈ s.support, (x v.1.1).coeff v.1.2 ≠ 0 := fun v aux_sym_6589 h0 => hsne <| by
    rw [Finsupp.prod, Finset.prod_eq_zero aux_sym_6589 (by rw [h0, zero_pow (Finsupp.mem_support_iff.mp aux_sym_6589)]),
      mul_zero]
  have h_step_39268 : ∀ v ∈ s.support, 𝒞.aux_sym_257 v.1.1 * p ^ v.1.2 = p * v.1.2 := by
    intro v aux_sym_6589
    rcases aux_sym_7603 v with ⟨m | y, rfl⟩ | ⟨m, rfl⟩
    · exact absurd (aux_sym_6647 m) (aux_sym_1515 _ aux_sym_6589)
    · have hy : 𝒞.wt y = 0 := by
        by_contra h
        exact aux_sym_1515 _ aux_sym_6589 (hpos y (Nat.pos_of_ne_zero h))
      simp [aux_decl_236, Cone.aux_sym_257, hy]
    · simp [auxDef_6998, Cone.aux_sym_257]
  have hw' : w = p * Finsupp.weight (fun v : aux_sym_384 𝒞.depth => v.1.2) s := by
    rw [← hP (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
      Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    rw [smul_eq_mul, smul_eq_mul, h_step_39268 v aux_sym_6589, mul_left_comm]
  have hle := (le_weightedTotalDegree _ hs).trans hg
  rcases hw with hdvd | hlt
  · exact hdvd ⟨_, hw'⟩
  · rw [hw'] at hlt
    exact absurd hlt (not_lt.mpr (Nat.mul_le_mul_left p hle))

end aux_sym_5167.aux_sym_6953.AuxNs3439
