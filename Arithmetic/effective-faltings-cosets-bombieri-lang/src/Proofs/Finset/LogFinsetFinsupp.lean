module
public import Proofs.Galois.GaloisNumberFieldMvpolyDefs

@[expose] public section

namespace aux_sym_5167.aux_sym_10678.Loc

theorem aux_decl_1018 : aux_sym_2669 := by
  intro V Ps _ hP
  have hfac : ∀ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q = (V.factorization q : ℝ) * Real.log q :=
    fun q hq => by rw [Nat.factorization_def V (hP q hq)]
  rw [Finset.sum_congr rfl hfac, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  calc ∑ q ∈ Ps, (V.factorization q : ℝ) * Real.log q
      = ∑ q ∈ Ps ∩ V.factorization.support, (V.factorization q : ℝ) * Real.log q := by
        refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
        intro q hq hq'
        have h0 : V.factorization q = 0 := by
          by_contra aux_sym_8036
          exact hq' (Finset.mem_inter.2 ⟨hq, Finsupp.mem_support_iff.2 aux_sym_8036⟩)
        simp [h0]
    _ ≤ ∑ q ∈ V.factorization.support, (V.factorization q : ℝ) * Real.log q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q))

end aux_sym_5167.aux_sym_10678.Loc
