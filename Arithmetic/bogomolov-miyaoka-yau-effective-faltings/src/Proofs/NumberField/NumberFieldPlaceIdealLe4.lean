import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56

noncomputable section

namespace aux_sym_5167.AuxNs436.AuxNs2523

open NumberField aux_sym_5167.V

open Classical in
theorem aux_lem_504 {F B ι : Type} [Field F] [NumberField F] (size : AbsoluteValue F ℝ → ℝ)
    (aux_sym_7921 : FinitePlace F → ℝ) (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B) (b : FinitePlace F → B)
    (hinf : ∀ v : InfinitePlace F, size v.1 ≤ Real.log (v (j (a v))))
    (hfin : ∀ w : FinitePlace F, size w.1 ≤ Real.log (w (j (b w))) -
      (if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) + aux_sym_7921 w)
    (hS : (Function.support fun w : FinitePlace F => size w.1).Finite)
    (hA : (Function.support fun w : FinitePlace F => Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0).Finite)
    (hB : (Function.support aux_sym_7921).Finite) :
    ∑ v : InfinitePlace F, v.mult * size v.1 + ∑ᶠ w : FinitePlace F, size w.1 ≤
      aux_sym_5267 j u a b + ∑ᶠ w, aux_sym_7921 w := by
  unfold aux_sym_5267
  have e1 : ∑ᶠ w : FinitePlace F, size w.1 = ∑ w ∈ (hS.union (hA.union hB)).toFinset, size w.1 :=
    finsum_eq_sum_of_support_subset _ (by rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left)
  have e2 : ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
      ∑ w ∈ (hS.union (hA.union hB)).toFinset, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) :=
    finsum_eq_sum_of_support_subset _ (by
      rw [Set.Finite.coe_toFinset]; exact Set.subset_union_left.trans Set.subset_union_right)
  have aux_sym_7858 : ∑ᶠ w : FinitePlace F, aux_sym_7921 w = ∑ w ∈ (hS.union (hA.union hB)).toFinset, aux_sym_7921 w :=
    finsum_eq_sum_of_support_subset _ (by
      rw [Set.Finite.coe_toFinset]; exact Set.subset_union_right.trans Set.subset_union_right)
  have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * size v.1 ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (j (a v))) :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg _)
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ (hS.union (hA.union hB)).toFinset) => hfin w
  rw [Finset.sum_add_distrib] at h2
  rw [e1, e2, aux_sym_7858]
  linarith

end aux_sym_5167.AuxNs436.AuxNs2523
