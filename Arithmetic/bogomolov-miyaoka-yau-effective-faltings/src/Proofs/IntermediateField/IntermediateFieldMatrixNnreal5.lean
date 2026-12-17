import Proofs.IntermediateField.IntermediateFieldMatrixNnreal7

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem aux_sym_8624 : auxDef_3454 := by
  intro k hF hN hA L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc hcs
  obtain ⟨h0, h1⟩ := hA L Ω F t ht ι s hs0 J κ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  have h := k.aux_sym_5298 ht
  have hp : ∀ (x : aux_sym_9762 Ω F) (a : F), a ≠ 0 →
      AuxNs860 (fun b : aux_sym_3292 L t => aux_sym_6360 (b.1 (x.val (a / x.aux_sym_350 ^ x.aux_sym_61 a)))) 0 :=
    fun x a ha => h.product _ (aux_ne_zero_lem_462 k.aux_sym_5632 x ha).2.2
  have e := AuxNs860.le h
    ((AuxNs860.aux_sym_39 h E.support fun x _ => ((hp x σ hσ.1).aux_sym_60 h (aux_lem_25423 hF ht hs0 x)).aux_lem_188 h (E x)).add h
      (AuxNs860.aux_lem_602 h ((aux_sym_6598 Ω s).aux_sym_377 : ℝ) ⟨hcs, rfl⟩))
    ((AuxNs860.aux_sym_39 h (aux_sym_1389 Ω s σ).support fun x _ => ((hp x φ hφ).aux_sym_60 h (AuxNs860.aux_sym_39 h Finset.univ fun j _ =>
      (aux_lem_25423 hF ht (hs' j).1 x).aux_lem_188 h (m j))).aux_lem_188 h (aux_sym_1389 Ω s σ x)).add h
      ((aux_lem_4155 k hN ht hs0 hσ.1 hσ.2.1).aux_lem_602 h ((∑ j, m j * (aux_sym_6598 Ω (s' j)).aux_sym_377 : ℤ) : ℝ))) h1
  refine ⟨h0, le_of_eq_of_le (by simp [Finsupp.sum]) (e.trans_eq ?_)⟩
  simp only [aux_sym_373, Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
    zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

end aux_sym_5167.AuxNs6225.Inter
