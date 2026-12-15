import Proofs.ArtinGalois.InterArtinGaloisNs282

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem artin_galois_eq_lem_8184 : IsArtinGaloisEqPred566 := by
  intro k hF hN hA L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc hcs
  obtain ⟨h0, h1⟩ := hA L Ω F t ht ι s hs0 J κ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  have h := k.artin_galois_eq_lem_4804 ht
  have hp : ∀ (x : Place Ω F) (a : F), a ≠ 0 →
      ArtinGaloisNs282 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 (x.val (a / x.polynomial_rings_exists_lem_18 ^ x.nat_deg_exists_lem a)))) 0 :=
    fun x a ha => h.product _ (artin_galois_ne_zero_lem_326 k.polynomial_rings_mem_of_has_deriv_deriv_lem x ha).2.2
  have e := ArtinGaloisNs282.le h
    ((ArtinGaloisNs282.core_arithmetic_prop_lem_8 h E.support fun x _ => ((hp x σ hσ.1).core_arithmetic_prop_lem_12 h (artin_galois_eq_lem_7982 hF ht hs0 x)).sum_mem_lem_8 h (E x)).add h
      (ArtinGaloisNs282.core_arithmetic_eq_lem_302 h ((matrix_eq_of_mvpoly_poly_lem_14 Ω s).deg_ne_lem : ℝ) ⟨hcs, rfl⟩))
    ((ArtinGaloisNs282.core_arithmetic_prop_lem_8 h (polynomial_rings_eq_lem_776 Ω s σ).support fun x _ => ((hp x φ hφ).core_arithmetic_prop_lem_12 h (ArtinGaloisNs282.core_arithmetic_prop_lem_8 h Finset.univ fun j _ =>
      (artin_galois_eq_lem_7982 hF ht (hs' j).1 x).sum_mem_lem_8 h (m j))).sum_mem_lem_8 h (polynomial_rings_eq_lem_776 Ω s σ x)).add h
      ((artin_galois_eq_lem_1258 k hN ht hs0 hσ.1 hσ.2.1).core_arithmetic_eq_lem_302 h ((∑ j, m j * (matrix_eq_of_mvpoly_poly_lem_14 Ω (s' j)).deg_ne_lem : ℤ) : ℝ))) h1
  refine ⟨h0, le_of_eq_of_le (by simp [Finsupp.sum]) (e.trans_eq ?_)⟩
  simp only [abelian_heights_le_lem_14, Finsupp.sum, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Int.cast_sum, Int.cast_mul,
    zero_sub, mul_neg, Finset.sum_neg_distrib, neg_neg]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

end Arithmetic2.Parshin.Inter
