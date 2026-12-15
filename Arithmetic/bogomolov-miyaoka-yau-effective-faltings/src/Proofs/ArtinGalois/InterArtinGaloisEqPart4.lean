import Proofs.ArtinGalois.InterArtinGaloisNs2252

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem artin_galois_eq_lem_5966 : IsArtinGaloisEqPred840 := by
  intro k hF hP hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Z IsConvexMeasureExistsPred82
  have hC := k.polynomial_rings_mem_of_has_deriv_deriv_lem
  have := ht.core_arithmetic_eq_lem_294
  obtain ⟨Φ, hs⟩ := artin_galois_exists_lem_578 hs0
  obtain ⟨-, -, -, linear_recurrence_eq_lem_836, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨Z₁, a1, a2⟩ := hG L Ω F t ht ι s hs0 Φ ∅ hs
  obtain ⟨l₁, h₁⟩ := hP L ι (Z ∪ Z₁) (by simp [IsConvexMeasureExistsPred82, a1])
  obtain ⟨⟨n₁, -⟩, -⟩ := a2 l₁ fun z hz => h₁ z (Finset.mem_union_right _ hz)
  obtain ⟨Z₂, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hG L Ω F t ht ι s hs0 Φ (polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s l₁)).support hs
  obtain ⟨l₂, h₂⟩ := hP L ι Z₂ mvpoly_poly_eq_lem_1986
  obtain ⟨⟨n₂, m₂, -⟩, hd⟩ := polynomial_rings_eq_lem_4406 l₂ h₂
  have p₂ := (linear_recurrence_eq_lem_836 _ n₂).2.1 m₂
  by_cases h0 : polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s l₁) = 0
  · exact ⟨l₁, fun z hz => h₁ z (Finset.mem_union_left _ hz), n₁, fun y => by simp [h0]⟩
  have hu0 := div_ne_zero n₁ n₂
  have hu : ∀ y : Place Ω F, y.nat_deg_exists_lem (convex_measure_mem_of_norm_lem_2 Ω s l₁ / convex_measure_mem_of_norm_lem_2 Ω s l₂) =
      polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s l₁) y - polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s l₂) y := fun y => by
    simp [polynomial_rings_eq_lem_776, y.sum_prod_ne_zero_lem_10 hC.val_eq_lem_308 n₁ n₂, supp_eq_lem hC.val_fld_6160 n₁, supp_eq_lem hC.val_fld_6160 n₂]
  have hc0 : ∀ (y : Place Ω F) (c : Ω), y.nat_deg_exists_lem (algebraMap Ω F c) = 0 := fun y c => by
    rcases eq_or_ne c 0 with rfl | h
    · rw [map_zero, y.artin_galois_eq_zero_lem_4]
    · exact hC.val_fld_270 Ω F y c h
  have hnc : ∀ c, convex_measure_mem_of_norm_lem_2 Ω s l₁ / convex_measure_mem_of_norm_lem_2 Ω s l₂ ≠ algebraMap Ω F c := fun c h => h0 (Finsupp.ext fun y => by
    by_contra hy
    have := hu y
    rw [h, hc0, hd y (Finsupp.mem_support_iff.2 hy), sub_zero] at this
    exact hy this.symm)
  obtain ⟨D, hD⟩ := hC.val_fld_2444 Ω F _ hnc
  let X : Frame Ω F := ⟨_, D, hD⟩
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((Z.image fun z => l₁ ⬝ᵥ z / l₂ ⬝ᵥ z) ∪
    (X.K.support.image fun y => y.val X.x).preimage (algebraMap L Ω) (algebraMap L Ω).injective.injOn)
  have e : convex_measure_mem_of_norm_lem_2 Ω s (l₁ - c • l₂) = (X.x - IsAbelianHeightsLePred24 Ω c) * convex_measure_mem_of_norm_lem_2 Ω s l₂ := by
    rw [sub_mul, div_mul_cancel₀ _ n₂]
    simp [convex_measure_mem_of_norm_lem_2, IsAbelianHeightsLePred24, sub_mul, Finset.mul_sum, mul_assoc]
  have hx := sub_ne_zero.2 (hnc (algebraMap L Ω c))
  refine ⟨l₁ - c • l₂, fun z hz h => hc (Finset.mem_union_left _ (Finset.mem_image.2 ⟨z, hz, ?_⟩)),
    e ▸ mul_ne_zero hx n₂, fun y => ?_⟩
  · rw [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at h
    have := h₁ z (Finset.mem_union_left _ hz)
    rw [h] at this ⊢
    exact mul_div_cancel_right₀ _ (right_ne_zero_of_mul this)
  have e1 : polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s (l₁ - c • l₂)) y = y.nat_deg_exists_lem (X.x - IsAbelianHeightsLePred24 Ω c) + polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s l₂) y := by
    rw [e, polynomial_rings_eq_lem_776, polynomial_rings_eq_lem_776, Finsupp.add_apply, Finsupp.add_apply, supp_eq_lem hC.val_fld_6160 (mul_ne_zero hx n₂),
      supp_eq_lem hC.val_fld_6160 n₂, hC.val_eq_lem_308 Ω F y _ _ hx n₂, add_assoc]
  rw [e1]
  rcases (show (0 : ℤ) ≤ _ from p₂ y).eq_or_lt with h | h
  · by_contra h1
    have h2 := (k.val_fld_4818 Ω F X y).2.2 1 (-algebraMap L Ω c) one_ne_zero
    rw [one_smul, map_neg, ← sub_eq_add_neg] at h2
    refine hc (Finset.mem_union_right _ (Finset.mem_preimage.2 (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 ?_,
      y.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (Or.inr ?_)⟩)))
    · unfold IsAbelianHeightsLePred24 at h1
      omega
    · unfold IsAbelianHeightsLePred24 at h1
      omega
  · have h1 : polynomial_rings_eq_lem_776 Ω s (convex_measure_mem_of_norm_lem_2 Ω s l₁) y = 0 := by_contra fun h' => h.ne' (hd y (Finsupp.mem_support_iff.2 h'))
    have h2 := hu y
    rw [sub_eq_add_neg, IsAbelianHeightsLePred24, ← map_neg, y.core_arithmetic_eq_lem_19856 hC hu0 (by rw [hc0]; omega)]
    omega

end Arithmetic2.Parshin.Inter
