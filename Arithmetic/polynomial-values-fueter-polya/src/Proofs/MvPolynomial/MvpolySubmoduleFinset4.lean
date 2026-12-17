module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96

noncomputable section
namespace AuxNs3019.AuxNs6255

open MvPolynomial aux_sym_5167.V

private lemma of_mvpoly_lem_439 {F L A : Type} [Field F] [Field L] (z : AuxStruct13 L F)
    {H : MvPolynomial A L} {n : ℕ} (hH : H.IsHomogeneous n) : (auxDef_13650 z H).IsHomogeneous n := by
  unfold auxDef_13650
  refine IsHomogeneous.sum _ _ _ fun β hβ => isHomogeneous_monomial _ ?_
  have h := hH (mem_support_iff.1 hβ)
  rw [Finsupp.degree_eq_weight_one]
  exact h

private lemma aeval_eq_of_mvpoly_lem_199 {F A : Type} [Field F] (H : MvPolynomial A F) :
    aeval (fun a => X a + C ((0 : A → F) a)) H = H := by
  simp only [Pi.zero_apply, map_zero, add_zero]
  exact aeval_X_left_apply H

public theorem aux_lem_24930 : auxDef_9529 := by
  classical
  intro hT G h_step_10895 F K _ _ _ _ 𝓑 P₀ y g D₀ H q P z hS hq hN hz h_step_19176
  set D₁ := G (g + D₀)
  have aux_sym_8921 : ∀ e D, D₀ ≤ D → D ≤ D₁ →
      (auxDef_13650 z (mvpolyDef_171 P e D) ^ (D₁.factorial ^ 2 / D ^ 2)).IsHomogeneous
        (D₁.factorial ^ 2) := by
    intro e D hD hD'
    have hpos : 0 < D := lt_of_lt_of_le h_step_19176 hD
    have hdvd : D ^ 2 ∣ D₁.factorial ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_factorial hpos hD') 2
    have hH := of_mvpoly_lem_439 z ((hT F K 𝓑 Empty P).2 e D).1
    have hp := hH.pow (D₁.factorial ^ 2 / D ^ 2)
    rwa [Nat.mul_div_cancel' hdvd] at hp
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨e, D⟩, hp, rfl⟩ := Finset.mem_image.1 hR
    obtain ⟨-, hD⟩ := Finset.mem_product.1 hp
    obtain ⟨hD, hD'⟩ := Finset.mem_Icc.1 hD
    exact aux_sym_8921 e D hD hD'
  · intro R _ w hw
    rw [Submodule.mem_bot] at hw
    subst hw
    exact aeval_eq_of_mvpoly_lem_199 R
  · intro v aux_sym_6589
    have h0 : v = 0 := by
      refine h_step_10895 F K 𝓑 P₀ y g D₀ H q P z hS hq hN hz v fun e he D hD hD' => ?_
      have h1 := aux_sym_6589 _ (Finset.mem_image.2 ⟨(e, D), Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le he), Finset.mem_Icc.2 ⟨hD, hD'⟩⟩, rfl⟩)
      rw [map_pow] at h1
      exact pow_eq_zero_iff'.1 h1 |>.1
    rw [h0]
    exact Submodule.zero_mem _

end AuxNs3019.AuxNs6255
