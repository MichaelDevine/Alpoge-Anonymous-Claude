module
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq18
public import Proofs.Valuation.ValuationMvpolyFinsetEq

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs5613
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem aux_lem_22952 {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : AuxNs6103.aux_sym_280 P m k f)
    {t : ℕ} (u : Fin t → P.K) (hcov : ∀ p a l i, ∃ j, u j = 𝒞.u p a l i)
    (h_step_206 : ∀ i b, (∃ j, u j = P.x i / P.x b) ∧ ∃ j, u j = 1 + P.x i / P.x b) :
    auxDef_5547 P m k u f := by
  classical
  intro O b hQ hb
  obtain ⟨p, hpb, hps⟩ := aux_eq_lem_8361 𝒞 O b hQ hb
  subst hpb
  set b := 𝒞.aux_sym_7565 p
  let h_step_42839 : Prop := ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  let Q : (Fin P.n → Fin t) → Prop := fun I =>
    P.aux_sym_10671 (u ∘ I) ≠ 0 ∧ (h_step_42839 → ∀ l, O.valuation (u (I l)) = 1)
  obtain ⟨S, e, h_step_50788, h_step_54617⟩ := aux_ne_zero_lem_211 P O b hb
  choose j₁ hj₁ using fun i => (h_step_206 i b).1
  choose j₂ hj₂ using fun i => (h_step_206 i b).2
  set I₀ : Fin P.n → Fin t := fun l => if e l then j₂ (S l) else j₁ (S l)
  have hI₀ : u ∘ I₀ = fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b := by
    funext l
    simp only [Function.comp_apply, I₀]
    split_ifs
    · exact hj₂ _
    · exact hj₁ _
  have h_step_38679 : Q I₀ := by
    refine ⟨hI₀ ▸ h_step_50788, fun _ l => ?_⟩
    have := congrFun hI₀ l
    simp only [Function.comp_apply] at this
    rw [this]
    exact h_step_54617 l
  obtain ⟨I, hIQ, h_step_36687⟩ := Finset.exists_max_image (Finset.univ.filter Q)
    (fun I => O.valuation (P.aux_sym_10671 (u ∘ I))) ⟨I₀, by simp [h_step_38679]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIQ h_step_36687
  set J := P.aux_sym_10671 (u ∘ I)
  have h_step_35628 : J ≠ 0 := hIQ.1
  have hs0 : AuxNs6103.aux_decl_909 P b (𝒞.s p) ≠ 0 := by
    intro h
    rw [h, map_zero] at hps
    exact zero_ne_one hps
  refine ⟨I, h_step_35628, fun i => ?_, hIQ.2⟩
  have h_step_28292 : ∀ a l, P.aux_sym_10671 (𝒞.u p a l) / J ∈ O := by
    intro a l
    by_cases hL : P.aux_sym_10671 (𝒞.u p a l) = 0
    · rw [hL, zero_div]
      exact O.zero_mem
    choose I' hI' using hcov p a l
    have hcomp : u ∘ I' = 𝒞.u p a l := funext hI'
    have hQ' : Q I' := by
      refine ⟨hcomp ▸ hL, fun ⟨j, hj⟩ l' => ?_⟩
      rw [hI']
      exact eq_of_aeval_lem_7 𝒞 O p hb hps j hj a l l'
    have hle := h_step_36687 I' hQ'
    rw [hcomp] at hle
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  have aux_sym_4200 := 𝒞.expand p i
  have hf : f i / P.x b ^ k =
      (AuxNs6103.aux_decl_909 P b (𝒞.s p))⁻¹ *
        ∑ a, AuxNs6103.aux_decl_909 P b (𝒞.c p i a) * ∏ l, P.aux_sym_10671 (𝒞.u p a l) := by
    rw [← aux_sym_4200, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have h_step_2030 : f i / (P.x b ^ k * J ^ m) = (AuxNs6103.aux_decl_909 P b (𝒞.s p))⁻¹ *
      ∑ a, AuxNs6103.aux_decl_909 P b (𝒞.c p i a) * ∏ l, (P.aux_sym_10671 (𝒞.u p a l) / J) := by
    rw [← div_div, hf, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc]
  rw [h_step_2030]
  refine mul_mem ?_
    (sum_mem fun a _ => mul_mem (mem_of_mvpoly_lem_54 P O b hb _) (prod_mem fun l _ => h_step_28292 a l))
  rw [← O.valuation_le_one_iff, map_inv₀, hps, inv_one]

end aux_sym_5167.AuxNs890.AuxNs5613
