module
public import Proofs.ArtinGalois.PolynomialRingsNs1876ArtinGaloisEq
public import Proofs.PolynomialRings.PolynomialRingsNs1876Eq458

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1876
open AbcStatement MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem polynomial_rings_prop_lem_1404 {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : WittSubspaceNs1084.CombinatoricsGraphNs30 P m k f)
    {t : ℕ} (u : Fin t → P.K) (hcov : ∀ p a l i, ∃ j, u j = 𝒞.u p a l i)
    (h_step_hyp_260 : ∀ i b, (∃ j, u j = P.x i / P.x b) ∧ ∃ j, u j = 1 + P.x i / P.x b) :
    IsMatrixLinearEqPred736 P m k u f := by
  classical
  intro O b hQ hb
  obtain ⟨p, hpb, hps⟩ := val_exists_lem_108 𝒞 O b hQ hb
  subst hpb
  set b := 𝒞.artin_galois_eq_lem_7100 p
  let h_step_hyp_48422 : Prop := ∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1
  let Q : (Fin P.n → Fin t) → Prop := fun I =>
    P.matrixDetDef_90 (u ∘ I) ≠ 0 ∧ (h_step_hyp_48422 → ∀ l, O.valuation (u (I l)) = 1)
  obtain ⟨S, e, h_nonempty_hyp_44, h_eq_hyp_9568⟩ := val_exists_lem_28 P O b hb
  choose j₁ hj₁ using fun i => (h_step_hyp_260 i b).1
  choose j₂ hj₂ using fun i => (h_step_hyp_260 i b).2
  set I₀ : Fin P.n → Fin t := fun l => if e l then j₂ (S l) else j₁ (S l)
  have hI₀ : u ∘ I₀ = fun l => if e l then 1 + P.x (S l) / P.x b else P.x (S l) / P.x b := by
    funext l
    simp only [Function.comp_apply, I₀]
    split_ifs
    · exact hj₂ _
    · exact hj₁ _
  have h_step_hyp_43780 : Q I₀ := by
    refine ⟨hI₀ ▸ h_nonempty_hyp_44, fun _ l => ?_⟩
    have := congrFun hI₀ l
    simp only [Function.comp_apply] at this
    rw [this]
    exact h_eq_hyp_9568 l
  obtain ⟨I, hIQ, h_step_hyp_41578⟩ := Finset.exists_max_image (Finset.univ.filter Q)
    (fun I => O.valuation (P.matrixDetDef_90 (u ∘ I))) ⟨I₀, by simp [h_step_hyp_43780]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hIQ h_step_hyp_41578
  set J := P.matrixDetDef_90 (u ∘ I)
  have h_lt_hyp_1466 : J ≠ 0 := hIQ.1
  have hs0 : WittSubspaceNs1084.mvpolyPolyDef_1186 P b (𝒞.s p) ≠ 0 := by
    intro h
    rw [h, map_zero] at hps
    exact zero_ne_one hps
  refine ⟨I, h_lt_hyp_1466, fun i => ?_, hIQ.2⟩
  have h_eq_hyp_4880 : ∀ a l, P.matrixDetDef_90 (𝒞.u p a l) / J ∈ O := by
    intro a l
    by_cases hL : P.matrixDetDef_90 (𝒞.u p a l) = 0
    · rw [hL, zero_div]
      exact O.zero_mem
    choose I' hI' using hcov p a l
    have hcomp : u ∘ I' = 𝒞.u p a l := funext hI'
    have hQ' : Q I' := by
      refine ⟨hcomp ▸ hL, fun ⟨j, hj⟩ l' => ?_⟩
      rw [hI']
      exact val_eq_lem_286 𝒞 O p hb hps j hj a l l'
    have hle := h_step_hyp_41578 I' hQ'
    rw [hcomp] at hle
    rw [← O.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hle zero_le
  have matrix_linear_eq_lem_5150 := 𝒞.expand p i
  have hf : f i / P.x b ^ k =
      (WittSubspaceNs1084.mvpolyPolyDef_1186 P b (𝒞.s p))⁻¹ *
        ∑ a, WittSubspaceNs1084.mvpolyPolyDef_1186 P b (𝒞.c p i a) * ∏ l, P.matrixDetDef_90 (𝒞.u p a l) := by
    rw [← matrix_linear_eq_lem_5150, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  have h_eq_hyp_322 : f i / (P.x b ^ k * J ^ m) = (WittSubspaceNs1084.mvpolyPolyDef_1186 P b (𝒞.s p))⁻¹ *
      ∑ a, WittSubspaceNs1084.mvpolyPolyDef_1186 P b (𝒞.c p i a) * ∏ l, (P.matrixDetDef_90 (𝒞.u p a l) / J) := by
    rw [← div_div, hf, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_div_assoc]
  rw [h_eq_hyp_322]
  refine mul_mem ?_
    (sum_mem fun a _ => mul_mem (matrix_linear_mem_of_mvpoly_poly_lem_100 P O b hb _) (prod_mem fun l _ => h_eq_hyp_4880 a l))
  rw [← O.valuation_le_one_iff, map_inv₀, hps, inv_one]

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1876
