module
public import Proofs.PolynomialRings.PolynomialRingsNs1034PolynomialRingsEq
public import Proofs.AbelianHeights.CoreArithmeticNs3310MvpolyPolyDerivPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V.PolynomialRingsNs106 Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310 System
open Fintype (card)

namespace AbelianHeightsNs86

open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsNs230

theorem abelian_heights_le_lem_260 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (n d : ℕ) : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
  (by nlinarith [Nat.zero_le n, Nat.zero_le d] : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans ((abs_le_lem_1506 (n + d)).trans (hG.2 (n + d)))

theorem abelian_heights_le_lem_152 {G G' : ℕ → ℕ} (hG : Lift G G') (n d : ℕ) : G (G (4 * (n + 1) ^ 2 + d)) ≤ G' (n + d) :=
  (hG.1.1 (hG.1.1 (abelian_heights_le_lem_260 hG.1 n d))).trans (abelian_heights_le_lem_756 hG _)

theorem abelian_heights_le_lem_1060 {n g : ℕ} (hg : 4 * (n + 1) ^ 2 ≤ g) {T : ℝ} (hT : 0 ≤ T) :
    1 / ((g : ℝ) + 1) * (n * T) ≤ 1 / ((n : ℝ) + 1) * T := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (n : ℝ) * (n + 1) ≤ (g : ℝ) + 1 := by
    have : ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hg
    push_cast at this
    nlinarith
  nlinarith

end AbelianHeightsNs86

open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsNs230 AbelianHeightsNs86 in
theorem abelian_heights_le_lem_886 : IsPolynomialRingsEqPred1694 := by
  intro euler G G' hG quot card_le_lem_860 IsMvpolyPolySuppLePred16 S lead n d hl hn hρ F _ _ hd x v hyp hnx
  classical
  have h_step_hyp_5802 : card (S.WittSubspaceNs64 lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ mvpoly_poly_inj_le_lem_10).trans hn
  have hsize : card (S.WittSubspaceNs64 lead ⊕ S.ν) + card (ArtinGaloisNs64 S) ≤ 4 * (n + 1) ^ 2 + d := by
    have h : card (ArtinGaloisNs64 S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [ArtinGaloisNs64, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_diff_on_diff_hyp : ∀ i, Bounded2 (4 * (n + 1) ^ 2 + d) (mvpolyPolyDef_468 lead i) := fun i => by
    have h0 := abelian_heights_prop_of_mvpoly_poly_lem_2 (hρ i) hn
    have h1 := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead) h0
      (abs_ne_lem_14 lead)
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 h1 (by nlinarith)
  have hentry : ∀ k, Bounded2 (4 * (n + 1) ^ 2 + d) (mvpolyPolyDef_72 lead x k) ∧
      Bounded2 (4 * (n + 1) ^ 2 + d) (mvpolyPolyDef_78 lead x k) := fun k => by
    have hc : Bounded2 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.WittSubspaceNs64 lead ⊕ S.ν) ℤ) := mvpoly_poly_tot_deg_le_lem_60 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 + d := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [mvpolyPolyDef_72, mvpolyPolyDef_78, h, ↓reduceIte]
      exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hc (by omega), witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_tot_deg_le_lem_60 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [mvpolyPolyDef_72, mvpolyPolyDef_78, h, ↓reduceIte]
      have hm := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (abs_ne_lem_14 lead k.2.1)
      have ha := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (abs_ne_lem_14 lead k.1) hm
      exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 ha (by omega), witt_subspace_prop_of_mvpoly_poly_lem_190 (abs_ne_lem_14 lead k.2.1) (by omega)⟩
  have IsPolyCoeffNatDegLePred6 : finrank ℚ F ≤ 4 * (n + 1) ^ 2 + d := by omega
  obtain ⟨a, b, ha, hb, matrix_linear_eq_lem_8968⟩ := card_le_lem_860 S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2 + d) (S.WittSubspaceNs64 lead) S.ν (ArtinGaloisNs64 S) (mvpolyPolyDef_468 lead) (mvpolyPolyDef_72 lead x)
      (mvpolyPolyDef_78 lead x) hsize h_diff_on_diff_hyp hentry F IsPolyCoeffNatDegLePred6 (x ∘ mvpolyPolyDerivDef_2 lead) (fun s m => v s.1 (mvpolyPolyDerivDef_2 lead m))
      (mvpolyPolyDef_670 x) (abelianHeightsDef_234 x v) (abelian_heights_eq_lem_1610 hyp hnx) (abelian_heights_ne_zero_lem_218 hnx) (deriv_sum_eq_lem_74 hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2 + d) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2 + d).trans (combinatorics_graph_le_lem_1332 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := IsMvpolyPolySuppLePred16 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (abelian_heights_le_lem_152 hG n d), fun α => (hs.2.2 α).trans (abelian_heights_le_lem_152 hG n d)⟩,
      hx⟩
  · right
    have hf := hfr (fun w => injDef_108 lead (a w)) (fun w => injDef_108 lead (b w)) ha hb
    have heq : Arithmetic2.V.infPlaceFinPlaceDef_4 (matrixDetDef_4 (mvpolyPolyDef_670 x) (abelianHeightsDef_234 x v)) (fun I s => mvpolyPolyDef_670 x (I s))
        (fun w => injDef_108 lead (a w)) (fun w => injDef_108 lead (b w)) =
        Arithmetic2.V.infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, logHeightDef S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ mvpolyPolyDerivDef_2 lead) l) ≤ n * ∑ b, logHeightDef S.β x b := by
      calc _ ≤ ∑ _l : S.WittSubspaceNs64 lead ⊕ S.ν, ∑ b, logHeightDef S.β x b :=
            Finset.sum_le_sum fun l _ => log_height_sum_le_lem_8 euler hl hyp hnx _
        _ = card (S.WittSubspaceNs64 lead ⊕ S.ν) * ∑ b, logHeightDef S.β x b := by simp
        _ ≤ n * ∑ b, logHeightDef S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_5802) hT
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 + d : ℕ) : ℝ) + 1))
    have h_eq_hyp_7502 := abelian_heights_le_lem_1060 (g := 4 * (n + 1) ^ 2 + d) (Nat.le_add_right _ _) hT
    have hc : ((G (4 * (n + 1) ^ 2 + d) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G' (n + d) := by
      rw [hd]
      exact_mod_cast abelian_heights_le_lem_6 hG hn d
    simp only [Arithmetic2.V.PolynomialRingsNs1034.rhs]
    push_cast at hf hmono h_eq_hyp_7502 ⊢
    linarith

end Arithmetic2.Variants.ExplicitInequalities.PolynomialRingsNs1034
