import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.AbelianHeights.CoreArithmeticNs3310MvpolyPolyDeriv

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.PolynomialRingsNs106 System
open Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310.AbelianHeightsNs230
open Fintype (card)

namespace AbelianHeightsNs76

theorem combinatorics_graph_le_lem_848 (hT : FinrankLogStruct6) {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n)
    (F : Type) [Field F] [NumberField F] :
    (G N : ℝ) * finrank ℚ F + finrank ℚ F * artinGaloisDef_10 (G (4 * (n + 1) ^ 2)) F ≤
      finrank ℚ F * artinGaloisDef_10 (G' n) F := by
  obtain ⟨-, hmono, IsSumExistsPred28, -, hmul⟩ := hT F
  have h_ne_zero_hyp_1574 : N ≤ 4 * (n + 1) ^ 2 := hN.trans (by nlinarith)
  have h1 : (G N : ℝ) ≤ artinGaloisDef_10 (G (4 * (n + 1) ^ 2)) F :=
    (IsSumExistsPred28 _).trans (hmono _ _ (hG.1.1 h_ne_zero_hyp_1574))
  have h2 : ((2 : ℕ) : ℝ) * artinGaloisDef_10 (G (4 * (n + 1) ^ 2)) F ≤ artinGaloisDef_10 (2 * G (4 * (n + 1) ^ 2)) F :=
    hmul _ _
  have h3 : 2 * G (4 * (n + 1) ^ 2) ≤ G' n := by
    have h := (abelian_heights_le_lem_284 hG.1 (G (4 * (n + 1) ^ 2))).1
    have h' := matrix_linear_le_lem_2 hG n
    omega
  have h4 := hmono _ _ h3
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  push_cast at h2
  have h5 := mul_le_mul_of_nonneg_left h1 hd
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left (h2.trans h4) hd
  nlinarith

end AbelianHeightsNs76

open AbelianHeightsNs76 in
theorem abelian_heights_le_lem_1126 : AbelianHeightsNs76 := by
  intro hT euler G G' hG quot card_le_lem_860 IsMvpolyPolySuppLePred16 S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have h_step_hyp_5802 : card (S.WittSubspaceNs64 lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ mvpoly_poly_inj_le_lem_10).trans hn
  have hsize : card (S.WittSubspaceNs64 lead ⊕ S.ν) + card (ArtinGaloisNs64 S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (ArtinGaloisNs64 S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [ArtinGaloisNs64, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_diff_on_diff_hyp : ∀ i, Bounded2 (4 * (n + 1) ^ 2) (mvpolyPolyDef_468 lead i) := fun i => by
    have h0 := abelian_heights_prop_of_mvpoly_poly_lem_2 (hρ i) hn
    have h1 := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (polynomial_rings_eq_of_mvpoly_poly_lem_1040 lead) h0
      (abs_ne_lem_14 lead)
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 h1 (by nlinarith)
  have hentry : ∀ k, Bounded2 (4 * (n + 1) ^ 2) (mvpolyPolyDef_72 lead x k) ∧
      Bounded2 (4 * (n + 1) ^ 2) (mvpolyPolyDef_78 lead x k) := fun k => by
    have hc : Bounded2 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.WittSubspaceNs64 lead ⊕ S.ν) ℤ) := mvpoly_poly_tot_deg_le_lem_60 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [mvpolyPolyDef_72, mvpolyPolyDef_78, h, ↓reduceIte]
      exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hc (by omega), witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_tot_deg_le_lem_60 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [mvpolyPolyDef_72, mvpolyPolyDef_78, h, ↓reduceIte]
      have hm := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (abs_ne_lem_14 lead k.2.1)
      have ha := (Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_lt_lem_240 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (abs_ne_lem_14 lead k.1) hm
      exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 ha (by omega), witt_subspace_prop_of_mvpoly_poly_lem_190 (abs_ne_lem_14 lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, matrix_linear_eq_lem_8968⟩ := card_le_lem_860 S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.WittSubspaceNs64 lead) S.ν (ArtinGaloisNs64 S) (mvpolyPolyDef_468 lead) (mvpolyPolyDef_72 lead x) (mvpolyPolyDef_78 lead x)
      hsize h_diff_on_diff_hyp hentry F (x ∘ mvpolyPolyDerivDef_2 lead) (fun s m => v s.1 (mvpolyPolyDerivDef_2 lead m)) (mvpolyPolyDef_670 x) (abelianHeightsDef_234 x v)
      (abelian_heights_eq_lem_1610 hyp hnx) (abelian_heights_ne_zero_lem_218 hnx) (deriv_sum_eq_lem_74 hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (combinatorics_graph_le_lem_1332 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := IsMvpolyPolySuppLePred16 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (matrix_linear_le_lem_2 hG n), fun α => (hs.2.2 α).trans (matrix_linear_le_lem_2 hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => injDef_108 lead (a w)) (fun w => injDef_108 lead (b w)) ha hb
    have heq : infPlaceFinPlaceDef_4 (matrixDetDef_4 (mvpolyPolyDef_670 x) (abelianHeightsDef_234 x v)) (fun I s => mvpolyPolyDef_670 x (I s))
        (fun w => injDef_108 lead (a w)) (fun w => injDef_108 lead (b w)) =
        infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x v) (S.wittSubspaceDef_840 lead x) a b :=
      rfl
    rw [heq] at hf
    have val_fld_2864 : 0 ≤ ∑ b, logHeightDef S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ mvpolyPolyDerivDef_2 lead) l) ≤ n * ∑ b, logHeightDef S.β x b := by
      calc _ ≤ ∑ _l : S.WittSubspaceNs64 lead ⊕ S.ν, ∑ b, logHeightDef S.β x b :=
            Finset.sum_le_sum fun l _ => log_height_sum_le_lem_8 euler hl hyp hnx _
        _ = card (S.WittSubspaceNs64 lead ⊕ S.ν) * ∑ b, logHeightDef S.β x b := by simp
        _ ≤ n * ∑ b, logHeightDef S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_hyp_5802) val_fld_2864
    have h_eq_hyp_7502 : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, logHeightDef S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, logHeightDef S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have h_sum_hyp_8 := combinatorics_graph_le_lem_848 hT hG hn F
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    linarith
