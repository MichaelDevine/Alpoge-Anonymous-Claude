module
public import Proofs.NumberField.NumberFieldMvpoly3
public import Proofs.NumberField.NumberFieldDerivationMvpoly25

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs417 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946 System
open Fintype (card)

namespace AuxNs1022

open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs2704

theorem aux_le_lem_2044 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (n d : ℕ) : 4 * (n + 1) ^ 2 + d ≤ G (n + d) :=
  (by nlinarith [Nat.zero_le n, Nat.zero_le d] : 4 * (n + 1) ^ 2 + d ≤ 4 * (n + d + 1) ^ 2).trans ((aux_le_lem_6682 (n + d)).trans (hG.2 (n + d)))

theorem aux_le_lem_1156 {G G' : ℕ → ℕ} (hG : Lift G G') (n d : ℕ) : G (G (4 * (n + 1) ^ 2 + d)) ≤ G' (n + d) :=
  (hG.1.1 (hG.1.1 (aux_le_lem_2044 hG.1 n d))).trans (aux_le_lem_6886 hG _)

theorem aux_le_lem_9507 {n g : ℕ} (hg : 4 * (n + 1) ^ 2 ≤ g) {T : ℝ} (hT : 0 ≤ T) :
    1 / ((g : ℝ) + 1) * (n * T) ≤ 1 / ((n : ℝ) + 1) * T := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (n : ℝ) * (n + 1) ≤ (g : ℝ) + 1 := by
    have : ((4 * (n + 1) ^ 2 : ℕ) : ℝ) ≤ g := by exact_mod_cast hg
    push_cast at this
    nlinarith
  nlinarith

end AuxNs1022

open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs2704 AuxNs1022 in
theorem aux_lem_25208 : auxDef_14175 := by
  intro euler G G' hG quot aux_sym_7738 aux_sym_5556 S lead n d hl hn hρ F _ _ hd x v hyp hnx
  classical
  have h_step_5087 : card (S.aux_sym_311 lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ aux_injective_lem_351).trans hn
  have hsize : card (S.aux_sym_311 lead ⊕ S.ν) + card (aux_sym_264 S) ≤ 4 * (n + 1) ^ 2 + d := by
    have h : card (aux_sym_264 S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [aux_sym_264, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_step_5480 : ∀ i, aux_sym_388 (4 * (n + 1) ^ 2 + d) (aux_sym_3602 lead i) := fun i => by
    have h0 := of_mvpoly_lem_13 (hρ i) hn
    have h1 := (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (aux_sym_8476 lead) h0
      (aux_lem_6979 lead)
    exact aux_sym_6714 h1 (by nlinarith)
  have hentry : ∀ k, aux_sym_388 (4 * (n + 1) ^ 2 + d) (aux_sym_579 lead x k) ∧
      aux_sym_388 (4 * (n + 1) ^ 2 + d) (aux_sym_613 lead x k) := fun k => by
    have hc : aux_sym_388 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.aux_sym_311 lead ⊕ S.ν) ℤ) := mvpoly_lem_66 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 + d := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [aux_sym_579, aux_sym_613, h, ↓reduceIte]
      exact ⟨aux_sym_6714 hc (by omega), aux_sym_6714 (mvpoly_lem_66 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [aux_sym_579, aux_sym_613, h, ↓reduceIte]
      have hm := (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (aux_lem_6979 lead k.2.1)
      have ha := (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (aux_lem_6979 lead k.1) hm
      exact ⟨aux_sym_6714 ha (by omega), aux_sym_6714 (aux_lem_6979 lead k.2.1) (by omega)⟩
  have aux_sym_8921 : finrank ℚ F ≤ 4 * (n + 1) ^ 2 + d := by omega
  obtain ⟨a, b, ha, hb, aux_sym_7039⟩ := aux_sym_7738 S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2 + d) (S.aux_sym_311 lead) S.ν (aux_sym_264 S) (aux_sym_3602 lead) (aux_sym_579 lead x)
      (aux_sym_613 lead x) hsize h_step_5480 hentry F aux_sym_8921 (x ∘ aux_sym_268 lead) (fun s m => v s.1 (aux_sym_268 lead m))
      (auxDef_6307 x) (auxDef_3508 x v) (aux_lem_16354 hyp hnx) (aeval_ne_zero_lem_20 hnx) (mvpoly_aeval_lem_75 hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2 + d) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2 + d).trans (aux_sym_5016 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := aux_sym_5556 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (aux_le_lem_1156 hG n d), fun α => (hs.2.2 α).trans (aux_le_lem_1156 hG n d)⟩,
      hx⟩
  · right
    have hf := hfr (fun w => auxDef_11000 lead (a w)) (fun w => auxDef_11000 lead (b w)) ha hb
    have heq : aux_sym_5167.V.aux_sym_5267 (matrixDetDef_2 (auxDef_6307 x) (auxDef_3508 x v)) (fun I s => auxDef_6307 x (I s))
        (fun w => auxDef_11000 lead (a w)) (fun w => auxDef_11000 lead (b w)) =
        aux_sym_5167.V.aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b :=
      rfl
    rw [heq] at hf
    have hT : 0 ≤ ∑ b, numberFieldDef_113 S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ aux_sym_268 lead) l) ≤ n * ∑ b, numberFieldDef_113 S.β x b := by
      calc _ ≤ ∑ _l : S.aux_sym_311 lead ⊕ S.ν, ∑ b, numberFieldDef_113 S.β x b :=
            Finset.sum_le_sum fun l _ => sum_le_of_number_field_lem euler hl hyp hnx _
        _ = card (S.aux_sym_311 lead ⊕ S.ν) * ∑ b, numberFieldDef_113 S.β x b := by simp
        _ ≤ n * ∑ b, numberFieldDef_113 S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_5087) hT
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 + d : ℕ) : ℝ) + 1))
    have h_step_43002 := aux_le_lem_9507 (g := 4 * (n + 1) ^ 2 + d) (Nat.le_add_right _ _) hT
    have hc : ((G (4 * (n + 1) ^ 2 + d) : ℕ) : ℝ) + (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G' (n + d) := by
      rw [hd]
      exact_mod_cast aux_le_lem_15 hG hn d
    simp only [aux_sym_5167.V.AuxNs3104.rhs]
    push_cast at hf hmono h_step_43002 ⊢
    linarith

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
