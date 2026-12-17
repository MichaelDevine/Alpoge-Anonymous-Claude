import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12
import Proofs.NumberField.NumberFieldDerivationMvpoly5

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs417 System
open aux_sym_5167.V.aux_sym_7037.aux_sym_8946.AuxNs2704
open Fintype (card)

namespace AuxNs971

theorem aux_le_lem_2929 (hT : numberFieldFinrankLogDef_28) {G G' : ℕ → ℕ} (hG : Lift G G') {N n : ℕ} (hN : N ≤ n)
    (F : Type) [Field F] [NumberField F] :
    (G N : ℝ) * finrank ℚ F + finrank ℚ F * auxDef_26 (G (4 * (n + 1) ^ 2)) F ≤
      finrank ℚ F * auxDef_26 (G' n) F := by
  obtain ⟨-, hmono, aux_sym_1561, -, hmul⟩ := hT F
  have h_step_43032 : N ≤ 4 * (n + 1) ^ 2 := hN.trans (by nlinarith)
  have h1 : (G N : ℝ) ≤ auxDef_26 (G (4 * (n + 1) ^ 2)) F :=
    (aux_sym_1561 _).trans (hmono _ _ (hG.1.1 h_step_43032))
  have h2 : ((2 : ℕ) : ℝ) * auxDef_26 (G (4 * (n + 1) ^ 2)) F ≤ auxDef_26 (2 * G (4 * (n + 1) ^ 2)) F :=
    hmul _ _
  have h3 : 2 * G (4 * (n + 1) ^ 2) ≤ G' n := by
    have h := (aux_le_lem_2290 hG.1 (G (4 * (n + 1) ^ 2))).1
    have h' := aux_lem_23 hG n
    omega
  have h4 := hmono _ _ h3
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  push_cast at h2
  have h5 := mul_le_mul_of_nonneg_left h1 hd
  have aux_sym_10106 := mul_le_mul_of_nonneg_left (h2.trans h4) hd
  nlinarith

end AuxNs971

open AuxNs971 in
theorem aux_lem_31592 : AuxNs971 := by
  intro hT euler G G' hG quot aux_sym_7738 aux_sym_5556 S lead n hl hn hρ F _ _ x v hyp hnx
  classical
  have h_step_5087 : card (S.aux_sym_311 lead ⊕ S.ν) ≤ n :=
    (Fintype.card_le_of_injective _ aux_injective_lem_351).trans hn
  have hsize : card (S.aux_sym_311 lead ⊕ S.ν) + card (aux_sym_264 S) ≤ 4 * (n + 1) ^ 2 := by
    have h : card (aux_sym_264 S) = card (S.σ ⊕ S.ν) * (card (S.σ ⊕ S.ν) * 3) := by
      simp [aux_sym_264, Fintype.card_prod]
    rw [h]
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_right 3 hn)
    nlinarith
  have h_step_5480 : ∀ i, aux_sym_388 (4 * (n + 1) ^ 2) (aux_sym_3602 lead i) := fun i => by
    have h0 := of_mvpoly_lem_13 (hρ i) hn
    have h1 := (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 _ 2 ((n + 1) ^ 2) 1 (S.ρ i) 0 le_rfl).2.2.2.2.2 _ (aux_sym_8476 lead) h0
      (aux_lem_6979 lead)
    exact aux_sym_6714 h1 (by nlinarith)
  have hentry : ∀ k, aux_sym_388 (4 * (n + 1) ^ 2) (aux_sym_579 lead x k) ∧
      aux_sym_388 (4 * (n + 1) ^ 2) (aux_sym_613 lead x k) := fun k => by
    have hc : aux_sym_388 1 (C ((k.2.2 : ℕ) : ℤ) : MvPolynomial (S.aux_sym_311 lead ⊕ S.ν) ℤ) := mvpoly_lem_66 (by omega)
    have h3 : (3 : ℕ) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    by_cases h : x k.2.1 = 0
    · simp only [aux_sym_579, aux_sym_613, h, ↓reduceIte]
      exact ⟨aux_sym_6714 hc (by omega), aux_sym_6714 (mvpoly_lem_66 (c := 1) (by norm_num)) (by omega)⟩
    · simp only [aux_sym_579, aux_sym_613, h, ↓reduceIte]
      have hm := (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 _ 2 1 1 _ _ le_rfl).2.2.2.1 hc (aux_lem_6979 lead k.2.1)
      have ha := (aux_sym_5167.aux_sym_10678.AuxNs6472.aux_lem_28497 _ 2 1 (1 + 1) _ _ le_rfl).2.2.1 (aux_lem_6979 lead k.1) hm
      exact ⟨aux_sym_6714 ha (by omega), aux_sym_6714 (aux_lem_6979 lead k.2.1) (by omega)⟩
  obtain ⟨a, b, ha, hb, aux_sym_7039⟩ := aux_sym_7738 S lead hl F x v hyp hnx
  rcases quot (4 * (n + 1) ^ 2) (S.aux_sym_311 lead) S.ν (aux_sym_264 S) (aux_sym_3602 lead) (aux_sym_579 lead x) (aux_sym_613 lead x)
      hsize h_step_5480 hentry F (x ∘ aux_sym_268 lead) (fun s m => v s.1 (aux_sym_268 lead m)) (auxDef_6307 x) (auxDef_3508 x v)
      (aux_lem_16354 hyp hnx) (aeval_ne_zero_lem_20 hnx) (mvpoly_aeval_lem_75 hyp hnx) with hex | hfr
  · left
    have hσ : card S.σ ≤ G (4 * (n + 1) ^ 2) :=
      (Fintype.card_le_of_injective _ Sum.inl_injective).trans
        (hn.trans ((by nlinarith : n ≤ 4 * (n + 1) ^ 2).trans (aux_sym_5016 hG.1 _)))
    obtain ⟨H, hH, hs, hx⟩ := aux_sym_5556 S lead _ hl hσ F x hnx hex
    exact ⟨H, hH, ⟨hs.1, hs.2.1.trans (aux_lem_23 hG n), fun α => (hs.2.2 α).trans (aux_lem_23 hG n)⟩, hx⟩
  · right
    have hf := hfr (fun w => auxDef_11000 lead (a w)) (fun w => auxDef_11000 lead (b w)) ha hb
    have heq : aux_sym_5267 (matrixDetDef_2 (auxDef_6307 x) (auxDef_3508 x v)) (fun I s => auxDef_6307 x (I s))
        (fun w => auxDef_11000 lead (a w)) (fun w => auxDef_11000 lead (b w)) =
        aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b :=
      rfl
    rw [heq] at hf
    have aux_sym_4786 : 0 ≤ ∑ b, numberFieldDef_113 S.β x b := Finset.sum_nonneg fun _ _ => logHeight_nonneg _
    have hsum : ∑ l, logHeight₁ ((x ∘ aux_sym_268 lead) l) ≤ n * ∑ b, numberFieldDef_113 S.β x b := by
      calc _ ≤ ∑ _l : S.aux_sym_311 lead ⊕ S.ν, ∑ b, numberFieldDef_113 S.β x b :=
            Finset.sum_le_sum fun l _ => sum_le_of_number_field_lem euler hl hyp hnx _
        _ = card (S.aux_sym_311 lead ⊕ S.ν) * ∑ b, numberFieldDef_113 S.β x b := by simp
        _ ≤ n * ∑ b, numberFieldDef_113 S.β x b := mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_5087) aux_sym_4786
    have h_step_43002 : (1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1)) * (n * ∑ b, numberFieldDef_113 S.β x b) ≤
        1 / ((n : ℝ) + 1) * ∑ b, numberFieldDef_113 S.β x b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h : (n : ℝ) * (n + 1) ≤ ((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1 := by
        push_cast
        nlinarith
      nlinarith
    have hmono := mul_le_mul_of_nonneg_left hsum
      (by positivity : (0 : ℝ) ≤ 1 / (((4 * (n + 1) ^ 2 : ℕ) : ℝ) + 1))
    have h_step_1806 := aux_le_lem_2929 hT hG hn F
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    linarith
