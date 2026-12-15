module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrence6
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceExistsPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

def IsLinearRecurrenceExistsPred26 : Prop := ∀ q t : ℕ, 3 ≤ q → ∃ A : ℝ, 0 ≤ A ∧ Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 q (1 / ((t : ℝ) + 1)) A

theorem linear_recurrence_prop_lem_136 (hH : IsNatDegEqPred2) (hS : PolynomialRingsNs2244) (hC : PolynomialRingsNs562)
    (hE : IsLinearRecurrenceEqPred188) (hT : AbelianHeightsNs184) (hR : AbelianHeightsNs62) (hQ : IsLinearRecurrenceNeZeroPred) (h : IsLinearRecurrenceExistsPred26) : IsLinearRecurrenceExistsPred32 := by
  intro n t hn
  obtain ⟨A, hA, hF⟩ := h (n + 1) t (by omega)
  exact ⟨A, hA, linear_recurrence_prop_lem_6 hH hS hC hE hT hR hQ (by omega) hF⟩

theorem linear_recurrence_le_lem_60 (h : IsLinearRecurrenceExistsPred26) (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 ≤ A ∧ Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (3 * r + 1) (1 / 4) A := by
  obtain ⟨A, hA, hF⟩ := h (3 * r + 1) 3 (by omega)
  refine ⟨A, hA, ?_⟩
  convert hF using 2
  norm_num

open scoped Classical in
theorem card_abs_le_of_separable_lem (hH : IsNatDegEqPred2) (hS : PolynomialRingsNs2244) (hC : PolynomialRingsNs562)
    (hE : IsLinearRecurrenceEqPred188) (hT : AbelianHeightsNs184) (hR : AbelianHeightsNs62) (hQ : IsLinearRecurrenceNeZeroPred) (val_fld_6544 : LinearRecurrenceNs132)
    (h3 : IsSeparableNatDegAbsExistsPred4) (hW : CombinatoricsGraphNs94) (hM : IsSeparableNatDegAbsExistsPred2) (h_step_hyp_57612 : IsSeparableLePred4) (h_ideal_hyp_96 : IsLinearRecurrenceIffPred14)
    (hK : CoreArithmeticNs620) (h : IsLinearRecurrenceExistsPred26) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card : ℝ) -
          Corollaries.PolynomialRingsNs910.polynomialRingsDef_606 f 2 * X| ≤ C * (X : ℝ) ^ (1 - η) := by
  intro f hsep
  have h_card_hyp_132 : ∀ X : ℕ, ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card = cardAbsDef_2 f 2 X := by
    intro X
    unfold cardAbsDef_2
    congr 1
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => h_ideal_hyp_96 _
  rw [← h_step_hyp_57612 f hsep 2 le_rfl]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · refine ⟨1, one_pos, 0, fun X _ => ?_⟩
    rw [h_card_hyp_132, hK f hsep h0 2 le_rfl X, sub_self, abs_zero, zero_mul]
  · obtain ⟨A, -, hF⟩ := linear_recurrence_le_lem_60 h f.natDegree hr
    obtain ⟨C, hC'⟩ := nat_deg_abs_le_of_separable_lem hH hS hC hE hT hR hQ val_fld_6544 h3 hW hM hsep hr le_rfl hF
    exact ⟨absDef_56 f.natDegree A / 2, by unfold absDef_56; positivity, C, fun X _ => by rw [h_card_hyp_132]; exact hC' X⟩

theorem prime_coprime_separable_exists_lem (hH : IsNatDegEqPred2) (hS : PolynomialRingsNs2244) (hC : PolynomialRingsNs562)
    (hE : IsLinearRecurrenceEqPred188) (hT : AbelianHeightsNs184) (hR : AbelianHeightsNs62) (hQ : IsLinearRecurrenceNeZeroPred) (val_fld_6544 : LinearRecurrenceNs132)
    (h3 : IsSeparableNatDegAbsExistsPred4) (hW : CombinatoricsGraphNs94) (hP : IsPrimeSeparableNatDegExistsPred) (hK : CoreArithmeticNs2516) (hL : IsPrimeCoprimeExistsPred14)
    (h : IsLinearRecurrenceExistsPred26) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
      (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
        {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  intro f hsep hloc
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · exact hK f hsep h0 hloc
  · obtain ⟨A, -, hF⟩ := linear_recurrence_le_lem_60 h f.natDegree hr
    exact prime_abs_prop_of_separable_nat_deg_lem_4 hH hS hC hE hT hR hQ val_fld_6544 h3 hW hP hsep hr (hL f hloc) hF

end Arithmetic2.LinearRecurrenceNs154
