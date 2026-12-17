module
public import Proofs.NumberField.NumberFieldPolyPrime
public import Proofs.Polynomial.PolyPrimeCoeff

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

def auxDef_5948 : Prop := ∀ q t : ℕ, 3 ≤ q → ∃ A : ℝ, 0 ≤ A ∧ aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 q (1 / ((t : ℝ) + 1)) A

theorem aux_lem_25086 (hH : polyDef_194) (hS : AuxNs6611) (hC : AuxNs1768)
    (hE : polyDef_169) (hT : AuxNs2164) (hR : AuxNs840) (hQ : auxDef_1137) (h : auxDef_5948) : auxDef_6557 := by
  intro n t hn
  obtain ⟨A, hA, hF⟩ := h (n + 1) t (by omega)
  exact ⟨A, hA, aux_lem_1548 hH hS hC hE hT hR hQ (by omega) hF⟩

theorem aux_le_lem_5361 (h : auxDef_5948) (r : ℕ) (hr : 1 ≤ r) :
    ∃ A : ℝ, 0 ≤ A ∧ aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 (3 * r + 1) (1 / 4) A := by
  obtain ⟨A, hA, hF⟩ := h (3 * r + 1) 3 (by omega)
  refine ⟨A, hA, ?_⟩
  convert hF using 2
  norm_num

open scoped Classical in
theorem poly_finset_le_lem_4 (hH : polyDef_194) (hS : AuxNs6611) (hC : AuxNs1768)
    (hE : polyDef_169) (hT : AuxNs2164) (hR : AuxNs840) (hQ : auxDef_1137) (aux_sym_10652 : AuxNs5345)
    (h3 : polyFinsetDef_7) (hW : AuxNs863) (hM : polyDef_165) (h_step_50981 : polyDef_113) (h_step_36126 : auxDef_13208)
    (hK : AuxNs1171) (h : auxDef_5948) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
      |(((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card : ℝ) -
          AuxNs3019.AuxNs2755.polyIInfDef f 2 * X| ≤ C * (X : ℝ) ^ (1 - η) := by
  intro f hsep
  have h_step_40890 : ∀ X : ℕ, ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card = polyFinsetCardDef_6 f 2 X := by
    intro X
    unfold polyFinsetCardDef_6
    congr 1
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ => h_step_36126 _
  rw [← h_step_50981 f hsep 2 le_rfl]
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · refine ⟨1, one_pos, 0, fun X _ => ?_⟩
    rw [h_step_40890, hK f hsep h0 2 le_rfl X, sub_self, abs_zero, zero_mul]
  · obtain ⟨A, -, hF⟩ := aux_le_lem_5361 h f.natDegree hr
    obtain ⟨C, hC'⟩ := poly_le_lem_76 hH hS hC hE hT hR hQ aux_sym_10652 h3 hW hM hsep hr le_rfl hF
    exact ⟨auxDef_898 f.natDegree A / 2, by unfold auxDef_898; positivity, C, fun X _ => by rw [h_step_40890]; exact hC' X⟩

theorem poly_prime_exists_lem (hH : polyDef_194) (hS : AuxNs6611) (hC : AuxNs1768)
    (hE : polyDef_169) (hT : AuxNs2164) (hR : AuxNs840) (hQ : auxDef_1137) (aux_sym_10652 : AuxNs5345)
    (h3 : polyFinsetDef_7) (hW : AuxNs863) (hP : polyPrimeEvalDef_21) (hK : AuxNs4297) (hL : polyPrimeEvalDef_20)
    (h : auxDef_5948) :
    ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
      (∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)) →
        {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  intro f hsep hloc
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hr
  · exact hK f hsep h0 hloc
  · obtain ⟨A, -, hF⟩ := aux_le_lem_5361 h f.natDegree hr
    exact prime_eval_of_poly_lem_3 hH hS hC hE hT hR hQ aux_sym_10652 h3 hW hP hsep hr (hL f hloc) hF

end aux_sym_5167.AuxNs6011
