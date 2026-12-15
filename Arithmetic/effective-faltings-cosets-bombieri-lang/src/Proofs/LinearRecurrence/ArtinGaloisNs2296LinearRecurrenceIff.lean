module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset Real

private lemma linear_recurrence_iff_lem_76 {m : ℕ} (hm : m ≠ 0) :
    IsMvpolyPolyPrimeNeZeroPred 2 (m : ℤ) ↔ Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  refine ⟨fun h p hp hdvd => h.2 p hp ?_, fun h => ⟨by exact_mod_cast hm, fun p hp hdvd => ?_⟩⟩
  · rw [sq]
    exact_mod_cast hdvd
  · refine h p hp ?_
    rw [sq] at hdvd
    exact_mod_cast hdvd

open scoped Classical in
private lemma abs_mem_lem_82 (N L : ℕ) :
    absDef_158 X 2 N L = #{m ∈ Ioc N (N + L) | Squarefree m} := by
  unfold absDef_158
  symm
  refine Finset.card_nbij' (fun m : ℕ => (m : ℤ)) Int.toNat ?_ ?_ ?_ ?_
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    refine ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, ?_⟩
    rw [eval_X, linear_recurrence_iff_lem_76 (by omega)]
    exact h3
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    have h0 : (0 : ℤ) ≤ m := by omega
    have hcast : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h0
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [eval_X, ← hcast, linear_recurrence_iff_lem_76 (by omega)] at h3
    exact h3
  · intro m _
    simp
  · intro m hm
    simp only [coe_filter, Set.mem_ofPred_eq, mem_Ioc] at hm
    exact Int.toNat_of_nonneg (by omega)

private lemma coeff_abs_le_lem_40 (i : ℕ) : |(X : ℤ[X]).coeff i| ≤ ((1 : ℕ) : ℤ) := by
  rw [coeff_X]
  split_ifs <;> simp

theorem separable_eq_lem_22 : IsLinearRecurrenceEqPred76 := by
  intro h_step_hyp_61588 zmodDef_48 K hK a b N L hN polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514
  have hsep : ((X : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
    rw [Polynomial.map_X]
    exact separable_X
  have hN' : coreArithmeticDef_1662 K (X : ℤ[X]).natDegree 1 2 a b ≤ N := by
    rw [natDegree_X]
    exact hN
  have h := h_step_hyp_61588 K hK X hsep 1 coeff_abs_le_lem_40 2 le_rfl a b N L hN' polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514
  rw [abs_mem_lem_82, show primeProdDef_2 X 2 = 6 / π ^ 2 from zmodDef_48] at h
  convert h using 5

end Corollaries.ArtinGaloisNs2296
