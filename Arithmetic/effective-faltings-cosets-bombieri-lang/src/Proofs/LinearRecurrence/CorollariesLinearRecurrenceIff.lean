module
public import Proofs.LinearRecurrence.CorollariesSeparableLePred6

@[expose] public section

noncomputable section

namespace Corollaries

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
private lemma abs_mem_lem_82 (N H : ℕ) :
    absDef_158 X 2 N H = #{m ∈ Ioc N (N + H) | Squarefree m} := by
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

theorem separable_eq_lem_14 : IsLinearRecurrenceEqPred220 := by
  intro h_step_hyp_61588 zmodDef_48 η hη δ hδ
  have hsep : ((X : ℤ[X]).map (Int.castRingHom ℚ)).Separable := by
    rw [Polynomial.map_X]
    exact separable_X
  obtain ⟨N₀, hN₀⟩ := h_step_hyp_61588 X hsep 2 le_rfl η hη δ hδ
  refine ⟨N₀, fun N H hN polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514 => ?_⟩
  have h := hN₀ N H hN polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514
  rw [abs_mem_lem_82, show primeProdDef_2 X 2 = 6 / π ^ 2 from zmodDef_48] at h
  convert h using 5

end Corollaries
