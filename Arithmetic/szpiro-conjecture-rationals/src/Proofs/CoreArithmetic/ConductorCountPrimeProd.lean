module

public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open Corollaries.ConvexMeasureNs782

private theorem prime_prop_of_prod_lem (A B : ℤ) :
    conductor_2 (abelianHeightsDef_798 A B) = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ primeDef_272 p A B :=
  finprod_congr fun p ↦ by simp [primeDef_272, p.2]

private theorem core_arithmetic_le_of_prime_lem_76 {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  omega

theorem prime_le_lem_100 : IsWittSubspaceEqPred1546 := by
  intro h_eq_hyp_1204 A B h_step_hyp_26672 hD
  have h_step_hyp_48690 : ∀ p : ℕ, p.Prime → 5 ≤ p → primeDef_272 p A B = IsWittSubspaceLtPred6 p A B :=
    fun p hp h5 ↦ h_eq_hyp_1204 p hp h5 A B (h_step_hyp_26672 p hp) hD
  have hD' : (wittSubspaceDef_222 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  set T : Finset ℕ := {p ∈ (wittSubspaceDef_222 A B).natAbs.primeFactors | 5 ≤ p} with hT
  have hprime : ∀ p ∈ insert 2 (insert 3 T), p.Prime := by
    simp only [Finset.mem_insert, hT, Finset.mem_filter, Nat.mem_primeFactors]
    rintro p (rfl | rfl | ⟨⟨hp, -⟩, -⟩)
    exacts [Nat.prime_two, Nat.prime_three, hp]
  have hsupp :
      Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ primeDef_272 p A B) ⊆
      ((insert 2 (insert 3 T)).subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_insert, hT, Finset.mem_filter,
      Nat.mem_primeFactors]
    rcases core_arithmetic_le_of_prime_lem_76 p.2 with h | h | h5
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨⟨p.2, ?_, hD'⟩, h5⟩)
    by_contra hdvd
    refine hp ?_
    dsimp only
    simp [h_step_hyp_48690 p p.2 h5, IsWittSubspaceLtPred6, show ¬ (p : ℕ) < 5 by omega, Int.natCast_dvd, hdvd]
  have h_step_hyp_50432 : (2 : ℕ) ∉ insert 3 T := by simp [hT]
  have h_le_hyp_5804 : (3 : ℕ) ∉ T := by simp [hT]
  rw [prime_prop_of_prod_lem]
  change ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ primeDef_272 p A B = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ primeDef_272 n A B),
    Finset.filter_true_of_mem hprime,
    Finset.prod_insert h_step_hyp_50432, Finset.prod_insert h_le_hyp_5804, wittSubspaceDef_542, IsProdLePred24,
    ← hT, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simp only [hT, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hp, hdvd, -⟩, h5⟩ := hp
  split_ifs with hA <;>
    simp [h_step_hyp_48690 p hp h5, IsWittSubspaceLtPred6, show ¬ p < 5 by omega, Int.natCast_dvd, hdvd, hA]

end Corollaries.ConductorCount
