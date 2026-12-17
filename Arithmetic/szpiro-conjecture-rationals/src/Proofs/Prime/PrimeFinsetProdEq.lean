module

public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private theorem prod_eq_lem_30 (A B : ℤ) :
    aux_decl_261 (weierstrassDef_71 A B) = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ aux_sym_10456 p A B :=
  finprod_congr fun p ↦ by simp [aux_sym_10456, p.2]

private theorem aux_sym_9117 {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  omega

theorem aux_lem_30766 : auxDef_13756 := by
  intro h_step_6903 A B h_step_23599 hD
  have h_step_43093 : ∀ p : ℕ, p.Prime → 5 ≤ p → aux_sym_10456 p A B = auxDef_1166 p A B :=
    fun p hp h5 ↦ h_step_6903 p hp h5 A B (h_step_23599 p hp) hD
  have hD' : (aux_sym_2112 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  set T : Finset ℕ := {p ∈ (aux_sym_2112 A B).natAbs.primeFactors | 5 ≤ p} with hT
  have hprime : ∀ p ∈ insert 2 (insert 3 T), p.Prime := by
    simp only [Finset.mem_insert, hT, Finset.mem_filter, Nat.mem_primeFactors]
    rintro p (rfl | rfl | ⟨⟨hp, -⟩, -⟩)
    exacts [Nat.prime_two, Nat.prime_three, hp]
  have hsupp :
      Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ aux_sym_10456 p A B) ⊆
      ((insert 2 (insert 3 T)).subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_insert, hT, Finset.mem_filter,
      Nat.mem_primeFactors]
    rcases aux_sym_9117 p.2 with h | h | h5
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨⟨p.2, ?_, hD'⟩, h5⟩)
    by_contra hdvd
    refine hp ?_
    dsimp only
    simp [h_step_43093 p p.2 h5, auxDef_1166, show ¬ (p : ℕ) < 5 by omega, Int.natCast_dvd, hdvd]
  have h_step_44630 : (2 : ℕ) ∉ insert 3 T := by simp [hT]
  have h_step_20833 : (3 : ℕ) ∉ T := by simp [hT]
  rw [prod_eq_lem_30]
  change ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ aux_sym_10456 p A B = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ aux_sym_10456 n A B),
    Finset.filter_true_of_mem hprime,
    Finset.prod_insert h_step_44630, Finset.prod_insert h_step_20833, auxDef_7081, aux_sym_9248,
    ← hT, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simp only [hT, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hp, hdvd, -⟩, h5⟩ := hp
  split_ifs with hA <;>
    simp [h_step_43093 p hp h5, auxDef_1166, show ¬ p < 5 by omega, Int.natCast_dvd, hdvd, hA]

end AuxNs3019.AuxNs531
