module

public import Proofs.Weierstrass.WeierstrassPrime4

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

private noncomputable def aux_sym_10155 (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    conductorExponentInternal ((W.baseChange ℚ).baseChange ℚ_[n])
  else 0

private theorem eq_of_weierstrass_prime_lem_7 (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    aux_sym_10155 W p = conductorExponentInternal ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  simp [aux_sym_10155, hp.out]

private theorem le_of_weierstrass_lem (aux_sym_4200 : weierstrassPrimeDef_32) {W : WeierstrassCurve ℤ}
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimalInternal W) {p : ℕ} (hp : p ∈ W.Δ.natAbs.primeFactors) :
    (¬ (p : ℤ) ∣ W.c₄ → aux_sym_10155 W p = 1) ∧
      ((p : ℤ) ∣ W.c₄ → 2 ≤ aux_sym_10155 W p ∧ aux_sym_10155 W p ≤ 2 + padicValNat p 1728) := by
  obtain ⟨hpr, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpr⟩
  have h := aux_sym_4200 W p hΔ hW _ (eq_of_weierstrass_prime_lem_7 W)
  have hd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.mpr hdvd
  exact ⟨h.2.1 hd, h.2.2 hd⟩

private theorem prod_eq_of_weierstrass_lem_2 (aux_sym_4200 : weierstrassPrimeDef_32) {W : WeierstrassCurve ℤ}
    (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimalInternal W) :
    aux_decl_261 (W.baseChange ℚ) = ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ aux_sym_10155 W p := by
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ aux_sym_10155 W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    refine hp ?_
    dsimp only
    rw [(aux_sym_4200 W p hΔ hW _ (eq_of_weierstrass_prime_lem_7 W)).1 (mt Int.natCast_dvd.mp hdvd), pow_zero]
  have hfin : aux_decl_261 (W.baseChange ℚ) = ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ aux_sym_10155 W p :=
    finprod_congr fun p ↦ by simp [aux_sym_10155, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ aux_sym_10155 W n),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp]

private theorem prod_mem_of_prime_finset_lem {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, p ^ padicValNat p n ∣ n := by
  rw [Finset.prod_congr rfl fun p hp ↦ by rw [← Nat.factorization_def n (hS p hp)]]
  calc ∏ p ∈ S, p ^ n.factorization p
      ∣ ∏ p ∈ S ∪ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
          rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]).symm
    _ = n := Nat.prod_factorization_pow_eq_self hn

theorem aux_lem_13315 : auxDef_4737 := by
  intro aux_sym_4200
  refine ⟨fun W hΔ hW ↦ ?_, fun W hΔ hW ↦ ?_⟩
  · rw [prod_eq_of_weierstrass_lem_2 aux_sym_4200 hΔ hW, aux_sym_5228, prodDef_40]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_⟩
    have h := le_of_weierstrass_lem aux_sym_4200 hΔ hW hp
    split_ifs with hc
    · exact pow_dvd_pow p (h.2 hc).1
    · rw [h.1 hc, pow_one]
  · rw [prod_eq_of_weierstrass_lem_2 aux_sym_4200 hΔ hW, aux_sym_5228, prodDef_40]
    calc ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ aux_sym_10155 W p
        ∣ ∏ p ∈ W.Δ.natAbs.primeFactors,
            ((if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) * p ^ padicValNat p 1728) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ by
            have h := le_of_weierstrass_lem aux_sym_4200 hΔ hW hp
            split_ifs with hc
            · rw [← pow_add]
              exact pow_dvd_pow p (h.2 hc).2
            · rw [h.1 hc, pow_one]
              exact dvd_mul_right p _
      _ = (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) *
            ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ padicValNat p 1728 :=
          Finset.prod_mul_distrib
      _ ∣ 1728 * ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
          rw [mul_comm]
          exact mul_dvd_mul_right (prod_mem_of_prime_finset_lem (by norm_num) _
            fun p hp ↦ Nat.prime_of_mem_primeFactors hp) _

end AuxNs3019
