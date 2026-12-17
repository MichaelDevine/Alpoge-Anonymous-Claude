module

public import Proofs.Weierstrass.WeierstrassPrimeNorm2

@[expose] public section

namespace AuxNs3019

open AuxNs3019.AuxNs531 WeierstrassCurve

private theorem eq_of_prime_lem_9 {p : ℕ} [Fact p.Prime] (n : ℤ) :
    (n : ℤ_[p]).valuation = padicValInt p n := by
  have h := PadicInt.valuation_coe (n : ℤ_[p])
  rw [PadicInt.coe_intCast, Padic.valuation_intCast] at h
  exact_mod_cast h.symm

private theorem le_of_weierstrass_prime_lem_3 (hT : weierstrassPrimeDef_53) (hA : weierstrassPrimeDef_43)
    (hL : weierstrassPrimeDef_7) (hAI : weierstrassPrimeDef_56) (hN : weierstrassPrimeDef_2)
    {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimalInternal W) (p : ℕ) [Fact p.Prime] :
    1 ≤ auxDef_1900 (W.baseChange ℤ_[p]) ∧
      auxDef_1900 (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ) := by
  obtain ⟨C, κ, hu, hκ⟩ := hT W p hΔ hW
  have h_step_49070 : (C • W.baseChange ℤ_[p]).Δ = (W.Δ : ℤ_[p]) := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have aux_sym_8036 : (W.Δ : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  rw [← hL p (W.baseChange ℤ_[p]) C]
  by_cases hI : ∃ n, κ = .ctor_4 n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h1, h2⟩ := hN p _ n hκ
    have hn : n ≤ padicValInt p W.Δ := by
      rw [← eq_of_prime_lem_9, ← PadicInt.mem_span_pow_iff_le_valuation _ aux_sym_8036,
        Ideal.mem_span_singleton, ← h_step_49070]
      exact hκ.1
    exact ⟨h1, h2.trans (max_le (le_max_of_le_right hn) (le_max_left _ _))⟩
  · push Not at hI
    have hne' : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := h_step_49070 ▸ aux_sym_8036
    obtain ⟨h1, h2⟩ := hAI p _ κ hne' hκ hI
    have h3 := (hA p _ κ hne' hκ hI).2.1
    rw [h_step_49070, eq_of_prime_lem_9] at h3
    exact ⟨h1, h2.trans ((min_le_right _ _).trans (le_max_of_le_right (by omega)))⟩

private noncomputable def aux_sym_6368 (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    auxDef_1900 (W.baseChange ℤ_[n])
  else 1

private theorem eq_of_weierstrass_prime_lem_3 (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    aux_sym_6368 W p = auxDef_1900 (W.baseChange ℤ_[p]) := by
  simp [aux_sym_6368, hp.out]

theorem aux_lem_25060 : auxDef_13627 := by
  intro hT hA hL hAI hN W hΔ hW
  have hloc (p : ℕ) [Fact p.Prime] := le_of_weierstrass_prime_lem_3 hT hA hL hAI hN hΔ hW p
  refine ⟨fun p _ ↦ hloc p, ?_⟩
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ aux_sym_6368 W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have h0 : padicValInt p W.Δ = 0 := padicValNat.eq_zero_of_not_dvd hdvd
    have h := hloc p
    rw [h0] at h
    exact hp (by dsimp only; rw [eq_of_weierstrass_prime_lem_3]; omega)
  have hfin : tamagawaProduct_2 W = ∏ᶠ p : {p : ℕ // p.Prime}, aux_sym_6368 W p :=
    finprod_congr fun p ↦ by simp [aux_sym_6368, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (aux_sym_6368 W),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp,
    Nat.card_divisors (Int.natAbs_ne_zero.mpr hΔ)]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpr⟩
  rw [eq_of_weierstrass_prime_lem_3, Nat.factorization_def _ hpr]
  exact (hloc p).2.trans (max_le (Nat.le_add_left 1 _) (Nat.le_succ _))

end AuxNs3019
