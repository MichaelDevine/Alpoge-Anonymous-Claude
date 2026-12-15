module

public import Proofs.WittSubspace.CorollariesWittSubspaceExistsPart3

@[expose] public section

namespace Corollaries

open Corollaries.ConductorCount WeierstrassCurve

private theorem padic_val_val_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (n : ℤ) :
    (n : ℤ_[p]).valuation = padicValInt p n := by
  have h := PadicInt.valuation_coe (n : ℤ_[p])
  rw [PadicInt.coe_intCast, Padic.valuation_intCast] at h
  exact_mod_cast h.symm

private theorem padic_val_le_of_prime_lem_6 (hT : IsPrimeExistsPred212) (hA : IsPadicValPrimeValNeZeroPred)
    (hL : IsPrimeEqPred12) (hAI : IsPrimeNeZeroPred38) (hN : IsPrimeLePred2)
    {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) (hW : IsGloballyMinimal W) (p : ℕ) [Fact p.Prime] :
    1 ≤ localIndex (W.baseChange ℤ_[p]) ∧
      localIndex (W.baseChange ℤ_[p]) ≤ max 1 (padicValInt p W.Δ) := by
  obtain ⟨C, κ, hu, hκ⟩ := hT W p hΔ hW
  have h_step_hyp_55418 : (C • W.baseChange ℤ_[p]).Δ = (W.Δ : ℤ_[p]) := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have coeff_ne_zero_of_val_lem : (W.Δ : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  rw [← hL p (W.baseChange ℤ_[p]) C]
  by_cases hI : ∃ n, κ = .val_fld_2236 n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h1, h2⟩ := hN p _ n hκ
    have hn : n ≤ padicValInt p W.Δ := by
      rw [← padic_val_val_eq_of_prime_lem, ← PadicInt.mem_span_pow_iff_le_valuation _ coeff_ne_zero_of_val_lem,
        Ideal.mem_span_singleton, ← h_step_hyp_55418]
      exact hκ.1
    exact ⟨h1, h2.trans (max_le (le_max_of_le_right hn) (le_max_left _ _))⟩
  · push Not at hI
    have hne' : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := h_step_hyp_55418 ▸ coeff_ne_zero_of_val_lem
    obtain ⟨h1, h2⟩ := hAI p _ κ hne' hκ hI
    have h3 := (hA p _ κ hne' hκ hI).2.1
    rw [h_step_hyp_55418, padic_val_val_eq_of_prime_lem] at h3
    exact ⟨h1, h2.trans ((min_le_right _ _).trans (le_max_of_le_right (by omega)))⟩

private noncomputable def primeDef_156 (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    localIndex (W.baseChange ℤ_[n])
  else 1

private theorem witt_subspace_eq_of_prime_lem_32 (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    primeDef_156 W p = localIndex (W.baseChange ℤ_[p]) := by
  simp [primeDef_156, hp.out]

theorem prime_eq_lem_204 : IsWittSubspaceEqPred1532 := by
  intro hT hA hL hAI hN W hΔ hW
  have hloc (p : ℕ) [Fact p.Prime] := padic_val_le_of_prime_lem_6 hT hA hL hAI hN hΔ hW p
  refine ⟨fun p _ ↦ hloc p, ?_⟩
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ primeDef_156 W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    have h0 : padicValInt p W.Δ = 0 := padicValNat.eq_zero_of_not_dvd hdvd
    have h := hloc p
    rw [h0] at h
    exact hp (by dsimp only; rw [witt_subspace_eq_of_prime_lem_32]; omega)
  have hfin : tamagawaProduct W = ∏ᶠ p : {p : ℕ // p.Prime}, primeDef_156 W p :=
    finprod_congr fun p ↦ by simp [primeDef_156, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (primeDef_156 W),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp,
    Nat.card_divisors (Int.natAbs_ne_zero.mpr hΔ)]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hpr⟩
  rw [witt_subspace_eq_of_prime_lem_32, Nat.factorization_def _ hpr]
  exact (hloc p).2.trans (max_le (Nat.le_add_left 1 _) (Nat.le_succ _))

end Corollaries
