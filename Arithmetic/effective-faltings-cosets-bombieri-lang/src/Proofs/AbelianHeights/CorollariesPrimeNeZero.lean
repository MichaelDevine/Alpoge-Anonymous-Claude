module
public import Proofs.AbelianHeights.CorollariesAbsPred14

namespace Corollaries

open AbcStatement

private theorem prime_ne_zero_lem_4 {A B : ℤ} : IsAbsPropPred14 (0 : WittSubspaceStruct44 A B) = 0 := rfl

private theorem abelian_heights_dvd_of_prime_lem_6 (h_sum_hyp_356 : IsPrimeNeZeroPred30) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    {P : WittSubspaceStruct44 A B} {p r : ℕ} (hp : p.Prime) (hr : p ∣ IsAbsPropPred14 (r • P)) (j : ℕ) :
    p ∣ IsAbsPropPred14 ((j * r) • P) := by
  induction j with
  | zero => simp [prime_ne_zero_lem_4]
  | succ j ih =>
    rw [Nat.succ_mul, add_smul]
    exact (h_sum_hyp_356 A B hD p hp _ _ ih hr).2

private theorem abelian_heights_dvd_of_prime_lem_32 (h_sum_hyp_356 : IsPrimeNeZeroPred30) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    {P : WittSubspaceStruct44 A B} {p a b : ℕ} (hp : p.Prime) (hab : b ≤ a) (ha : p ∣ IsAbsPropPred14 (a • P))
    (hb : p ∣ IsAbsPropPred14 (b • P)) : p ∣ IsAbsPropPred14 ((a - b) • P) := by
  have hneg := (h_sum_hyp_356 A B hD p hp _ _ hb hb).1
  have h := (h_sum_hyp_356 A B hD p hp _ _ ha hneg).2
  have he : a • P + -(b • P) = (a - b) • P := by
    conv_lhs => rw [← Nat.sub_add_cancel hab, add_smul]
    exact add_neg_cancel_right _ _
  rwa [he] at h

private theorem abelian_heights_lt_of_prime_lem (h_sum_hyp_356 : IsPrimeNeZeroPred30) {A B : ℤ} (hD : wittSubspaceDef_222 A B ≠ 0)
    {P : WittSubspaceStruct44 A B} {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hr : p ∣ IsAbsPropPred14 (r • P))
    (artin_galois_exists_of_submodule_matrix_lem : ∀ k, 0 < k → k < r → ¬ p ∣ IsAbsPropPred14 (k • P)) :
    ∀ k, 0 < k → p ∣ IsAbsPropPred14 (k • P) → r ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hpk
    rcases lt_trichotomy k r with hlt | heq | hgt
    · exact absurd hpk (artin_galois_exists_of_submodule_matrix_lem k hk hlt)
    · exact heq ▸ dvd_refl r
    · have hsub := abelian_heights_dvd_of_prime_lem_32 h_sum_hyp_356 hD hp hgt.le hpk hr
      have hr' := ih (k - r) (by omega) (by omega) hsub
      have := Nat.dvd_add hr' (dvd_refl r)
      rwa [Nat.sub_add_cancel hgt.le] at this

private theorem abelian_heights_dvd_of_prime_lem_10 (h_ideal_hyp_96 : IsAbelianHeightsExistsPred88) {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (Q : WittSubspaceStruct44 A B) (hpQ : p ∣ IsAbsPropPred14 Q) : p ^ 2 ∣ IsAbsPropPred14 Q := by
  cases Q with
  | zero => exact dvd_zero _
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at h1
      simpa [abelianHeightsDef_798] using h1
    obtain ⟨b, hb, -⟩ := h_ideal_hyp_96 A B x y heq
    change p ∣ x.den at hpQ
    change p ^ 2 ∣ x.den
    rw [hb] at hpQ ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpQ) 2

private theorem prod_mem_of_prime_lem_4 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ)
    (h : ∀ p ∈ s, p ^ 2 ∣ X) : ∏ p ∈ s, p ^ 2 ∣ X := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have mvpoly_poly_submodule_exists_lem_6 : ∀ p ∈ s, p.Prime := fun p hp' => hs p (Finset.mem_insert_of_mem hp')
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow 2 2 ?_
      rw [Nat.coprime_primes (hs a (Finset.mem_insert_self a s)) (mvpoly_poly_submodule_exists_lem_6 q hq)]
      rintro rfl
      exact ha hq
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
      (ih mvpoly_poly_submodule_exists_lem_6 fun p hp' => h p (Finset.mem_insert_of_mem hp'))

public theorem prod_mem_lem_208 : IsAbelianHeightsEqPred518 := by
  intro h_sum_hyp_356 h_ideal_hyp_96 A B hD P _ n hn tensorLiouvilleDef_128
  have mvpoly_poly_tot_deg_le_lem_206 : naturalRadical (IsAbsPropPred14 (n • P)) ^ 2 =
      ∏ p ∈ (IsAbsPropPred14 (n • P)).primeFactors, p ^ 2 := by
    unfold naturalRadical
    exact (Finset.prod_pow _ _ _).symm
  rw [mvpoly_poly_tot_deg_le_lem_206]
  refine prod_mem_of_prime_lem_4 _ (fun p hp => (Nat.mem_primeFactors.mp hp).1) _ ?_
  intro p hp
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
  have hex : ∃ m, 0 < m ∧ p ∣ IsAbsPropPred14 (m • P) := by
    obtain ⟨m, hm0, -, hm⟩ := tensorLiouvilleDef_128 p hpp hpn
    exact ⟨m, hm0, hm⟩
  classical
  let r := Nat.find hex
  have hr : 0 < r ∧ p ∣ IsAbsPropPred14 (r • P) := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ k, 0 < k → k < r → ¬ p ∣ IsAbsPropPred14 (k • P) :=
    fun k hk h_le_hyp_5810 hpk => Nat.find_min hex h_le_hyp_5810 ⟨hk, hpk⟩
  have log_height_le_lem_26 := abelian_heights_lt_of_prime_lem h_sum_hyp_356 hD hpp hr.1 hr.2 artin_galois_exists_of_submodule_matrix_lem
  have hrn : r ∣ n := log_height_le_lem_26 n (by omega) hpn
  have h_step_hyp_37146 : r < n := by
    obtain ⟨m, hm0, hmn, hm⟩ := tensorLiouvilleDef_128 p hpp hpn
    exact lt_of_le_of_lt (Nat.le_of_dvd hm0 (log_height_le_lem_26 m hm0 hm)) hmn
  obtain ⟨t, ht⟩ := hrn
  have polynomial_rings_eq_lem_2624 : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> simp_all
    · exact h
  set l := t.minFac with hl
  have combinatorics_graph_ne_zero_lem_98 : l.Prime := Nat.minFac_prime (by omega)
  have hlt : l ∣ t := Nat.minFac_dvd t
  have hln : l ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨combinatorics_graph_ne_zero_lem_98, ht ▸ dvd_mul_of_dvd_right hlt r, by omega⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hln)
  apply abelian_heights_dvd_of_prime_lem_10 h_ideal_hyp_96 hpp
  obtain ⟨u, hu⟩ := hlt
  have hnl : n / l = u * r := by
    rw [ht, hu, mul_comm l u, ← mul_assoc, Nat.mul_div_cancel _ combinatorics_graph_ne_zero_lem_98.pos, mul_comm]
  rw [hnl]
  exact abelian_heights_dvd_of_prime_lem_6 h_sum_hyp_356 hD hpp hr.2 u

end Corollaries
