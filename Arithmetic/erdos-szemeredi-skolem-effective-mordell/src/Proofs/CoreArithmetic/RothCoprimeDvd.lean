module
public import Proofs.MatrixLinear.RothMvpolyPoly1302

@[expose] public section

namespace Arithmetic2.Roth

theorem coprime_dvd_lem (a₀ y m : ℤ) (hm : m ≠ 0) : prodDef_60 a₀ y m ∣ m.natAbs := by
  unfold prodDef_60
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.2 hm)).symm)

theorem prime_coprime_eq_lem_4 (a₀ y m : ℤ) : Nat.Coprime (prodDef_60 a₀ y m) (wittSubspaceDef_428 a₀ y m) := by
  unfold prodDef_60
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.pow_left _ ?_
  rw [Finset.mem_filter] at hl
  exact (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hl.1)).2 hl.2

theorem core_arithmetic_ne_zero_lem_588 : IsCoprimeNeZeroPred := by
  intro _ r a₀ y m _ hm
  have h0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have hsub : (prodDef_60 a₀ y m).primeFactors ⊆ m.natAbs.primeFactors :=
    Nat.primeFactors_mono (coprime_dvd_lem a₀ y m hm) h0
  refine ⟨fun e => ?_, fun e e' coeff_ne_zero_of_val_lem => ?_, fun e => ?_⟩
  · unfold mvpolyPolyProdDef_24
    rw [← Finset.prod_pow]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.natAbs.factorization l) fun l hl => ?_).trans ?_
    · rw [Finset.mem_filter] at hl
      rw [← pow_mul, ← hl.2]
      exact pow_dvd_pow l (Nat.mul_div_le (m.natAbs.factorization l) (abelian_heights_eq_lem_2828 r (m.natAbs.factorization l)))
    · exact (Finset.prod_dvd_prod_of_subset _ _ _ ((Finset.filter_subset _ _).trans hsub)).trans
        (dvd_of_eq (Nat.prod_primeFactors_pow_factorization h0).symm)
  · unfold mvpolyPolyProdDef_24
    refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
    rw [Finset.mem_filter] at hl hl'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hl.1)
      (Nat.prime_of_mem_primeFactors hl'.1)).2 ?_)
    rintro rfl
    exact coeff_ne_zero_of_val_lem (hl.2.symm.trans hl'.2)
  · unfold mvpolyPolyProdDef_24
    refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.pow_left _ ?_
    rw [Finset.mem_filter] at hl
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hl.1) (prime_coprime_eq_lem_4 a₀ y m)

end Arithmetic2.Roth
