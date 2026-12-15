module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514

@[expose] public section

namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open MvPolynomial

section Lemmas

private theorem PolynomialRingsLemmasNs.witt_subspace_mem_of_witt_lem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H) {x : R}
    (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx

private theorem PolynomialRingsLemmasNs.sum_prod_mem_of_witt_lem {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H) {ι : Type}
    (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem PolynomialRingsLemmasNs.polynomial_rings_mem_lem_356 {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialRingsLemmasNs K R s H)
    {ξ val_fld_48 : R} (hξ : ξ * val_fld_48 = 1) (h₁ : ξ ∈ Φ.F 1) (h₂ : val_fld_48 ∈ Φ.F 1) {N d e : ℕ} (hle : d ≤ N + e)
    (IsSumExistsPred28 : N ≤ d + e) : val_fld_48 ^ N * ξ ^ d ∈ Φ.F e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : val_fld_48 ^ N * ξ ^ (N + k) = ξ ^ k := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm val_fld_48, hξ, one_pow, one_mul]
    rw [hk]
    exact Φ.mono (by omega) (Φ.witt_subspace_mem_of_witt_lem h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : val_fld_48 ^ (d + k) * ξ ^ d = val_fld_48 ^ k := by
      rw [pow_add, mul_comm (val_fld_48 ^ d), mul_assoc, ← mul_pow, mul_comm val_fld_48, hξ, one_pow, mul_one]
    rw [hk]
    exact Φ.mono (by omega) (Φ.witt_subspace_mem_of_witt_lem h₂ k)

variable (p : ℕ) [Fact p.Prime]

theorem prod_eq_lem_384 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) = ∏ i, ξ i ^ Finsupp.weight (wittSubspaceDef_192 p i) b := by
  classical
  rw [Finsupp.prod]
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1 (fun i _ hi => by simp [wittSubspaceDef_192, Ne.symm hi]) (by simp)]
  rw [wittSubspaceDef_192, if_pos rfl, ← pow_mul, mul_comm]

theorem prod_eq_lem_302 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (wittSubspaceDef_192 p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul]
  rw [← prod_eq_lem_384 p ξ b]
  simp only [Finsupp.prod, map_prod, map_pow]

theorem coeff_prod_eq_lem_12 {R : Type} [CommRing R] {s m : ℕ} (ξ : Fin s → R) (Q : ArtinGaloisNs2104 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (wittSubspaceDef_192 p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, coeff_sum]
  simp only [prod_eq_lem_302, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, zero_mul]

theorem coeff_prod_eq_lem_16 {R : Type} [CommRing R] {s m : ℕ} (ξ val_fld_48 : Fin s → R) (N : ℕ) (Q : ArtinGaloisNs2104 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (prodDef_146 p ξ val_fld_48 N Q).coeff b = (∏ i, val_fld_48 i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (wittSubspaceDef_192 p i) b) := by
  rw [prodDef_146, coeff_C_mul, coeff_prod_eq_lem_12]

theorem polynomial_rings_eq_lem_3660 {R A : Type} [CommRing R] [CommRing A] {s m : ℕ} (ξ val_fld_48 : Fin s → R)
    (hξ : ∀ i, ξ i * val_fld_48 i = 1) (f : R →+* A) (x : Fin s × Fin m → A) (Q : ArtinGaloisNs2104 R s m) :
    eval₂ f (fun v => x v * f (val_fld_48 v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) = eval₂ f x Q := by
  have h : (eval₂Hom f fun v : Fin s × Fin m => x v * f (val_fld_48 v.1) ^ p ^ ((v.2 : ℕ) + 1)).comp
      (aeval (R := R) (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v)).toRingHom =
      eval₂Hom f x := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, algebraMap_eq,
        coe_eval₂Hom, eval₂_C]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, coe_eval₂Hom,
        eval₂_mul, eval₂_C, eval₂_X]
      rw [map_pow, mul_left_comm, ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one]
  exact RingHom.congr_fun h Q

end Lemmas

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

open MvPolynomial in
theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_prop_lem_26 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsSuppCoeffMemPred2 p K := by
  intro p _ K _ _ s H m l c w₀ D R _ _ Φ ξ val_fld_48 Q hξ hQ hD
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [mem_support_iff, Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.coeff_prod_eq_lem_16] at hb
    have hb' : Q.coeff b ≠ 0 := fun h => hb (by rw [h, zero_mul, mul_zero])
    exact (hQ b (mem_support_iff.mpr hb')).2.1
  · intro b
    rw [Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.coeff_prod_eq_lem_16]
    by_cases hb : b ∈ Q.support
    · obtain ⟨hd, -, -⟩ := hQ b hb
      have key : (∏ i, val_fld_48 i) ^ (l * p ^ m) * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.wittSubspaceDef_192 p i) b) =
          Q.coeff b * ∏ i, (val_fld_48 i ^ (l * p ^ m) * ξ i ^ Finsupp.weight (Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.wittSubspaceDef_192 p i) b) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
        ring
      rw [key]
      refine Φ.mono ?_ (Φ.mul (hD b) (Φ.sum_prod_mem_of_witt_lem Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      · simp [Finset.sum_const, mul_assoc]
      · have hi := abs_le.mp (hd i)
        refine Φ.polynomial_rings_mem_lem_356 (hξ i).1 (hξ i).2.1 (hξ i).2.2 ?_ ?_
        · zify
          linarith [hi.1, hi.2]
        · zify
          linarith [hi.1, hi.2]
    · have h0 : Q.coeff b = 0 := by simpa using hb
      rw [h0, zero_mul, mul_zero]
      exact (Φ.F _).zero_mem
  · intro A _ f x
    rw [Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prodDef_146, eval₂_mul, eval₂_C,
      Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.polynomial_rings_eq_lem_3660 p ξ val_fld_48 (fun i => (hξ i).1), ← mul_assoc, map_pow f (∏ i, val_fld_48 i), ← mul_pow, ← map_mul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => (hξ i).1), map_one, one_pow, one_mul]
