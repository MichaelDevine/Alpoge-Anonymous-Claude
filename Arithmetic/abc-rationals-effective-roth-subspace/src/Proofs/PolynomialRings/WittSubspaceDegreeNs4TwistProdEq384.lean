import Proofs.WittSubspace.WittSubspaceDegreeNs4DegreeAbsSumProd

noncomputable section

namespace ExplicitBounds.WittSubspaceDegreeNs4

open MvPolynomial WittJetPolynomials

variable (p : ℕ)

section Twist

variable {R : Type} [CommRing R] {s m : ℕ}

private theorem prod_eq_lem_384 (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) =
      ∏ i, ξ i ^ Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [WittSubspaceNs940.IsWittPrimeMonoLePred, Ne.symm hi]) (by simp)]
  simp [WittSubspaceNs940.IsWittPrimeMonoLePred, ← pow_mul, mul_comm]

private theorem prod_eq_lem_302 (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc, ← prod_eq_lem_384]
  simp only [mul_pow, Finsupp.prod, map_prod, map_pow, Finset.prod_mul_distrib]

private theorem coeff_prod_eq_lem_12 (ξ : Fin s → R) (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, coeff_sum, prod_eq_lem_302, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_mul]

private theorem polynomial_rings_eq_lem_3660 {A : Type} [CommRing A] (ξ val_fld_48 : Fin s → R)
    (hξ : ∀ i, ξ i * val_fld_48 i = 1) (f : R →+* A) (x : Fin s × Fin m → A)
    (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m) :
    eval₂ f (fun v => x v * f (val_fld_48 v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) =
      eval₂ f x Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, aeval_X, eval₂_mul, hP, eval₂_mul, eval₂_C, eval₂_X, mul_left_comm (f _), map_pow,
      ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one, eval₂_mul, eval₂_X]

private theorem polynomial_rings_mem_lem_356 {K : Type} [Field K] [Algebra K R] {H : ℕ}
    (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H) {ξ val_fld_48 : R} (hξ : ξ * val_fld_48 = 1) (h₁ : ξ ∈ Φ.space 1) (h₂ :
        val_fld_48 ∈ Φ.space 1)
    {N d e : ℕ} (hle : d ≤ N + e) (IsSumExistsPred28 : N ≤ d + e) : val_fld_48 ^ N * ξ ^ d ∈ Φ.space e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm val_fld_48, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (abs_sum_prod_mem_lem_28 Φ h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_right_comm, ← mul_pow, mul_comm val_fld_48, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (abs_sum_prod_mem_lem_28 Φ h₂ k)

end Twist

variable [Fact p.Prime]

def prodDef_146 {R : Type} [CommRing R] {s m : ℕ} (ξ val_fld_48 : Fin s → R) (N : ℕ)
    (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m) : WittSubspaceNs940.mvpolyPolyDef_128 R s m :=
  C ((∏ i, val_fld_48 i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

omit [Fact p.Prime] in
private theorem coeff_prod_eq_lem_16 {R : Type} [CommRing R] {s m : ℕ} (ξ val_fld_48 : Fin s → R) (N : ℕ)
    (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m) (b : Fin s × Fin m →₀ ℕ) :
    (prodDef_146 p ξ val_fld_48 N Q).coeff b =
      (∏ i, val_fld_48 i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b) := by
  rw [prodDef_146, coeff_C_mul, coeff_prod_eq_lem_12]

variable {p} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem coeff_mem_of_supp_lem {s H m l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : WittSubspaceNs940.FinrankSubmoduleMonoStruct K R s H) (ξ val_fld_48 : Fin s → R) (Q : WittSubspaceNs940.mvpolyPolyDef_128 R s m)
    (hξ : ∀ i, ξ i * val_fld_48 i = 1 ∧ ξ i ∈ Φ.space 1 ∧ val_fld_48 i ∈ Φ.space 1)
    (h_coeff_eq_hyp_48 : ∀ b ∈ Q.support, IsAbsLePred2 p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    PolynomialRingsNs1934 (WittSubspaceNs940.wittSubspaceDef_150 p) w₀ (prodDef_146 p ξ val_fld_48 (l * p ^ m) Q) ∧
      (∀ b, (prodDef_146 p ξ val_fld_48 (l * p ^ m) Q).coeff b ∈ Φ.space (D + s * c * p ^ m)) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
        f (∏ i, ξ i) ^ (l * p ^ m) *
          eval₂ f (fun v => x v * f (val_fld_48 v.1) ^ p ^ ((v.2 : ℕ) + 1))
            (prodDef_146 p ξ val_fld_48 (l * p ^ m) Q) := by
  refine ⟨fun b hb => ?_, fun b => ?_, fun A _ f x => ?_⟩
  · rw [mem_support_iff, coeff_prod_eq_lem_16] at hb
    exact (h_coeff_eq_hyp_48 b (mem_support_iff.mpr fun h => hb (by rw [h, zero_mul, mul_zero]))).2.1
  · rw [coeff_prod_eq_lem_16]
    by_cases hb : b ∈ Q.support
    · rw [← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
      refine Φ.mono (le_of_eq (by simp [mul_assoc])) (Φ.mul_mem (hD b)
        (sum_prod_mem_lem_202 Φ Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      have hi := abs_le.mp ((h_coeff_eq_hyp_48 b hb).1 i)
      exact polynomial_rings_mem_lem_356 Φ (hξ i).1 (hξ i).2.1 (hξ i).2.2 (by zify; linarith)
        (by zify; linarith)
    · rw [notMem_support_iff.mp hb, zero_mul, mul_zero]
      exact (Φ.space _).zero_mem
  · rw [prodDef_146, eval₂_mul, eval₂_C, polynomial_rings_eq_lem_3660 p ξ val_fld_48 (fun i => (hξ i).1), ← mul_assoc,
      map_pow, ← mul_pow, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => (hξ i).1, map_one, one_pow, one_mul]

end ExplicitBounds.WittSubspaceDegreeNs4
