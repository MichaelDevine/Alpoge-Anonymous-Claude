import Proofs.WittVector.WittMvpolySubmoduleMem17

noncomputable section

namespace aux_sym_4781.AuxNs3761

open MvPolynomial aux_sym_6310

variable (p : ℕ)

section Twist

variable {R : Type} [CommRing R] {s m : ℕ}

private theorem finsupp_prod_lem_2 (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) :
    (b.prod fun v k => (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) ^ k) =
      ∏ i, ξ i ^ Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b := by
  classical
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul,
    ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1
      (fun i _ hi => by simp [aux_sym_8528.auxDef_4189, Ne.symm hi]) (by simp)]
  simp [aux_sym_8528.auxDef_4189, ← pow_mul, mul_comm]

private theorem finsupp_aeval_lem_3 (ξ : Fin s → R) (b : Fin s × Fin m →₀ ℕ) (r : R) :
    aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) (monomial b r) =
      monomial b (r * ∏ i, ξ i ^ Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) := by
  rw [aeval_monomial, monomial_eq, algebraMap_eq, C_mul, mul_assoc, ← finsupp_prod_lem_2]
  simp only [mul_pow, Finsupp.prod, map_prod, map_pow, Finset.prod_mul_distrib]

private theorem coeff_finsupp_lem_2 (ξ : Fin s → R) (Q : aux_sym_8528.mvpolyDef_24 R s m)
    (b : Fin s × Fin m →₀ ℕ) :
    (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q).coeff b =
      Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b := by
  classical
  conv_lhs => rw [Q.as_sum]
  simp only [map_sum, coeff_sum, finsupp_aeval_lem_3, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.mp h, zero_mul]

private theorem aeval_eval_of_ring_hom_lem {A : Type} [CommRing A] (ξ aux_sym_444 : Fin s → R)
    (hξ : ∀ i, ξ i * aux_sym_444 i = 1) (f : R →+* A) (x : Fin s × Fin m → A)
    (Q : aux_sym_8528.mvpolyDef_24 R s m) :
    eval₂ f (fun v => x v * f (aux_sym_444 v.1) ^ p ^ ((v.2 : ℕ) + 1))
        (aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q) =
      eval₂ f x Q := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, aeval_X, eval₂_mul, hP, eval₂_mul, eval₂_C, eval₂_X, mul_left_comm (f _), map_pow,
      ← mul_pow, ← map_mul, hξ, map_one, one_pow, mul_one, eval₂_mul, eval₂_X]

private theorem aux_mem_lem_1480 {K : Type} [Field K] [Algebra K R] {H : ℕ}
    (Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H) {ξ aux_sym_444 : R} (hξ : ξ * aux_sym_444 = 1) (h₁ : ξ ∈ Φ.space 1) (h₂ :
        aux_sym_444 ∈ Φ.space 1)
    {N d e : ℕ} (hle : d ≤ N + e) (aux_sym_1561 : N ≤ d + e) : aux_sym_444 ^ N * ξ ^ d ∈ Φ.space e := by
  rcases le_total N d with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← mul_assoc, ← mul_pow, mul_comm aux_sym_444, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (aux_mem_lem_2779 Φ h₁ k)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_right_comm, ← mul_pow, mul_comm aux_sym_444, hξ, one_pow, one_mul]
    exact Φ.mono (by omega) (aux_mem_lem_2779 Φ h₂ k)

end Twist

variable [Fact p.Prime]

def aevalProdDef {R : Type} [CommRing R] {s m : ℕ} (ξ aux_sym_444 : Fin s → R) (N : ℕ)
    (Q : aux_sym_8528.mvpolyDef_24 R s m) : aux_sym_8528.mvpolyDef_24 R s m :=
  C ((∏ i, aux_sym_444 i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

omit [Fact p.Prime] in
private theorem coeff_finsupp_lem_3 {R : Type} [CommRing R] {s m : ℕ} (ξ aux_sym_444 : Fin s → R) (N : ℕ)
    (Q : aux_sym_8528.mvpolyDef_24 R s m) (b : Fin s × Fin m →₀ ℕ) :
    (aevalProdDef p ξ aux_sym_444 N Q).coeff b =
      (∏ i, aux_sym_444 i) ^ N * (Q.coeff b * ∏ i, ξ i ^ Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) := by
  rw [aevalProdDef, coeff_C_mul, coeff_finsupp_lem_2]

variable {p} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem ring_hom_coeff_mem_lem {s H m l c w₀ D : ℕ} {R : Type} [CommRing R] [Algebra K R]
    (Φ : aux_sym_8528.FinrankSubmoduleStruct K R s H) (ξ aux_sym_444 : Fin s → R) (Q : aux_sym_8528.mvpolyDef_24 R s m)
    (hξ : ∀ i, ξ i * aux_sym_444 i = 1 ∧ ξ i ∈ Φ.space 1 ∧ aux_sym_444 i ∈ Φ.space 1)
    (h_step_45126 : ∀ b ∈ Q.support, finsuppDef p l c w₀ b) (hD : ∀ b, Q.coeff b ∈ Φ.space D) :
    AuxNs5760 (aux_sym_8528.auxDef_1566 p) w₀ (aevalProdDef p ξ aux_sym_444 (l * p ^ m) Q) ∧
      (∀ b, (aevalProdDef p ξ aux_sym_444 (l * p ^ m) Q).coeff b ∈ Φ.space (D + s * c * p ^ m)) ∧
      ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
        f (∏ i, ξ i) ^ (l * p ^ m) *
          eval₂ f (fun v => x v * f (aux_sym_444 v.1) ^ p ^ ((v.2 : ℕ) + 1))
            (aevalProdDef p ξ aux_sym_444 (l * p ^ m) Q) := by
  refine ⟨fun b hb => ?_, fun b => ?_, fun A _ f x => ?_⟩
  · rw [mem_support_iff, coeff_finsupp_lem_3] at hb
    exact (h_step_45126 b (mem_support_iff.mpr fun h => hb (by rw [h, zero_mul, mul_zero]))).2.1
  · rw [coeff_finsupp_lem_3]
    by_cases hb : b ∈ Q.support
    · rw [← Finset.prod_pow, mul_left_comm, ← Finset.prod_mul_distrib]
      refine Φ.mono (le_of_eq (by simp [mul_assoc])) (Φ.mul_mem (hD b)
        (sum_prod_mem_of_finset_lem_46 Φ Finset.univ _ (fun _ => c * p ^ m) fun i _ => ?_))
      have hi := abs_le.mp ((h_step_45126 b hb).1 i)
      exact aux_mem_lem_1480 Φ (hξ i).1 (hξ i).2.1 (hξ i).2.2 (by zify; linarith)
        (by zify; linarith)
    · rw [notMem_support_iff.mp hb, zero_mul, mul_zero]
      exact (Φ.space _).zero_mem
  · rw [aevalProdDef, eval₂_mul, eval₂_C, aeval_eval_of_ring_hom_lem p ξ aux_sym_444 (fun i => (hξ i).1), ← mul_assoc,
      map_pow, ← mul_pow, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => (hξ i).1, map_one, one_pow, one_mul]

end aux_sym_4781.AuxNs3761
