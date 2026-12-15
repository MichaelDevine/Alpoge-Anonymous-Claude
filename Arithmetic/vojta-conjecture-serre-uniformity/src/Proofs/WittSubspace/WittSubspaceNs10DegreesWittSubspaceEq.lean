import Proofs.WittSubspace.WittSubspaceNs10PrimeEqPred90

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceDegreesNs6

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_supp_lem_8 {v : ConvexMeasureNs106 dep} {k : ℕ} {a : CombinatoricsGraphNs4 dep} (ha : a ∈ ((X v ^ k : CoreArithmeticNs16 K dep)).support) :
    deg_ne_lem p 1 a = k * val_iff_lem_160 p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem witt_subspace_mem_lem_394 {γ γ' : ℝ} (h : γ ≤ γ') {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ) : Q ∈ IsSubmoduleAbsLePred p dep K 1 γ' :=
  supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

def IsPrimeCoeffLtPred {n : ℕ} (hn : 0 < n) (l : ι) : ConvexMeasureNs106 fun _ : ι => n := ⟨(l, 0), hn⟩

theorem witt_subspace_eq_lem_144 {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * val_iff_lem_160 p (IsPrimeCoeffLtPred hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [val_iff_lem_160, IsPrimeCoeffLtPred, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem witt_subspace_eq_of_supp_lem_4 {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : CombinatoricsGraphNs4 fun _ : ι => n}
    (ha : a ∈ ((X (IsPrimeCoeffLtPred hn l) ^ (p ^ (n - 1) * t) : CoreArithmeticNs16 K fun _ : ι => n)).support) : deg_ne_lem p 1 a = t := by
  rw [witt_subspace_eq_of_supp_lem_8 ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, witt_subspace_eq_lem_144, mul_one]

theorem witt_subspace_mem_lem_622 {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (IsPrimeCoeffLtPred hn l) ^ p ^ (n - 1) : CoreArithmeticNs16 K fun _ : ι => n) ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 1 := by
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [witt_subspace_eq_of_supp_lem_4 hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem witt_subspace_eq_lem_2702 (hn : 0 < n) (l : ν) :
    IsPolynomialRingsExistsPred102 p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) (X l) = X (IsPrimeCoeffLtPred hn l) ^ p ^ (n - 1) := by
  simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, IsPrimeCoeffLtPred, hn]

theorem witt_coeff_eq_lem_100 (hn : 0 < n) (m : WittSubspaceNs46 p) (a b c : ν) :
    (eval₂ (WittVector.map C) (threeSiteGhzOrWittVar p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p)) (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (IsPrimeCoeffLtPred hn a) - X (IsPrimeCoeffLtPred hn b) * X (IsPrimeCoeffLtPred hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, threeSiteGhzOrWittVar, IsPrimeCoeffLtPred, hn]

theorem witt_subspace_mem_lem_332 {γ : ℝ} (N : ℕ) {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ν => n}
    (hQ : Q ∈ IsSubmoduleAbsLePred p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ) :
    (N : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ν => n) * Q ∈ IsSubmoduleAbsLePred p (fun _ : ν => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem coeff_mem_lem_98 (hn : 0 < n) (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ν => n)) (i : κ) {t k' : ℕ}
    (ht : 1 ≤ t) (abs_exists_of_submodule_lem_2 : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n k' r := by
  rw [← pow_mul, submoduleAbsDef_20]
  refine ⟨X (IsPrimeCoeffLtPred hn i) ^ (p ^ (n - 1) * t), ⟨supp_iff_lem_72.2 fun a ha => ?_, supp_iff_lem_50.2 fun a ha => ?_⟩, ?_⟩
  · rw [witt_subspace_eq_of_supp_lem_4 hn i t ha]; exact_mod_cast ht
  · rw [witt_subspace_eq_of_supp_lem_4 hn i t ha]; exact_mod_cast abs_exists_of_submodule_lem_2
  · change ev (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : κ => n) r (X (IsPrimeCoeffLtPred hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end WittSubspaceDegreesNs6

open WittSubspaceDegreesNs6 in
theorem coeff_eq_lem_588 : WittSubspaceDegreesNs6 := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [witt_subspace_eq_lem_2702 hn a, witt_subspace_eq_lem_2702 hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (IsPrimeCoeffLtPred hn a) - X (IsPrimeCoeffLtPred hn b) * X (IsPrimeCoeffLtPred hn c) := by
    rw [hr, witt_coeff_eq_lem_100 hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have h_coeff_sum_eq_hyp_2 : (r i).coeff 0 ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1)) * X (IsPrimeCoeffLtPred hn a) ^ p ^ (n - 1) -
      X (IsPrimeCoeffLtPred hn b) ^ p ^ (n - 1) * X (IsPrimeCoeffLtPred hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (IsPrimeCoeffLtPred hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (IsPrimeCoeffLtPred hn b) ^ p ^ (n - 1) * X (IsPrimeCoeffLtPred hn c) ^ p ^ (n - 1)) := by
    rw [h_coeff_sum_eq_hyp_2, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have core_arithmetic_eq_lem_3266 : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := witt_subspace_mem_lem_622 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) hn b
  have hc := witt_subspace_mem_lem_622 (p := p) (K := MatrixLinearNs370.AlgClosureLoc6 p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | matrix_linear_exists_lem_1318
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_332 _ (abs_mem_lem_232 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right (coeff_mem_lem_98 hn r i matrix_linear_exists_lem_1318 (k' := k') (by omega))) ?_
    refine witt_subspace_mem_lem_394 ?_ (witt_subspace_mem_lem_190 (witt_subspace_mem_lem_332 _ (abs_mem_lem_232 (witt_subspace_mem_lem_190 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub core_arithmetic_eq_lem_3266] at this ⊢
    linarith
end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
