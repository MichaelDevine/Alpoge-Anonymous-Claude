module
public import Proofs.WittSubspace.IsValidWittAuxiliaryPolyWittSubspaceNs514
public import Foundations.TensorSpectrum.WittJetPolynomialsProdEqSumPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial
open scoped ENNReal

theorem core_arithmetic_prop_of_prime_lem_20 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    sumDef_180 p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ wittMvpolyPolyDef_78 p v)⁻¹ := by
  rw [← WittJetPolynomials.prod_eq_of_sum_lem_6]
  unfold sumDef_180
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem core_arithmetic_prop_of_prime_lem_80 (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    sumDef_180 p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      sumDef_180 p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [core_arithmetic_prop_of_prime_lem_20]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : wittMvpolyPolyDef_78 p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def coreArithmeticDef_2450 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem core_arithmetic_lt_lem_128 {N : ℕ} (hN : N ≠ 0) : coreArithmeticDef_2450 N ^ N = 2⁻¹ := by
  unfold coreArithmeticDef_2450
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem core_arithmetic_ne_zero_lem_102 (N : ℕ) : 0 < coreArithmeticDef_2450 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem core_arithmetic_le_lem_5038 {N : ℕ} (hN : N ≠ 0) : coreArithmeticDef_2450 N < 1 := by
  by_contra h
  have h1 : 1 ≤ coreArithmeticDef_2450 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [core_arithmetic_lt_lem_128 hN] at h1
  exact absurd h1 (by norm_num)

end Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial

theorem Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.prime_ne_zero_lem_16 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.IsWittSubspaceExistsPred212 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_le_lem_5038 hN
  exact ⟨_, Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_ne_zero_lem_102 _, hx, Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_lt_lem_128 hN,
    Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial.core_arithmetic_prop_of_prime_lem_80 p hx⟩
