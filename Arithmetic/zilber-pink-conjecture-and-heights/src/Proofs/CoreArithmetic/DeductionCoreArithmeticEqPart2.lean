import Mathlib
import Proofs.CoreArithmetic.DeductionSum608

namespace Deduction

namespace ArtinGaloisNs1706

namespace CoreArithmeticNs1882

variable {A : Type*} [AddCommGroup A]

theorem core_arithmetic_eq_lem_20842 (σ : AddMonoid.End A) (n : ℕ) : sumDef_608 σ n * σ = σ * sumDef_608 σ n := by
  unfold sumDef_608
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_mul_comm' σ i)

theorem core_arithmetic_le_lem_2138 (σ : AddMonoid.End A) (n : ℕ) : (1 - σ) * sumDef_608 σ n = 1 - σ ^ n := by
  unfold sumDef_608
  exact mul_neg_geom_sum σ n

theorem core_arithmetic_le_lem_1398 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (sumDef_608 σ n).range ≤ (1 - σ).ker := by
  rintro _ ⟨a, rfl⟩
  change ((1 - σ) * sumDef_608 σ n) a = 0
  rw [core_arithmetic_le_lem_2138, hσ, sub_self]
  rfl

theorem core_arithmetic_le_lem_2784 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (1 - σ).range ≤ (sumDef_608 σ n).ker := by
  rintro _ ⟨a, rfl⟩
  change (sumDef_608 σ n * (1 - σ)) a = 0
  have h : sumDef_608 σ n * (1 - σ) = (1 - σ) * sumDef_608 σ n := by
    rw [mul_sub, sub_mul, mul_one, one_mul, core_arithmetic_eq_lem_20842]
  rw [h, core_arithmetic_le_lem_2138, hσ, sub_self]
  rfl

end CoreArithmeticNs1882

end ArtinGaloisNs1706

end Deduction
