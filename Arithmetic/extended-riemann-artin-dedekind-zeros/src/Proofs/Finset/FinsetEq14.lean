import Mathlib
import Proofs.Finset.FinsetCardSum87

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs3193

variable {A : Type*} [AddCommGroup A]

theorem aux_eq_lem_13421 (σ : AddMonoid.End A) (n : ℕ) : finsetSumDef_149 σ n * σ = σ * finsetSumDef_149 σ n := by
  unfold finsetSumDef_149
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pow_mul_comm' σ i)

theorem aux_eq_lem_5174 (σ : AddMonoid.End A) (n : ℕ) : (1 - σ) * finsetSumDef_149 σ n = 1 - σ ^ n := by
  unfold finsetSumDef_149
  exact mul_neg_geom_sum σ n

theorem aux_le_lem_2036 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (finsetSumDef_149 σ n).range ≤ (1 - σ).ker := by
  rintro _ ⟨a, rfl⟩
  change ((1 - σ) * finsetSumDef_149 σ n) a = 0
  rw [aux_eq_lem_5174, hσ, sub_self]
  rfl

theorem aux_le_lem_4243 (σ : AddMonoid.End A) (n : ℕ) (hσ : σ ^ n = 1) :
    (1 - σ).range ≤ (finsetSumDef_149 σ n).ker := by
  rintro _ ⟨a, rfl⟩
  change (finsetSumDef_149 σ n * (1 - σ)) a = 0
  have h : finsetSumDef_149 σ n * (1 - σ) = (1 - σ) * finsetSumDef_149 σ n := by
    rw [mul_sub, sub_mul, mul_one, one_mul, aux_eq_lem_13421]
  rw [h, aux_eq_lem_5174, hσ, sub_self]
  rfl

end AuxNs3193

end AuxNs3766

end AuxNs288
