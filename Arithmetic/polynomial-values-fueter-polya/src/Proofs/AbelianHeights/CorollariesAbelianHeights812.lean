module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticNs868

@[expose] public section

namespace Corollaries

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def abelianHeightsDef_812 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) : L'.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).mp l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).mpr (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma abelian_heights_eq_lem_2514 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) (l : L.lattice) :
    ((abelianHeightsDef_812 L L' hc h).symm l : ℂ) = c⁻¹ * l := rfl

private lemma abelian_heights_eq_lem_2274 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) (n : ℕ) : L'.G n = c ^ n * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (abelianHeightsDef_812 L L' hc h).symm.tsum_eq, ← tsum_mul_left]
  congr with l
  rw [abelian_heights_eq_lem_2514, mul_pow, mul_inv, inv_pow, inv_inv]

private lemma abelian_heights_eq_lem_1054 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (abelianHeightsDef_812 L L' hc h).symm.tsum_eq, ← tsum_mul_left]
  congr with l
  rw [abelian_heights_eq_lem_2514]
  have hz : z - c⁻¹ * (l : ℂ) = c⁻¹ * (c * z - l) := by
    rw [mul_sub, inv_mul_cancel_left₀ hc]
  rw [hz]
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  ring

theorem abelian_heights_eq_lem_2524 (L L' : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ L'.lattice ↔ c * x ∈ L.lattice) :
    (∀ z : ℂ, L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z)) ∧
      L'.g₂ = c ^ 4 * L.g₂ ∧ L'.g₃ = c ^ 6 * L.g₃ := by
  refine ⟨abelian_heights_eq_lem_1054 L L' hc h, ?_, ?_⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, abelian_heights_eq_lem_2274 L L' hc h]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, abelian_heights_eq_lem_2274 L L' hc h]
    ring

end Corollaries
