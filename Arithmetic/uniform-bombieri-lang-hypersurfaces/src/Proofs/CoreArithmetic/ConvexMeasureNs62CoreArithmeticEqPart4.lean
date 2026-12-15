module
public import Proofs.AbelianHeights.ConvexMeasureNs62Sum532
import Proofs.AbelianHeights.CorollariesAbelianHeights812

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private lemma core_arithmetic_eq_lem_6910 {c a b a' b' : ℂ} (hc : c ≠ 0) (ha : a' = c ^ 12 * a)
    (hb : b' = c ^ 12 * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem matrix_linear_eq_lem_9866 (k : Fin 3) {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) (z : ℂ) :
    absZmodDef_22 k L' z = absZmodDef_22 k L (c * z) := by
  obtain ⟨hP, hg₂, hg₃⟩ := abelian_heights_eq_lem_2524 L L' c hc h
  fin_cases k <;> simp only [absZmodDef_22] <;> rw [hg₂, hg₃, hP] <;>
    exact core_arithmetic_eq_lem_6910 hc (by ring) (by ring)

end Corollaries.ConvexMeasureNs62
