module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart17
public import Proofs.MatrixLinear.CorollariesMatrixLinearEqPart6

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem artin_galois_eq_lem_1056 (f : Frame W p L) (h_step_hyp_52370 : IntermediateField.adjoin ℚ {jInv W} = ⊤)
    (a b : F →+* L) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ (abelianHeightsDef_192 (f.τ b)).lattice ↔ ∃ ω ∈ (abelianHeightsDef_192 (f.τ a)).lattice, z = c * ω) :
    a = b := by
  have hbasis : (matrixLinearDef_820 (f.τ a) c hc).lattice = (matrixLinearDef_820 (f.τ b) 1 one_ne_zero).lattice := by
    ext z
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    have hb : (∃ m n : ℤ, (m : ℂ) * 1 + n * (1 * (f.τ b : ℂ)) = z) ↔
        ∃ ω ∈ (abelianHeightsDef_192 (f.τ a)).lattice, z = c * ω := by
      simp only [one_mul]
      exact PeriodPair.mem_lattice.symm.trans (h z)
    have ha : (∃ m n : ℤ, (m : ℂ) * c + n * (c * (f.τ a : ℂ)) = z) ↔
        ∃ ω ∈ (abelianHeightsDef_192 (f.τ a)).lattice, z = c * ω := by
      constructor
      · rintro ⟨m, n, rfl⟩
        exact ⟨m * 1 + n * (f.τ a : ℂ), PeriodPair.mem_lattice.2 ⟨m, n, rfl⟩, by ring⟩
      · rintro ⟨ω, hω, rfl⟩
        obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hω
        refine ⟨m, n, ?_⟩
        rw [← hmn]
        change (m : ℂ) * c + n * (c * (f.τ a : ℂ)) = c * (m * 1 + n * (f.τ a : ℂ))
        ring
    exact ha.trans hb.symm
  obtain ⟨g, hg⟩ := matrix_linear_eq_lem_11184 hc hbasis
  have matrix_eq_zero_lem_168 : discrMatrixDef (f.τ a) = discrMatrixDef (f.τ b) := (core_arithmetic_eq_lem_5572.2 _ _).2 ⟨g, hg⟩
  have hj : a (jInv W) = b (jInv W) := by
    apply f.ι.injective
    rw [jInv, f.invariant, f.invariant, matrix_eq_zero_lem_168]
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ {jInv W} := h_step_hyp_52370 ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hj
  | algebraMap r => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | inv y _ hy => rw [map_inv₀, map_inv₀, hy]
  | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]

end Corollaries.ConvexMeasureNs62
