module
public import Proofs.NumberField.NumberFieldMatrixDet47
public import Proofs.Topology.ComplexFilter2
public import Proofs.Matrix.MatrixComplexFilterEq2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem eq_of_intermediate_field_ring_hom_lem (f : Frame W p L) (h_step_46349 : IntermediateField.adjoin ℚ {aux_sym_4971 W} = ⊤)
    (a b : F →+* L) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ (aux_sym_2315 (f.τ b)).lattice ↔ ∃ ω ∈ (aux_sym_2315 (f.τ a)).lattice, z = c * ω) :
    a = b := by
  have hbasis : (linIndepComplexDef_8 (f.τ a) c hc).lattice = (linIndepComplexDef_8 (f.τ b) 1 one_ne_zero).lattice := by
    ext z
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    have hb : (∃ m n : ℤ, (m : ℂ) * 1 + n * (1 * (f.τ b : ℂ)) = z) ↔
        ∃ ω ∈ (aux_sym_2315 (f.τ a)).lattice, z = c * ω := by
      simp only [one_mul]
      exact PeriodPair.mem_lattice.symm.trans (h z)
    have ha : (∃ m n : ℤ, (m : ℂ) * c + n * (c * (f.τ a : ℂ)) = z) ↔
        ∃ ω ∈ (aux_sym_2315 (f.τ a)).lattice, z = c * ω := by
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
  obtain ⟨g, hg⟩ := eq_of_complex_lem_889 hc hbasis
  have aux_sym_5952 : aux_sym_10519 (f.τ a) = aux_sym_10519 (f.τ b) := (aux_lem_7194.2 _ _).2 ⟨g, hg⟩
  have hj : a (aux_sym_4971 W) = b (aux_sym_4971 W) := by
    apply f.ι.injective
    rw [aux_sym_4971, f.invariant, f.invariant, aux_sym_5952]
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ {aux_sym_4971 W} := h_step_46349 ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hj
  | algebraMap r => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | inv y _ hy => rw [map_inv₀, map_inv₀, hy]
  | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]

end AuxNs3019.AuxNs273
