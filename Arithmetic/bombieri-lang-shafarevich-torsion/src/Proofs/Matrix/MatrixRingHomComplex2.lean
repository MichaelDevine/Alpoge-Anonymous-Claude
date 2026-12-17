import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixSubmoduleRingHom2
import Proofs.Matrix.MatrixSubmoduleRingHomMem

namespace AuxNs4304.AuxNs98.AuxNs6016

open AuxNs2092.K SchemeGaloisNs Matrix CategoryTheory AlgebraicGeometry
open scoped ComplexOrder

variable {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {m g : ℕ}

private def auxDef_2120 (c : AuxNs6103 A.X (Fin m)) : aux_sym_1701.AuxStruct9 A.X (Fin m) :=
  ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private theorem eq_of_complex_lem_397 {c : AuxNs6103 A.X (Fin m)} {P Q : aux_sym_3628 A σ} {x : Fin m → ℂ}
    (h : c.AuxNs2941 P.aux_decl_92 x) (k : c.AuxNs2941 Q.aux_decl_92 x) : P = Q :=
  aux_sym_3628.ext (congrArg (·.left) (aux_sym_1701.AuxStruct9.aux_sym_6738.ext (auxDef_2120 c) (P := P.hom) (Q := Q.hom) h k))

open Filter Topology in
private theorem eq_zero_of_complex_lem_5 {Λ : AddSubgroup (Fin g → ℂ)} (hΛ : DiscreteTopology Λ) {v : Fin g → ℂ}
    (hm : ∀ s : ℂ, s • v ∈ Λ) : v = 0 := by
  have o : IsOpen {s : ℂ | s • v = 0} := by
    have := (discreteTopology_iff_isOpen_singleton_zero.1 hΛ).preimage
      (f := fun s : ℂ => (⟨s • v, hm s⟩ : Λ)) (by fun_prop)
    convert this using 1
    ext s
    simp [Subtype.ext_iff]
  obtain ⟨s, hs, s0⟩ : ∃ s : ℂ, s • v = 0 ∧ s ≠ 0 :=
    have hn : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s • v = 0 := nhdsWithin_le_nhds (o.mem_nhds (by simp))
    (hn.and self_mem_nhdsWithin).exists
  exact (smul_eq_zero.1 hs).resolve_left s0

theorem aux_lem_105 {u : (Fin g → ℂ) →+ aux_sym_3628 A σ} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}
    (c : AuxNs6103 A.X (Fin m)) (hΛ : aux_sym_2950.T.AuxNs420 u.ker) (aux_sym_6746 : aux_sym_2950.T.aux_sym_3548 u.ker H ϑ)
    (co : ∀ z, c.AuxNs2941 (u z).aux_decl_92 (ϑ z)) : H.PosDef := by
  have h₀ : ϑ ≠ 0 := fun e => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [e]; rfl)
  obtain ⟨aux_sym_6886, -, hk⟩ := aux_sym_6746.aux_sym_233 hΛ h₀
  have hu : ∀ v, H *ᵥ v = 0 → u v = 0 := fun v aux_sym_6589 => by
    have e : ϑ v = ϑ 0 := by simpa using hk v aux_sym_6589 0
    have k : c.AuxNs2941 (u v).aux_decl_92 (ϑ 0) := by rw [← e]; exact co v
    rw [← map_zero u]
    exact eq_of_complex_lem_397 k (co 0)
  have aux_sym_6589 : ∀ v, H *ᵥ v = 0 → v = 0 := fun v aux_sym_6589 =>
    eq_zero_of_complex_lem_5 hΛ.1 fun s => hu _ (by rw [mulVec_smul, aux_sym_6589, smul_zero])
  exact posDef_iff_dotProduct_mulVec.2 ⟨aux_sym_6886.isHermitian, fun v v0 =>
    (aux_sym_6886.dotProduct_mulVec_nonneg v).lt_of_ne' fun e => v0 (aux_sym_6589 v (aux_sym_6886.dotProduct_mulVec_zero_iff.1 e))⟩

end AuxNs4304.AuxNs98.AuxNs6016
