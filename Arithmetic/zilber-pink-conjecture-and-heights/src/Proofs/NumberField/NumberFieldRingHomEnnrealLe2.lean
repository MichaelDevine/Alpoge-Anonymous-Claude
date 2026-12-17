module
public import Proofs.Galois.GaloisNumberFieldMatrixDefs2
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.Measure.MeasureMatrixDetEq11
public import Proofs.Matrix.MatrixEnnrealOptionEq
public import Proofs.Measure.MeasureMatrixSubmoduleIff2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

namespace NumberFieldRingHomNs2
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

theorem aux_le_lem_4524 (V : M.Sub Unit) (v : Unit → K) : V.aux_sym_139 v ≤ V := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  obtain ⟨w, hw, rfl⟩ := AuxStruct26.Sub.aux_iff_lem_2056.1 hx
  have h : (fun i : Unit => v i • w) = v () • fun _ : Unit => w := by
    funext i
    cases i
    rfl
  rw [h]
  exact V.1.smul_mem _ hw

theorem aux_le_lem_1832 (V : M.Sub Unit) {v : Unit → K} (aux_sym_6589 : v () ≠ 0) : V ≤ V.aux_sym_139 v := by
  rw [AuxStruct26.Sub.aux_iff_lem_16]
  intro x hx
  refine AuxStruct26.Sub.aux_iff_lem_2056.2 ⟨(v ())⁻¹ • x (), ?_, ?_⟩
  · have h : (fun _ : Unit => (v ())⁻¹ • x ()) = (v ())⁻¹ • x := by
      funext i
      cases i
      rfl
    rw [h]
    exact V.1.smul_mem _ hx
  · funext i
    cases i
    rw [smul_smul, mul_inv_cancel₀ aux_sym_6589, one_smul]

end NumberFieldRingHomNs2

theorem ne_zero_of_number_field_ring_hom_lem_3 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]
    (ω : Module.Basis D ℤ (𝓞 L)) {K : Type} [Field K] (f : 𝓞 L →+* K) : ∃ j, f (ω j) ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : f 1 = 0 := by
    rw [← ω.sum_repr 1, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, h j, smul_zero]
  have h2 := map_one f
  rw [h1] at h2
  exact zero_ne_one h2

namespace AuxNs3692
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : aux_sym_279} (aux_sym_6979 : AuxNs3692 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* aux_sym_7243 P)

theorem aux_eq_lem_11693 (U : A.M.Sub Unit) : aux_sym_6979.ringHomDef_154 ω ι (aux_sym_6979.ext Unit U) = A.red P U := by
  unfold AuxNs3692.ringHomDef_154
  rw [aux_sym_6979.aux_sym_2495, aux_sym_279.aux_eq_lem_15439, aux_sym_3844.i_sup_eq_of_matrix_lem_3]
  obtain ⟨j, hj⟩ := ne_zero_of_number_field_ring_hom_lem_3 ω ι
  apply le_antisymm
  · exact iSup_le fun d => NumberFieldRingHomNs2.aux_le_lem_4524 _ _
  · refine (NumberFieldRingHomNs2.aux_le_lem_1832 _ (v := fun k => matrixDef_116 ω ι Unit k ((), j)) ?_).trans (le_iSup_of_le j le_rfl)
    simpa [matrixDef_116] using hj

end AuxNs3692

end aux_sym_9833.Field
