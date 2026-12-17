module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Galois.GaloisNumberFieldDist12
public import Proofs.Metric.DistNnreal4
public import Proofs.Galois.GaloisNumberFieldDistEqZero4

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs2966.GaloisNumberFieldNs20
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}
  (S : AuxNs2966 h c p)

theorem aux_lem_25785 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : AuxNs2909 (aux_sym_352 Z Z'))
    (t : ℝ≥0) : ∃ u' : h.W.M.F, AuxNs305.AuxNs6591 h u' ∧ aux_sym_6440.aux_sym_9799 (t • aux_sym_9505 h.W Z) u' ∧
      (∀ y : h.W.M.F, aux_sym_34 Z y → aux_sym_6440.AuxNs5301 (t • aux_sym_9505 h.W Z) u' y) ∧
      ∀ y : h.W.M.F, AuxNs3846 y → aux_sym_34 Z' y → aux_sym_6440.AuxNs5301 (t • aux_sym_9505 h.W Z) u' y := by
  haveI : h.W.IsDense := h.aux_lem_6289
  obtain ⟨aux_sym_8534, hIs, aux_sym_5603⟩ := AuxNs2909.aux_lem_17258 aux_sym_5944.aux_decl_90 aux_sym_5944.aux_lem_150
  have htop : aux_sym_8534.top h.W = aux_sym_9505 h.W Z := aux_sym_788.Is.top (W := h.W) hIs
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (aux_sym_9505 h.W Z) (aux_sym_8534.aux_sym_191 h.W) := by
    rw [← htop]
    exact aux_sym_788.aux_sym_2786 (W := h.W) aux_sym_8534
  refine ⟨t • aux_sym_8534.aux_sym_191 h.W, (aux_sym_9833.Field.AuxNs305.aux_lem_8548 aux_sym_8534).smul t, h_step_19063.smul t, ?_, ?_⟩
  · intro y hy
    have hk : aux_sym_6440.AuxNs5301 (aux_sym_9505 h.W Z) (aux_sym_8534.aux_sym_191 h.W) y := by
      rw [← htop]
      exact aux_sym_788.aux_lem_21342 (W := h.W) (aux_sym_34.on hy (le_of_eq hIs.symm))
    exact h_step_19063.of_nnreal_lem_149 hk t
  · intro y _ hy
    have hk : aux_sym_6440.AuxNs5301 (aux_sym_9505 h.W Z) (aux_sym_8534.aux_sym_191 h.W) y := by
      rw [← htop]
      exact aux_sym_788.aux_lem_1993 (W := h.W) (aux_sym_34.aux_sym_90 (W := h.W) hy aux_sym_5603)
    exact h_step_19063.of_nnreal_lem_149 hk t

end aux_sym_10207.AuxNs2966.GaloisNumberFieldNs20
