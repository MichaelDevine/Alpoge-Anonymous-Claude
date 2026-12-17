module
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Ideal.IdealRingHomNnrealEq
public import Proofs.Measure.MeasureGaloisNumberFieldEq152
public import Proofs.Measure.MeasureGaloisNumberField373

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L) (p : aux_sym_360 L)

theorem aux_eq_lem_16120 {u u' y : h.W.M.F} (hu : AuxNs6591 h u) (hu' : AuxNs6591 h u')
    (h_step_19063 : aux_sym_6440.aux_sym_9799 u u') (h0 : u ⊞₂ u' = 0) (hk : aux_sym_6440.AuxNs5301 u u' y)
    (hr : aux_sym_6440.aux_sym_9799 (h.auxDef_6224 p u) (h.auxDef_6224 p u')) :
    aux_sym_6440.AuxNs5301 (h.auxDef_6224 p u) (h.auxDef_6224 p u') (h.auxDef_6224 p y) ∧ aux_sym_6129 (h.auxDef_6224 p y) (h.auxDef_6224 p u) = aux_sym_6129 y u ∧
      h.auxDef_6224 p (y ⊞₂ u) = h.auxDef_6224 p y ⊞₂ h.auxDef_6224 p u :=
  AuxNs2698.aux_eq_lem_16120 h p hu hu' h_step_19063 h0 hk hr

theorem of_nnreal_finset_lem_2 {ι : Type} (s : Finset ι) (g : auxDef_4947) (I : ι → Finset aux_sym_247)
    (hI : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j)) (c : ι → ℝ≥0) :
    aux_sym_6440.aux_sym_9799 (h.auxDef_6224 p (aux_sym_4518 s fun i => c i • (aux_sym_788.mk g (I i)).top h.W))
      (h.auxDef_6224 p (aux_sym_4518 s fun i => c i • (aux_sym_788.mk g (I i)).aux_sym_191 h.W)) :=
  AuxNs2698.of_nnreal_finset_lem_2 h p s g I hI c

theorem aux_eq_lem_6944 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) : h.auxDef_6224 p (aux_sym_9505 h.W Z) = aux_sym_9505 (h.A.res p.1.P) Z := by
  unfold aux_sym_9505
  exact AuxStruct6.aux_eq_lem_9831 h p _ (aux_lem_15041 aux_sym_5944)

theorem aux_eq_lem_7841 (B : aux_sym_788) : h.auxDef_6224 p (B.top h.W) = B.top (h.A.res p.1.P) := by
  rw [aux_sym_788.aux_sym_155 (W := h.W), aux_sym_788.aux_sym_155 (W := h.A.res p.1.P), AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22,
    AuxStruct6.aux_lem_31005, aux_eq_lem_6944 h p (aux_sym_1069.of_finset_lem_390 _)]

theorem aux_eq_lem_8801 (B : aux_sym_788) : h.auxDef_6224 p (B.aux_sym_191 h.W) = B.aux_sym_191 (h.A.res p.1.P) := by
  unfold aux_sym_788.aux_sym_191 finsetDef_215
  rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, AuxStruct6.aux_lem_31005, AuxStruct6.aux_eq_lem_9831 h p _ (of_finset_lem_193 _)]

theorem of_nnreal_lem_53 (B : aux_sym_788) (c : ℝ≥0) :
    aux_sym_6440.aux_sym_9799 (h.auxDef_6224 p (c • B.top h.W)) (h.auxDef_6224 p (c • B.aux_sym_191 h.W)) := by
  rw [AuxStruct6.auxDef_6224, AuxStruct6.auxDef_6224, aux_sym_5890.eq_of_nnreal_lem_449, aux_sym_5890.eq_of_nnreal_lem_449, ← AuxStruct6.auxDef_6224, ← AuxStruct6.auxDef_6224, aux_eq_lem_7841, aux_eq_lem_8801]
  exact (aux_sym_788.aux_sym_2786 (W := h.A.res p.1.P) B).smul c

end aux_sym_9833.Field.AuxNs305.AuxNs6869
