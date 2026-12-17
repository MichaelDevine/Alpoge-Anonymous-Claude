module
public import Proofs.Galois.GaloisNumberFieldDistEqZero6
public import Proofs.Topology.EventuallyContinuousDistLe2
public import Proofs.Metric.DistNnrealLe17
public import Proofs.Measure.MeasureIntegralFilterLe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L}

theorem aux_eq_zero_lem_2162 (p : aux_sym_360 L) {u x : h.W.M.F} (hu : AuxNs6591 h u) (hx : AuxNs6591 h x) :
    aux_sym_3781 (h.aux_sym_195 p) u x = 0 := by
  have hu0 := hu.aux_sym_8397
  have hx0 := hx.aux_sym_8397
  have hiso := hu.aux_sym_369 (aux_lem_15449 h) p hx
  have hb := ((h.aux_sym_195 p).dist_eq_zero_lem_4 u x).2 ((h.aux_sym_195 p).aux_sym_344 x) ((h.aux_sym_195 p).dist_nnreal_eq_zero_lem x x).2.1
  rw [(h.aux_sym_195 p).dist_eq_lem_21, aux_eq_lem_12444 hu0, aux_eq_lem_12444 hx0, dist_comm, hiso, aux_sym_10020.dist_lem] at hb
  have hnn := aux_le_lem_10636 (h.aux_sym_195 p) hu0 hx0
  unfold aux_sym_3781 at hnn ⊢
  linarith

theorem aux_le_lem_831 (p : aux_sym_360 L) {x x' T T' Λ : h.W.M.F} (hx : AuxNs6591 h x) (hx' : AuxNs6591 h x')
    (hT : AuxNs6591 h T) (hT' : AuxNs6591 h T') (h_step_19063 : aux_sym_6440.aux_sym_9799 T T') (he : x ⊞₂ T = x' ⊞₂ T)
    (hkx : aux_sym_6440.AuxNs5301 T T' x') (h_step_25358 : aux_sym_6440.AuxNs5301 T T' Λ) (hΛ : Λ.aux_sym_181 = 0) :
    (h.aux_sym_195 p).b Λ ((h.aux_sym_195 p).aux_sym_344 x) ≤ (h.aux_sym_195 p).b Λ ((h.aux_sym_195 p).aux_sym_344 x') := by
  have hx0 := hx.aux_sym_8397
  have h_step_13186 := hx'.aux_sym_8397
  have aux_sym_4786 := hT.aux_sym_8397
  have h_step_21873 := hT'.aux_sym_8397
  have hd := aux_eq_zero_lem_2162 p hT hx
  have h1 := aux_le_lem_6957 (h.aux_sym_195 p) hΛ hx0 aux_sym_4786
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero, he] at h1
  have hk : aux_sym_6440.AuxNs5301 T T' (x' ⊞₂ T) := h_step_19063.aux_lem_29127 hkx h_step_19063.aux_sym_5519
  have hip : aux_sym_6129 (x' ⊞₂ T) T' + aux_sym_6129 (x' ⊞₂ T) T = 0 := by
    have := (h_step_19063.aux_sym_6701 (x' ⊞₂ T)).1 hk
    linarith
  have hm : (x' ⊞₂ T).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_2289, h_step_13186, aux_sym_4786, add_zero]
  have hsum : T' ⊞₂ T = 0 := h_step_19063.symm
  have h2 := aux_lem_12011 (h.aux_sym_195 p) hm h_step_21873 aux_sym_4786 hΛ hsum (hT'.dist_eq_of_nnreal_lem_6 (aux_lem_15449 h) p hT) hip
  rw [h_step_19063.aux_eq_lem_8972 hkx] at h2
  have h_step_25913 := (h_step_19063.aux_sym_6701 Λ).1 h_step_25358
  linarith

end aux_sym_9833.Field.AuxNs305
