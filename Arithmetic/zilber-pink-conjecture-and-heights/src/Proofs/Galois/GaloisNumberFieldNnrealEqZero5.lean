module
public import Proofs.Topology.EventuallyContinuousDistLe2
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Galois.GaloisNumberFieldDistLe34

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {Γ Δ : Type}

theorem aux_eq_zero_lem_191 (hI : distDef_18 h) (p : aux_sym_360 L) {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Indep Z Z')
    {a : aux_sym_1917 aux_sym_247} (ha : a.AuxNs392) (hu : aux_sym_34 Z (h.W.F a)) {x : h.W.M.F} (hx : aux_sym_34 Z' x) (hx0 : x.aux_sym_181 = 0) :
    aux_sym_3781 (h.aux_sym_195 p) (h.W.F a) x = 0 := by
  have hu0 : (h.W.F a).aux_sym_181 = 0 := (h.W.aux_eq_zero_lem_665 ha).1
  haveI := h.aux_lem_6289
  have hip : aux_sym_6129 (h.W.F a) x = 0 := aux_eq_zero_lem_338 aux_sym_5944 (aux_lem_3602 ha) hu hx
  have hnn := aux_le_lem_10636 (h.aux_sym_195 p) hu0 hx0
  have hb := aux_le_lem_6679 hI p aux_sym_5944 ha hu hx hx0
  unfold aux_sym_3781 at hnn ⊢
  rw [hip] at hnn ⊢
  linarith

theorem aux_le_lem_9190 (hI : distDef_18 h) (p : aux_sym_360 L) {Z : aux_sym_1797 → Γ} {Z' : aux_sym_1797 → Δ} (aux_sym_5944 : Indep Z Z')
    {a : aux_sym_1917 aux_sym_247} (ha : a.AuxNs392) (hu : aux_sym_34 Z (h.W.F a)) {x : h.W.M.F} (hx : aux_sym_34 Z' x) (hx0 : x.aux_sym_181 = 0)
    {y : h.W.M.F} (hy : y.aux_sym_181 = 0) :
    (h.aux_sym_195 p).b y ((h.aux_sym_195 p).aux_sym_344 x) + aux_sym_6129 y (h.W.F a) ≤ (h.aux_sym_195 p).b y ((h.aux_sym_195 p).aux_sym_344 (x ⊞₂ h.W.F a)) := by
  have hd := aux_eq_zero_lem_191 hI p aux_sym_5944 ha hu hx hx0
  have h' := aux_le_lem_6957 (h.aux_sym_195 p) hy hx0 (h.W.aux_eq_zero_lem_665 ha).1
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h'
  exact h'

end aux_sym_9833.Field.AuxNs305
