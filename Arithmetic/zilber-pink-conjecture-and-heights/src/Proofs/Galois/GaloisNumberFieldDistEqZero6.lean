module
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Metric.DistNnreal6
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFilterDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L}

theorem AuxNs6591.aux_sym_8397 {u : h.W.M.F} (hu : AuxNs6591 h u) : u.aux_sym_181 = 0 := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact (h.W.aux_eq_zero_lem_665 hx).1

theorem AuxNs6591.aux_sym_3123 {u : h.W.M.F} (hu : AuxNs6591 h u) : AuxNs3846 u := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact aux_lem_3602 hx

theorem AuxNs6591.smul {u : h.W.M.F} (hu : AuxNs6591 h u) (t : ℝ≥0) : AuxNs6591 h (t • u) := by
  obtain ⟨x, hx, rfl⟩ := hu
  by_cases ht : t = 0
  · subst ht
    refine ⟨aux_sym_1917.aux_sym_256, ⟨∅, aux_sym_1917.aux_lem_14245⟩, ?_⟩
    rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    exact h.W.aux_sym_7334
  · refine ⟨x.aux_sym_226 t, ?_, h.W.scale t x ht hx⟩
    obtain ⟨I, h_step_52395⟩ := hx
    exact ⟨I, h_step_52395.aux_sym_226 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem aux_lem_23461 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) : AuxNs6591 h (aux_sym_9505 h.W Z) := by
  exact ⟨_, aux_lem_15041 aux_sym_5944, rfl⟩

theorem aux_lem_8548 (B : aux_sym_788) : AuxNs6591 h (B.aux_sym_191 h.W) := by
  have hg : AuxNs4763 B.g.1 := B.g.2
  exact ⟨(aux_sym_1917.aux_sym_8411 ⊤ B.I).move B.g.1, (of_finset_lem_193 B.I).move hg, (h.W.aux_eq_lem_11722 B.g (of_finset_lem_193 B.I)).symm⟩

theorem AuxNs6591.aux_sym_369 (hI : distDef_18 h) (p : aux_sym_360 L) {u u' : h.W.M.F} (hu : AuxNs6591 h u) (hu' : AuxNs6591 h u') :
    dist ((h.aux_sym_195 p).aux_sym_344 u) ((h.aux_sym_195 p).aux_sym_344 u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  rw [hI p x x' hx hx', aux_eq_lem_12444 (h.W.aux_eq_zero_lem_665 hx).1, aux_eq_lem_12444 (h.W.aux_eq_zero_lem_665 hx').1]

theorem AuxNs6591.dist_eq_of_nnreal_lem_6 (hI : distDef_18 h) (p : aux_sym_360 L) {u u' : h.W.M.F} (hu : AuxNs6591 h u)
    (hu' : AuxNs6591 h u') (t : ℝ≥0) :
    dist ((h.aux_sym_195 p).aux_sym_344 (t • u)) ((h.aux_sym_195 p).aux_sym_344 (t • u')) = t * dist u u' := by
  rw [(hu.smul t).aux_sym_369 hI p (hu'.smul t), aux_sym_10020.dist_eq_of_nnreal_lem]

end aux_sym_9833.Field.AuxNs305
