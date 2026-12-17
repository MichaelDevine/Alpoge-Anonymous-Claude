module

public import Proofs.Metric.DistNnreal5
public import Proofs.Metric.DistNnreal4
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistExists3

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable {A : aux_sym_279}

theorem AuxNs6591.aux_sym_8397 {u : A.M.F} (h : AuxNs6591 A u) : u.aux_sym_181 = 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact (A.toAuxStruct53.aux_eq_zero_lem_665 hx).1

theorem AuxNs6591.smul {u : A.M.F} (h : AuxNs6591 A u) (t : ℝ≥0) : AuxNs6591 A (t • u) := by
  obtain ⟨x, hx, rfl⟩ := h
  by_cases ht : t = 0
  · subst ht
    refine ⟨aux_sym_1917.aux_sym_256, ⟨∅, aux_sym_1917.aux_lem_14245⟩, ?_⟩
    rw [aux_sym_10020.nnreal_eq_zero_lem_2]
    exact A.toAuxStruct53.aux_sym_7334
  · refine ⟨x.aux_sym_226 t, ?_, A.toAuxStruct53.scale t x ht hx⟩
    obtain ⟨I, h_step_52395⟩ := hx
    exact ⟨I, h_step_52395.aux_sym_226 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem aux_lem_23461 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) : AuxNs6591 A (aux_sym_9505 A.toAuxStruct53 Z) := by
  exact ⟨_, aux_lem_15041 aux_sym_5944, rfl⟩

theorem aux_lem_8548 (B : aux_sym_788) : AuxNs6591 A (B.aux_sym_191 A.toAuxStruct53) := by
  have hg : AuxNs4763 B.g.1 := B.g.2
  exact ⟨(aux_sym_1917.aux_sym_8411 ⊤ B.I).move B.g.1, (of_finset_lem_193 B.I).move hg, (A.toAuxStruct53.aux_eq_lem_11722 B.g (of_finset_lem_193 B.I)).symm⟩

theorem AuxNs6591.aux_sym_369 (hI : distDef_18 A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : AuxNs6591 A u) (h' : AuxNs6591 A u') :
    dist ((A.pl ℓ).aux_sym_344 u) ((A.pl ℓ).aux_sym_344 u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', rfl⟩ := h'
  rw [hI ℓ x x' hx hx', aux_eq_lem_12444 (A.toAuxStruct53.aux_eq_zero_lem_665 hx).1, aux_eq_lem_12444 (A.toAuxStruct53.aux_eq_zero_lem_665 hx').1]

theorem AuxNs6591.dist_eq_of_nnreal_lem_6 (hI : distDef_18 A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : AuxNs6591 A u)
    (h' : AuxNs6591 A u') (t : ℝ≥0) :
    dist ((A.pl ℓ).aux_sym_344 (t • u)) ((A.pl ℓ).aux_sym_344 (t • u')) = t * dist u u' := by
  rw [(h.smul t).aux_sym_369 hI ℓ (h'.smul t), aux_sym_10020.dist_eq_of_nnreal_lem]

end aux_sym_9833
