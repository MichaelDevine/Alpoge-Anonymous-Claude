module

public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6675
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {c : FinsetStruct h.toExt} {p : aux_sym_360 L}

theorem aux_le_lem_9866 (S : AuxNs2966 h c p) (x y : h.W.M.F) : aux_sym_6129 x y ≤ aux_sym_6129 (S.aux_sym_27 x) (S.aux_sym_27 y) := by
  have hd := aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 S x y
  have h0 : 0 ≤ dist (S.aux_sym_27 x) (S.aux_sym_27 y) := dist_nonneg
  have hsq : dist (S.aux_sym_27 x) (S.aux_sym_27 y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h0 hd 2
  simp only [aux_sym_6129, aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 S x, aux_sym_10207.AuxNs2966.GaloisNumberFieldNs95.aux_lem_22442 S y]
  linarith

theorem aux_le_lem_660 (S : AuxNs2966 h c p) (u v : h.W.M.F) :
    aux_sym_2804 u ^ 2 + aux_sym_6129 u v ≤ aux_sym_6129 (S.aux_sym_27 (u ⊞₂ v)) (S.aux_sym_27 u) := by
  have h1 := aux_le_lem_9866 S (u ⊞₂ v) u
  rw [aux_sym_4249.aux_sym_10020.aux_sym_876 (u ⊞₂ v) u, aux_sym_4249.aux_sym_10020.AuxNs3948.aux_eq_lem_5545] at h1
  exact h1

end aux_sym_10207.AuxNs3964.AuxNs6675

end
