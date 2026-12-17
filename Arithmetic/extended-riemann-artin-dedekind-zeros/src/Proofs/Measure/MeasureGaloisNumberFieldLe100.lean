module

public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.Measure.MeasureMatrixDet16

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs5298

theorem dist_sum_le_lem_4 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (u v : σ → X) (l : List σ) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun k => dist (u k) (v k)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_le_lem_145 {X σ : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (s : Finset σ) (u v : σ → X) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  exact dist_sum_le_lem_4 u v s.toList

theorem aux_lem_23340 {α β Γ Φ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Γ]
    [Fintype Φ] (Z : aux_sym_1797 → (α ⊕ β → Γ) × Φ) (aux_sym_5944 : AuxNs2909 Z) : AuxNs2909 fun o a => (Z o).1 (Sum.inl a) := by
  have h₁ := aux_sym_10207.AuxNs207.aux_lem_24513 aux_sym_10207.AuxNs207.aux_lem_22755 Z aux_sym_5944
  have h₂ := aux_sym_10207.AuxNs207.aux_lem_24513 (aux_sym_10207.AuxNs207.aux_lem_18682 (Equiv.sumArrowEquivProdArrow α β Γ)) _ h₁
  exact aux_sym_10207.AuxNs207.aux_lem_24513 aux_sym_10207.AuxNs207.aux_lem_22755 _ h₂

end AuxNs5298

end aux_sym_10207
