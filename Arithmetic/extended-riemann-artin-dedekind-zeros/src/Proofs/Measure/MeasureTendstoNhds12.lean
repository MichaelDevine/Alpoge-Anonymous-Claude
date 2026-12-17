module

public import Proofs.Matrix.MatrixIdealFilterEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace aux_sym_10207.AuxNs1824.MeasureTendstoNs2

open aux_sym_4249

theorem of_tendsto_nhds_lem_3 {T : aux_sym_223} {x : ℕ → T.toAuxStruct262.X} {x₀ : T.toAuxStruct262.X}
    (hx : Tendsto x atTop (𝓝 x₀)) {φ : ℝ} (hb : ∀ k, T.aux_sym_388 (x k).pt.1 φ) :
    T.aux_sym_388 x₀.pt.1 φ := by
  have hd : Tendsto (fun k => ENNReal.ofReal (dist (x k) x₀)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp hx)
  have hrel : ∀ k, T.rel (x k).pt.1 x₀.pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) ∧
      T.rel x₀.pt.1 (x k).pt.1 ≤ ENNReal.ofReal (dist (x k) x₀) := fun k =>
    ⟨(ENNReal.le_ofReal_iff_toReal_le (AuxStruct262.aux_ne_lem_71 (x k).pt x₀.pt) dist_nonneg).mpr
        (aux_sym_223.dist_le_lem_31 (x k) x₀),
      (ENNReal.le_ofReal_iff_toReal_le (AuxStruct262.aux_ne_lem_71 x₀.pt (x k).pt) dist_nonneg).mpr
        (by rw [dist_comm]; exact aux_sym_223.dist_le_lem_31 x₀ (x k))⟩
  constructor
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel (T.aux_sym_9569 φ T.o) x₀.pt.1
        ≤ T.rel (T.aux_sym_9569 φ T.o) (x k).pt.1 + T.rel (x k).pt.1 x₀.pt.1 :=
          AuxStruct318.aux_le_lem_7259 _ _ _ _
      _ = T.rel (x k).pt.1 x₀.pt.1 := by rw [T.aux_sym_7315 (hb k).1, zero_add]
      _ ≤ _ := (hrel k).1
  · apply T.strict
    refine le_antisymm (ge_of_tendsto' hd fun k => ?_) zero_le
    calc T.rel x₀.pt.1 (T.aux_sym_9569 (-φ) T.o)
        ≤ T.rel x₀.pt.1 (x k).pt.1 + T.rel (x k).pt.1 (T.aux_sym_9569 (-φ) T.o) :=
          AuxStruct318.aux_le_lem_7259 _ _ _ _
      _ = T.rel x₀.pt.1 (x k).pt.1 := by rw [T.aux_sym_7315 (hb k).2, add_zero]
      _ ≤ _ := (hrel k).2

end aux_sym_10207.AuxNs1824.MeasureTendstoNs2
