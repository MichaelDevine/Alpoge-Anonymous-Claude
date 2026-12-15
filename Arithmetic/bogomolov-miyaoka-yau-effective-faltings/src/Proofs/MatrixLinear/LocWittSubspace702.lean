import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

theorem wittSubspaceDef_702 : IsSchemesCurvesEqPred110 := by
  intro T h1 L Ω F _ _ _ _ _ _ t₀ hB X β hg s b hb w n e δ κ hw hκ ⟨n1, polynomial_rings_not_lem_24⟩
  have mkPlacedTensor := h1 L Ω F t₀ hB X β hg s b hb w hw
  refine ⟨fun j => ?_, fun q hq => ?_⟩
  · have m : κ • e j ∈ X.R w 0 := n1 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have := (polynomial_rings_not_lem_24 (Pi.single j κ)).2
    rw [show ∑ i, (Pi.single j κ : Fin n → Ω) i • e i = κ • e j by simp [Pi.single_apply], mkPlacedTensor _ m] at this
    refine ⟨m, NNReal.coe_le_coe.mp (this.trans (le_trans ?_ hκ))⟩
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.iSup_le (fun i => ?_) (NNReal.coe_nonneg _)) (Real.exp_pos _).le
    by_cases h : i = j <;> simp [h, matrix_linear_le_lem_4]
  · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (n1 ▸ hq.1)
    rw [Finset.smul_sum]
    refine sum_mem_lem_1400 _ _ fun i _ => smul_smul κ (a i) (e i) ▸ convex_measure_eq_of_zmod_lem_578 ?_ (submodule_mem_lem_82 ⟨i, rfl⟩)
    have := (le_ciSup (Finite.bddAbove_range fun i => matrix_linear_le_lem_4 β.1 (a i)) i).trans (polynomial_rings_not_lem_24 a).1
    rw [mkPlacedTensor _ hq.1] at this
    rw [map_mul, ← NNReal.coe_le_coe, NNReal.coe_mul]
    exact (mul_le_mul_of_nonneg_left (this.trans (mul_le_of_le_one_right (Real.exp_pos _).le
      (NNReal.coe_le_coe.mpr hq.2))) (NNReal.coe_nonneg _)).trans hκ

end Arithmetic2.Parshin.Loc
