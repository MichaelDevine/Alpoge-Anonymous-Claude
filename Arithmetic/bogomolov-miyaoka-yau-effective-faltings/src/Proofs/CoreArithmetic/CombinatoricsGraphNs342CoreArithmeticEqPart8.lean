import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_776 : IsPolynomialRingsEqPred1366 := by
  intro G K hF hR L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' j h1 h2 π hπ
  have hm := K.move L Ω F t hB X b S' M' hM' F j h1
  rw [show b.1.comap j.τ.toRingHom = b.1 from Valuation.ext h2] at hm
  obtain ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, e, he, matrix_eq_lem_2602⟩ := hF L Ω F t hB X b S M hM S' _ hm π fun i => Valuation.ext (hπ i)
  have r := hR L Ω F t hB X b S M hM S' _ hm e matrix_eq_lem_2602
  refine ⟨I, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, ?_⟩
  rw [← he]
  refine ⟨fun β => (r β).2.1, fun x β => (r β).1 x, fun β => Eq.trans ?_ (r β).2.2, e.bijective,
    fun β f hf => ((matrix_eq_lem_2602 β).2 f hf).1⟩
  exact congrArg (fun a => matrixLinearDef_900 (M'.v _ a)) (j.σ.apply_symm_apply _).symm

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
