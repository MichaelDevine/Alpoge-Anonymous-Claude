import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open IntermediateField

theorem tensor_liouville_eq_lem_678 : IsArtinGaloisEqPred1996 := by
  intro hc hL hR _ _ hS L Ω _ _ _ t hb a ha
  obtain ⟨N, -, haN, -⟩ := hL L Ω t hb CoreArithmeticNs172.IsWittSubspaceLePred2 {a}
  obtain ⟨h_mem_hyp_2336, π, hπ⟩ := hR L Ω t hb N
  have := h_mem_hyp_2336
  have h_step_hyp_30152 := hπ.2.2
  set a' : N.1 := ⟨a, haN a (Finset.mem_singleton_self a)⟩
  have ha' : a' ≠ 0 := fun h => ha (congrArg Subtype.val h)
  set ψ : Place L N.1 →₀ ℝ := (core_arithmetic_eq_lem_300 L a').mapRange (fun n : ℤ => (n : ℝ)) Int.cast_zero with hψ
  have h_eq_hyp_9734 : (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 a)) = fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N := by
    funext b
    rw [hψ, Finsupp.mapRange_apply, supp_eq_lem hc.val_fld_6160 ha', ← h_step_hyp_30152 b a']
  obtain ⟨h_step_hyp_62476, h_eq_hyp_8354⟩ := hS L Ω t hb N π hπ ψ
  rw [h_eq_hyp_9734]
  refine ⟨h_step_hyp_62476, ?_⟩
  rw [h_eq_hyp_8354]
  have hsum : ψ.sum (fun _ x => x) = ((core_arithmetic_eq_lem_300 L a').deg_ne_lem : ℝ) := by
    rw [hψ, Finsupp.sum_mapRange_index (fun _ => rfl), SchemesCurvesNs8.deg_ne_lem, Finsupp.sum, Finsupp.sum,
      Int.cast_sum]
  rw [hsum, hc.val_fld_6542 L N.1 a' ha']
  simp

end Arithmetic2.CoreArithmeticNs3662
