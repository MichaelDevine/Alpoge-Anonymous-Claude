module
public import Proofs.Measure.MeasureLogSqrtEq3
public import Proofs.Measure.MeasureZmodNnreal35

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs423
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem of_log_nnreal_lem_13 {ω : AuxNs26} {S l : ℝ} (hS : 1 ≤ S) (h_step_660 : ∀ P ∈ ω.S, Real.log P ≤ S) {e : ℝ → ℝ≥0}
    (he : AuxNs3714 l e) :
    AuxNs2219 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => aux_sym_8013 fun μ => e (μ / l)) := by
  obtain ⟨hm, h1, -, -⟩ := he
  refine ⟨fun P _ => ⟨fun _ => ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm1 => ?_⟩, fun _ m μ => ?_⟩, ?_⟩
  · unfold aux_sym_8013
    dsimp only
    split_ifs
    · exact hm.comp (measurable_id.div_const l)
    · exact measurable_const
  · unfold aux_sym_8013
    dsimp only
    split_ifs
    · exact h1 _
    · exact zero_le_one
  · unfold aux_sym_8013
    simp
  · unfold aux_sym_8013
    dsimp only
    rw [if_neg (by omega)]
  · unfold aux_sym_8013
    dsimp only
    split_ifs
    · exact le_trans (by exact_mod_cast h1 _) hS
    · simp only [Pi.zero_apply, NNReal.coe_zero]; linarith
  · exact ⟨by simpa using hS, fun P hP => by simpa using h_step_660 P hP⟩

theorem of_log_lem_14 {w : AuxNs1686} {ω : AuxNs26} {S G l : ℝ} (hreg : AuxNs6363 ω S G)
    (h_step_660 : ∀ P ∈ ω.S, Real.log P ≤ S) : nnrealDef_186 w ω S G l := by
  intro e q q' _ _ B err he hq hq' h_step_55426 hB h_step_1806 h
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have h' := AuxNs1686.AuxNs346.aux_sym_50 hreg (of_log_nnreal_lem_13 hS1 h_step_660 he) (by simp; linarith [hreg.1]) hq hq' (fun _ => h_step_55426) hB h_step_1806 h
  refine of_nnreal_lem_234 w h' ?_ le_rfl
  have : S ^ 30 ≤ S ^ 45 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith

end AuxNs423
end aux_sym_9833
