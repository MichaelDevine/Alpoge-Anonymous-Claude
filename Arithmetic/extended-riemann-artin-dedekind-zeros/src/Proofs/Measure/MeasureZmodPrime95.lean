module
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Measure.MeasureZmodPrime109
import Proofs.Measure.MeasurableMeasureIntegralEqZero6

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_1256 aux_sym_10020
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

private theorem of_nnreal_lem_400 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {c : ℝ≥0}
    (h : y.aux_decl_3 = gaussianReal 0 c) : AuxNs285 y := by
  have sq : aux_sym_2804 y ^ 2 = c := by
    rw [aux_sym_6440.integral_eq_lem_94, h, ← variance_fun_id_gaussianReal (μ := 0) (v := c),
      variance_eq_integral measurable_id'.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [AuxNs285, h, sq, Real.toNNReal_coe]

theorem finset_of_zmod_nnreal_lem_5 (D : AuxNs413 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → aux_sym_1797 → ZMod p} (hE : AuxNs2909 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0)
    (hγ : ∀ α, aux_sym_5666 p (γ α)) :
    AuxNs285 (aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α)) := by
  set y := aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α)
  have : IsProbabilityMeasure y.aux_decl_3 :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((aux_sym_6440.aux_eq_lem_8542 y).trans W.mass)⟩
  refine of_nnreal_lem_400 (eq_of_integrable_integral_lem_2 (c := ⟨∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2,
    by positivity⟩) (MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq
    aestronglyMeasurable_id).2 (by simpa using (D.aux_sym_11003 hp hE γ hγ 1).1))) fun f f' L h => ?_)
  exact integral_sum_lem_3 D hγ hE hp h

end aux_sym_4249.AuxNs4096
