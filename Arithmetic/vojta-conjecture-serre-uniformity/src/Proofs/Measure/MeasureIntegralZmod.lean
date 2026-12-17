module
public import Proofs.Measure.MeasureSubmoduleZmod
public import Proofs.Measure.MeasureZmodPrime33
import Proofs.Measure.MeasurableMeasureIntegralEqZero

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_1256 aux_sym_10020
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense]

private theorem of_nnreal_lem_400 {L : Type} [aux_sym_7861 L] {y : aux_sym_6440 L} {c : ℝ≥0} (h : y.aux_decl_3 = gaussianReal 0 c) :
    AuxNs285 y := by
  have var : ∫ a, a ^ 2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [AuxNs285, aux_sym_6440.integral_eq_lem_94, h, var, Real.toNNReal_coe]

theorem finset_of_zmod_nnreal_lem_5 (D : AuxNs413 W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → aux_sym_1797 → ZMod p}
    (hE : AuxNs2909 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, aux_sym_5666 p (γ α)) :
    AuxNs285 (aux_sym_4518 Finset.univ fun α => D.aux_sym_2265 (γ α) (E α)) := by
  have aux_sym_10912 : IsProbabilityMeasure (D.aux_sym_2836 γ E).aux_decl_3 :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((aux_sym_6440.aux_eq_lem_8542 _).trans W.mass)⟩
  exact of_nnreal_lem_400 (y := D.aux_sym_2836 γ E) (eq_of_integrable_integral_lem_2
    (c := ⟨∑ α, aux_sym_2804 (D.aux_sym_2265 (γ α) (E α)) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((aux_sym_6440.aux_lem_10232 _).integrable one_le_two) fun _ _ _ h => integral_sum_lem_3 D hγ hE hp h)

end aux_sym_4249.AuxNs4096
