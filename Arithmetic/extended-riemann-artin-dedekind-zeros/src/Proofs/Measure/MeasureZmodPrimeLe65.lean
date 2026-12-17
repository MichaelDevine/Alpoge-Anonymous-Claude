module

public import Proofs.Measure.MeasureZmodPrime88
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.General.Nnreal45
import Proofs.Measure.MeasureZmodPrimeEq58

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dist_le_of_zmod_nnreal_lem_5 (hW : aux_sym_9833.auxDef_5356) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, aux_sym_9833.AuxNs5949 n (b α))
    {K : ℝ≥0} (h_step_44602 : ∀ α i, ∀ μ ∈ aux_decl_165 p, b α i μ ≤ K) {h : (aux_sym_1797 → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : distDef_23 δ (aux_sym_9833.Cone.aux_decl_413 S n b) h) (hl₂ : distDef_23 δ h fun E => K • aux_sym_9505 W E)
    (h₀ : ∀ E : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (h E)) ≤ δ)
    {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    dist (aux_sym_9833.Cone.aux_decl_413 S n b E) (h E) ^ 2 ≤
      K * (aux_sym_6129 (h E) (aux_sym_9505 W E) - aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n b E) (aux_sym_9505 W E)) +
        10 * δ * (K * aux_sym_2804 (aux_sym_9505 W E) + aux_sym_2804 (h E) + aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n b E) + δ) := by
  have hfix : aux_sym_34 E (h E) := fun g hg => by rw [hh g E hE, hg]
  have h_step_16022 : aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n b E) ^ 2 - δ * aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n b E) ≤
      aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n b E) (h E) :=
    le_of_nnreal_lem_94 (aux_sym_9833.Cone.aux_lem_11819 S hb) (aux_sym_9833.Cone.of_nnreal_lem_357 S hb fun α μ hμ => h_step_44602 α 0 μ hμ) hE.1
      (f := id) hE hfix ((aux_iff_lem_910.mp hl₁) E hE)
  have hUp := AuxNs172.le_of_zmod_nnreal_lem_40 S hW hb h_step_44602 hh hδ hl₁ hl₂ h₀ hE
  have h1 := aux_sym_6881 (aux_sym_9833.Cone.aux_decl_413 S n b E)
  have h2 := aux_sym_6881 (h E)
  have h3 := aux_sym_6881 (aux_sym_9505 W E)
  have hK : (0 : ℝ) ≤ K := K.2
  rw [aux_sym_10020.dist_lem]
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end aux_sym_10207.aux_sym_305
