import Proofs.Measure.MeasureMvpolyComplex12

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} {n : ℕ} {U : aux_sym_2191 X n} {F G : X → ℝ≥0∞}

theorem aux_sym_10235 (h : EqOn F G U.Ω) : U.aux_sym_127 F = U.aux_sym_127 G :=
  lintegral_congr fun _ => tsum_congr fun x => h x.2.1

theorem eq_of_measure_lem_14 {N : Set X} (hN : volume (U.p '' N) = 0) (h : EqOn F G (U.Ω \ N)) :
    U.aux_sym_127 F = U.aux_sym_127 G := by
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  exact tsum_congr fun x => h ⟨x.2.1, fun hx => hξ ⟨x, hx, x.2.2⟩⟩

theorem integral_eq_of_measurable_lem_4 {S : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (hF : ∀ x ∈ U.Ω, x ∉ σ '' S → F x = 0) :
    U.aux_sym_127 F = ∫⁻ ξ in S, F (σ ξ) := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ, tsum_eq_single (⟨σ ξ, hσ ξ hξ⟩ : U.aux_sym_124 ξ)]
    rintro ⟨x, hx, hp⟩ aux_sym_8036
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact aux_sym_8036 rfl
  · rw [indicator_of_notMem hξ]
    refine ENNReal.tsum_eq_zero.2 ?_
    rintro ⟨x, hx, hp⟩
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact hξ hζ

theorem integral_le_of_measurable_ennreal_lem {S : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (F : X → ℝ≥0∞) : ∫⁻ ξ in S, F (σ ξ) ≤ U.aux_sym_127 F := by
  rw [← lintegral_indicator hS]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ]
    exact ENNReal.le_tsum (f := fun x : U.aux_sym_124 ξ => F x) ⟨σ ξ, hσ ξ hξ⟩
  · simp [indicator_of_notMem hξ]

end aux_sym_5167.aux_sym_7962.AuxNs362
