module

public import Proofs.Measure.MeasurableMeasureIntegrable98
import Proofs.Measure.MeasureIntegrableIntegralMem8
import Proofs.Measure.MeasureIntegrablePrimeEq
import Proofs.Measure.MeasurableMeasureIntegrableLt7

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime]
theorem aux_eq_lem_1543 {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (e : ∀ l : ℝ≥0, 0 < l → (aux_sym_4209.const (p := p) l).measureIntegralDef_2 m =
      (aux_sym_4209.const (p := p) l).measureIntegralDef_2 m') : m = m' :=
  AuxNs3727.aux_eq_lem_1543 h h' e
theorem nnreal_of_measure_lem (m : Measure ℝ) [IsFiniteMeasure m] : {l : ℝ≥0 | ¬measureNnrealDef p m l}.Countable :=
  AuxNs3727.nnreal_of_measure_lem m
theorem tendsto_nhds_of_measure_lem_2 (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {l : ℝ≥0} (hl : measureNnrealDef p m l) (γ : aux_sym_4209 (p := p)) :
    Tendsto (fun ε : ℝ≥0 => (((aux_sym_4209.const l).add (γ.smul ε)).measureIntegralDef_2 m +
      ((aux_sym_4209.const l).aux_decl_180 (γ.smul ε)).measureIntegralDef_2 m -
      2 * (aux_sym_4209.const (p := p) l).measureIntegralDef_2 m) / ε) (𝓝[>] 0) (𝓝 0) :=
  AuxNs3727.tendsto_nhds_of_measure_lem_2 m h hl γ
theorem of_measure_integral_lem (m : Measure ℝ) [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (R : aux_sym_4209 (p := p) → aux_sym_4209 (p := p) → Prop)
    (congr : ∀ γ γ' δ δ', (∀ μ, γ.1 μ + δ'.1 μ = δ.1 μ + γ'.1 μ) → R γ γ' → R δ δ')
    (add : ∀ γ γ' δ δ', R γ γ' → R δ δ' → R (γ.add δ) (γ'.add δ'))
    (smul : ∀ c γ γ', R γ γ' → R (γ.smul c) (γ'.smul c)) (neg : ∀ γ γ', R γ γ' → R γ' γ)
    (pos : ∀ γ γ', R γ γ' → R (γ.aux_decl_180 γ') (.const 0))
    (lim : ∀ γ γ', (∀ ε > 0, ∃ δ δ', R δ δ' ∧
      ∫ μ, ((γ.1 μ - γ'.1 μ : ℝ) - (δ.1 μ - δ'.1 μ : ℝ)) ^ 2 ∂m < ε) → R γ γ')
    (one : R (.const 1) (.const 0))
    (star : ∀ l, 0 < l → R ((aux_sym_4209.const l).auxDef_13334.add (aux_sym_4209.const l).primeDef_69) (.const 0))
    (γ γ') : R γ γ' :=
  lim γ γ' fun _ hε => AuxNs3727.aux_sym_223.aux_lem_14106 ⟨add, smul, neg, pos, one, star⟩ h γ γ' hε
end aux_sym_4249.aux_sym_1256
