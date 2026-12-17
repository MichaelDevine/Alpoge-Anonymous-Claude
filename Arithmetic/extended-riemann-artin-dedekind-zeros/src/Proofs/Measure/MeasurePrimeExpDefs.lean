module

public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureZmodDistDefs3
public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasurableMeasureZmod34

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

structure AuxNs5511 (c : ℕ) (sc : AuxStruct286) (g : aux_sym_6503) {Pl h_step_43816 σ : Type} [Fintype σ] (e : aux_sym_6449 Pl h_step_43816 σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) (H : ℝ) : Prop where
  prime : q₀.Prime
  aux_sym_8688 : (q₀ : ℝ) ≤ sc.T
  aux_sym_6851 : l + L ≤ g.K
  aux_sym_8665 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)
  depth : m ≤ sc.n
  aux_sym_3831 : ∀ α, AuxNs5949 m (st α)
  le_one : ∀ α j μ, st α j μ ≤ 1
  tiles : ∀ α, g.AuxNs4445 (st α)
  supp : ∀ α j μ, st α j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.aux_sym_2084 i
  aux_sym_3472 : nnrealDef_121 e st
  aux_sym_3267 : ∀ α, (q₀ : ℝ) ^ m * sc.T ^ c ≤ N α
  fld_374 : ∀ α, (N α : ℝ) * sc.T ^ c ≤ Q α
  fld_981 : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Q α
  log_fld_21 : ∀ α, Real.log (Q α) ≤ sc.T / 100
  fld_2502 : auxDef_2464 e Q (H * (g.β * sc.T) ^ c) 1
  aux_sym_6723 : 1 ≤ H
  log_fld_53 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)
  card_le : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)

end aux_sym_10207.AuxNs124
