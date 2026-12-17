module

public import Proofs.Measure.MeasurableMeasureMatrix8
public import Proofs.Measure.MeasurePolyZmodLe2

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1219

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs1905 aux_sym_10207.Filter aux_sym_10207.Filter.AuxNs857

def auxDef_9977 (p : ℕ) [Fact p.Prime] (f g : (ZMod p)[X]) (e : Fin 3 → ℕ) (t : AuxNs269) : Prop :=
  IsCoprime f g ∧ 1 ≤ aux_sym_6382 f g ∧
    (∀ v, e v ≠ 0 → aux_decl_216 f g (aux_sym_138 p (AuxNs269.aux_sym_205 p (aux_sym_115 v))) = aux_sym_138 p (AuxNs269.aux_sym_205 p (aux_sym_115 v)) ∧
      e v ≤ zmodDef_205 f g (aux_sym_138 p (AuxNs269.aux_sym_205 p (aux_sym_115 v)))) ∧
    aux_sym_138 (K := aux_sym_7932 p) p (t.aux_sym_205 p) = aux_decl_216 f g (aux_sym_138 p (AuxNs269.aux_sym_205 p (some 0)))

def nnrealIndicatorDef_6 (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => min a ((k : ℝ) * μ).toNNReal

def nnrealIndicatorDef_10 (a : ℝ≥0) (k : ℕ) (𝒥 : Set ℝ) : ℝ → ℝ≥0 :=
  𝒥.indicator fun μ => a - ((k : ℝ) * μ).toNNReal

end aux_sym_10207.Filter.AuxNs1219
