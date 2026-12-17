module
public import Proofs.Measure.MeasurableMeasureLinIndep2
public import Proofs.Measure.MeasureIntegrableIntegralEq79
public import Proofs.Polynomial.PolyZmodPrime9
public import Proofs.Measure.MeasureZmodPrimeMem5
public import Proofs.Measure.MeasureIntegralZmod19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_4249.aux_sym_1256.AuxNs5099

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M)

theorem integral_nnreal_mem_of_zmod_lem (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, aux_sym_5666 p (d v)) (hc : ∀ v, aux_sym_5666 p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, aux_sym_5666 p γ → AuxNs11 B γ (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => (AuxNs5099.aux_sym_378 B (d v) v ⊞₂ AuxNs5099.V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, (2 * (∑ v ∈ N, ((d v μ : ℝ) / 2 + c v μ)) ^ 2 +
          ((μ.toNNReal * aux_sym_3839 N (fun v => d v μ / μ.toNNReal) : ℝ≥0) : ℝ) ^ 2 / 2) ∂B.m +
        aux_sym_2804 (aux_sym_312 p N y s) ^ 2 :=
  AuxNs4040.integral_of_zmod_nnreal_lem B N d c hd hc hy s

end aux_sym_9833.Cone
