module
public import Proofs.Measure.MeasureZmodPrimeEqZero5
public import Proofs.Polynomial.PolyZmodPrime9
public import Proofs.Topology.FilterContinuousDistMem2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs4040
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_4249.aux_sym_1256.AuxNs5099

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M)

theorem sum_mem_of_zmod_nnreal_lem_2 {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal)
    (N : Finset (OnePoint (ZMod p))) (ω β : OnePoint (ZMod p) → ℝ≥0) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, AuxNs11 B γ (y v)) (s : OnePoint (ZMod p)) :
    aux_sym_312 p N (fun v => (ω v • AuxNs5099.aux_sym_378 B γ v ⊞₂ β v • AuxNs5099.V B γ) ⊞₂ y v) s =
      (aux_sym_3839 N ω • aux_sym_9018 B γ (zmodNnrealFinsetDef_21 N ω s) ⊞₂ aux_sym_312 p N y s) ⊞₂
        (∑ v ∈ N, (ω v * (1 / 2) + β v)) • AuxNs5099.V B γ := by
  have hV : aux_sym_6440.aux_sym_9799 (V B γ) (V' B γ) := aux_lem_27520 B hγ
  have h_step_3829 : ∀ (a : ℝ≥0) u, aux_sym_10020.aux_sym_5591 (V B γ) (V' B γ) (a • aux_sym_9018 B γ u) := fun a u =>
    aux_lem_26832 (aux_lem_25996 B hγ hγ u).1 a
  have hA : ∀ v ∈ N, (ω v • AuxNs5099.aux_sym_378 B γ v ⊞₂ β v • AuxNs5099.V B γ) ⊞₂ y v =
      (ω v • aux_sym_9018 B γ v ⊞₂ y v) ⊞₂ (ω v * (1 / 2) + β v) • AuxNs5099.V B γ := by
    intro v aux_sym_6589
    rw [← (nnreal_eq_lem_35 B hγ v).1, aux_sym_7451, smul_smul, AuxNs3948.eq_of_nnreal_lem_413]
    exact eq_of_nnreal_lem_48 hV (h_step_3829 _ v) (AuxNs11.aux_lem_25996 hγ (hy v aux_sym_6589)) _
  rw [aux_eq_lem_16612 N s hA,
    sum_eq_of_zmod_nnreal_lem_2 hV (fun v aux_sym_6589 => aux_lem_29598 hV (h_step_3829 _ v) (AuxNs11.aux_lem_25996 hγ (hy v aux_sym_6589)))]
  congr 1
  unfold aux_sym_312
  have h := of_zmod_nnreal_lem_34 p (aux_sym_1852 B) (aux_sym_10049 (B := B) hγ hI) N
    (fun u => y (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) u)) (fun v aux_sym_6589 => by simpa using AuxNs11.aux_lem_32852 hγ (hy v aux_sym_6589)) ω
    (fun u => ω (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) u)) (fun v _ => by simp) s
  simpa using h

end aux_sym_9833.Cone.AuxNs4040
