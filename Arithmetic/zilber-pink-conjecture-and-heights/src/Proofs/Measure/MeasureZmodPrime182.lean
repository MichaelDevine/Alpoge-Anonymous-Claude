module
public import Proofs.Measure.MeasureIntegrableIntegral115
public import Proofs.Measure.MeasureZmodPrime185

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : aux_sym_1797 → σ → ZMod (p ^ n)}

theorem aux_lem_9183 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (θ : ℝ≥0) {E E' : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E E')) :
    aux_sym_1256.aux_sym_23 W θ (zmodPrimeNnrealDef_6 S n a E ⊞₂ zmodPrimeNnrealDef_6 S n c E') =
      zmodPrimeNnrealDef_6 S n (fun i μ => a i μ - θ) E ⊞₂ zmodPrimeNnrealDef_6 S n (fun i μ => c i μ - θ) E' := by
  cases n with
  | zero =>
    simp only [AuxNs1555.eq_zero_of_zmod_nnreal_lem_10, aux_sym_4274]
    exact AuxNs1555.eq_zero_of_nnreal_lem_22 S θ
  | succ j => exact AuxNs1555.of_zmod_nnreal_lem_8 S ha hc θ hE

end aux_sym_9833.Cone
