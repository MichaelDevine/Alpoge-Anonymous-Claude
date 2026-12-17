module
public import Proofs.Measure.MeasurableMeasureGalois19
public import Proofs.Measure.MeasurableMeasureIntegral110
public import Proofs.Measure.MeasurableMeasureZmod62
public import Proofs.Measure.MeasureZmodPrime177

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_zmod_lem_143 {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : aux_sym_1797 → 𝓞 L} (h : w.AuxNs4512 P n τ E V) :
    w.AuxNs1163 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨aux_sym_9833.aux_lem_29076 h.1, fun _ => h.2⟩

theorem of_zmod_lem_251 {w : AuxNs1686 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E E' : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V V' : aux_sym_1797 → 𝓞 L} (h : w.AuxNs4512 P n τ E V) (h' : w.AuxNs4512 P n τ E' V')
    (hp : AuxNs2909 (aux_sym_352 E E')) :
    w.AuxNs1163 P n τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨aux_sym_9833.aux_lem_21705 hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem AuxNs1686.log_sqrt_le_of_measurable_lem (w : AuxNs1686 L) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (h_step_23577 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : aux_sym_1797 → ZMod (P : ℕ)} (he : AuxNs2909 e) :
    aux_sym_2804 (w.aux_sym_345.aux_sym_2265 P γ e) ≤ Real.sqrt (Real.log P) :=
  aux_sym_9833.AuxNs1686.log_sqrt_le_of_measurable_lem w.aux_sym_345 P h_step_23577 hγ he

end aux_sym_9833.Field.AuxNs305
