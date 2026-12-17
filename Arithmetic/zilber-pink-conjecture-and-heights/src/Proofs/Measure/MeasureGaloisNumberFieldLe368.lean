module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureZmodPrimeEq81
import Proofs.Measure.MeasureZmodPrime169

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Core
variable {P : Nat.Primes} [Fact (P : ℕ).Prime] {W : zmodPrimeDef_17 (P : ℕ)} [W.IsDense] {D : AuxNs413 W}
  (aux_sym_9860 : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ}

theorem dist_log_le_of_zmod_lem_11 (w : AuxNs1686 L) {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α)) {ϱ : ℝ≥0}
    (h_step_2350 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : σ → aux_sym_1797 → 𝓞 L}
    (hV : ∀ α, Loc (V α)) {τ' : ℝ} (h_step_13602 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : w.AuxNs1163 P n τ' E V) :
    dist (Cone.aux_decl_413 aux_sym_9860 n A fun o α => E α o) (aux_decl_921 (fun o α => V α o) (Cone.aux_decl_413 aux_sym_9860 n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * aux_sym_406 (2 * τ') (n * Real.log ((P : ℕ) : ℝ)) :=
  dist_log_le_of_zmod_lem_9 aux_sym_9860 hA h_step_2350 hE.1 (Loc.aux_decl_151 hV) (f := fun α z => w.aux_sym_3555 P n (z α)) h_step_13602 hτ₁ fun α => hE.2 α

end Core

theorem log_le_lem_754 (w : AuxNs1686 L) {S G : ℝ} (hS : 100 ≤ S) (hc : w.aux_sym_9065 ≤ S) (hG : 1 ≤ G)
    (aux_sym_5417 : Real.log G ≤ S) {N : ℕ} (hN : (N : ℝ) ≤ 2 * S ^ 20) :
    400 * w.aux_sym_9065 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 :=
  by
  have hS0 : 0 < S := by linarith
  have h_step_17229 : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have aux_sym_7560 : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  have hX : 0 ≤ (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) := by positivity
  calc 400 * w.aux_sym_9065 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      = 400 * w.aux_sym_9065 * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) := by ring
    _ ≤ 400 * S * ((N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) hX
    _ ≤ 400 * S * ((2 * S ^ 20) * (2 * S ^ 3) * (2 * S)) := by gcongr
    _ = 3200 * S ^ 25 := by ring
    _ ≤ S ^ 5 * S ^ 25 := by
        gcongr
        calc (3200 : ℝ) ≤ 100 ^ 5 := by norm_num
          _ ≤ S ^ 5 := by gcongr
    _ = S ^ 30 := by ring

end aux_sym_9833.Field.AuxNs305
