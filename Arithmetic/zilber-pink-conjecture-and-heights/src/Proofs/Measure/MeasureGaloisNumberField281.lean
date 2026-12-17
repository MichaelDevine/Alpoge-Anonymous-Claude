module
public import Proofs.Measure.MeasureGaloisNumberFieldLe356
import Proofs.Prime.PrimeLogNnrealEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem AuxNs1686.AuxNs3528.aux_decl_133 {w : AuxNs1686 L} {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} (ht : w.AuxNs5212 ω S n a V) {B e : ℝ}
    (he : e ≤ 3 / 2) (h : w.AuxNs3528 ω S n a V B e) {ν : ℝ} (hν : 1 ≤ ν) (h_step_27843 : ν ≤ S ^ 2)
    (h_step_14260 : ∀ P ∈ ω.S, ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun o α => E α o) →
      aux_sym_2804 (w.aux_sym_345.aux_decl_413 P n (a P) E) ≤ ν) :
    w.AuxNs524 ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, aux_sym_706, hfe, hf⟩ := h
  have ht' := ht
  unfold AuxNs1686.AuxNs5212 at ht'
  classical
  let E : (P : Nat.Primes) → σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then ((ht'.2.2 P hP).2.2.2).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.AuxNs1163 P n (aux_sym_358 S) (E P) V := by
    intro P hP
    have h_step_11403 : E P = ((ht'.2.2 P hP).2.2.2).choose := dif_pos hP
    rw [h_step_11403]
    exact ((ht'.2.2 P hP).2.2.2).choose_spec
  have h_step_13495 : 0 ≤ aux_sym_358 S := by unfold aux_sym_358; positivity
  have aux_sym_4384 : ∀ P ∈ ω.S, w.AuxNs1163 P n (4 * aux_sym_358 S) (E P) V := by
    intro P hP
    obtain ⟨hu, hpr⟩ := hE P hP
    exact And.intro hu fun α => (hpr α).trans (by linarith)
  have hR : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine w.log_sqrt_of_zmod_lem hreg ht hy hR hν h_step_27843 h_step_14260 E aux_sym_4384 aux_sym_706 he hfe ?_
  have hQ : ∀ P ∈ ω.S, dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) ≤ f P + S⁻¹ ^ 2 := by
    intro P hP
    have h1 := hf P hP (E P) (hE P hP)
    have h2 : 0 ≤ S⁻¹ ^ 2 := by positivity
    linarith
  exact AuxNs26.AuxNs6603.mono _ (AuxNs26.aux_lem_2689 _ hQ) (pow_nonneg (inv_nonneg.mpr hS0) 9)
    fun _ _ hP => hP

end aux_sym_9833.Field.AuxNs305
