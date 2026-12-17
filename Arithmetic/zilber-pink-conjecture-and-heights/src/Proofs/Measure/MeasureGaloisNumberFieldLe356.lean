module
public import Proofs.Measure.MeasureGaloisNumberField375
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureIntegrableIntegralEq77
import Proofs.Measure.MeasureDistExpLe5
import Proofs.Measure.MeasureGaloisNumberFieldEq148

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

theorem AuxNs1686.le_of_zmod_nnreal_lem_38 (w : AuxNs1686 L) {ω : AuxNs26} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} (ht : w.AuxNs5212 ω S n a V) {P : Nat.Primes}
    (hP : P ∈ ω.S) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    aux_sym_2804 (w.aux_sym_345.aux_decl_413 P n (a P) E) ≤ S ^ 2 := by
  obtain ⟨-, hcard, htP⟩ := ht
  obtain ⟨hst, hb, hnl, -⟩ := htP P hP
  have hS0 : 0 ≤ S := le_trans (Nat.cast_nonneg _) hcard
  have h := w.aux_sym_345.log_card_le_of_nnreal_lem_3 P (ω.aux_sym_9979 P hP) hst (ϱ := S.toNNReal)
    (fun α μ _ => by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0]; exact hb α 0 μ) hE
  rw [Real.coe_toNNReal _ hS0] at h
  have aux_sym_5417 : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have aux_sym_8200 : (Fintype.card σ : ℝ) * n * Real.log P ≤ S * S := by
    rw [mul_assoc]; exact mul_le_mul hcard hnl aux_sym_5417 hS0
  have hsq : Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ S := by
    calc Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) ≤ Real.sqrt (S * S) := Real.sqrt_le_sqrt aux_sym_8200
      _ = S := Real.sqrt_mul_self hS0
  calc aux_sym_2804 (w.aux_sym_345.aux_decl_413 P n (a P) E) ≤ S * Real.sqrt ((Fintype.card σ : ℝ) * n * Real.log P) := h
    _ ≤ S * S := mul_le_mul_of_nonneg_left hsq hS0
    _ = S ^ 2 := by ring

theorem AuxNs1686.log_sqrt_of_zmod_lem (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} (ht : w.AuxNs5212 ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) {ν : ℝ} (hν : 1 ≤ ν) (h_step_27843 : ν ≤ S ^ 2)
    (h_step_14260 : ∀ P ∈ ω.S, ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), (AuxNs2909 fun o α => E α o) →
      aux_sym_2804 (w.aux_sym_345.aux_decl_413 P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.AuxNs1163 P n (4 * aux_sym_358 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ 3 / 2) (aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P => dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.AuxNs524 ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + 2) B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_step_46688 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hc := w.log_sqrt_of_zmod_lem_3 hreg ht hy hν h_step_27843 h_step_14260 E hE hg (by linarith) aux_sym_1561 h_step_18966
  obtain ⟨y', f, hy', aux_sym_706, hsum, hd⟩ := hc
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) aux_sym_1561
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, aux_sym_706, hsum, hd⟩
  have : e * (1 + 1 / S) ≤ 3 / 2 * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by norm_num)
  linarith

theorem AuxNs1686.of_zmod_dist_lem_12 (w : AuxNs1686 L) {ω : AuxNs26} {S G : ℝ} (hreg : w.AuxNs6363 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → 𝓞 L} (ht : w.AuxNs5212 ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) (hR : R ≤ S ^ 7)
    (E : (P : Nat.Primes) → σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.AuxNs1163 P n (4 * aux_sym_358 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (aux_sym_1561 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_step_18966 : ω.AuxNs6603 (S⁻¹ ^ 9) fun P => dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.AuxNs3528 ω S n a V B (e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : 0 < S := by linarith
  have h_step_46688 : 1 / S ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hS
  have hν : (1 : ℝ) ≤ S ^ 2 := by nlinarith
  have hc := w.log_sqrt_of_zmod_lem_3 hreg ht hy hν le_rfl (fun P hP E' h_step_42058 => w.le_of_zmod_nnreal_lem_38 ht hP h_step_42058) E hE hg he
    aux_sym_1561 h_step_18966
  obtain ⟨y', f, hy', aux_sym_706, hsum, hd⟩ := hc
  refine ⟨y', f, ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht⟩, aux_sym_706, hsum, hd⟩
  have hA := log_sqrt_le_lem_72 hS hν le_rfl
  have : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) := mul_le_mul he (by linarith) (by positivity) (by linarith)
  nlinarith

end aux_sym_9833.Field.AuxNs305
