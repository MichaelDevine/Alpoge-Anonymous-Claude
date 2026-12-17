module
public import Proofs.Measure.MeasureZmodPrime136
public import Proofs.Measure.MeasurePrimeEventuallyDefs
public import Proofs.Measure.MeasureZmodEventuallyDefs10

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs423
variable [aux_sym_5167.aux_sym_57.AuxNs34]
open aux_sym_10020
theorem _root_.aux_sym_5167.aux_sym_57.eventually_lem_20 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, AuxNs6177 s := by
  filter_upwards [aux_sym_5167.aux_sym_57.aux_lem_1510 100 (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_57.aux_lem_28924 100 2 (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_57.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_57.eventually_lem_13] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace AuxNs6177
variable {s : Sc} (h : AuxNs6177 s)
include h
end AuxNs6177
theorem _root_.aux_sym_5167.aux_sym_57.eventually_log_le_lem_9 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [aux_sym_5167.aux_sym_57.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_57.aux_sym_5701 (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, ∀ k ≤ m,
    400 * Real.log (s.aux_sym_363 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [aux_sym_5167.aux_sym_57.eventually_le_lem_39 n h,
    aux_sym_5167.aux_sym_57.aux_lem_1510 (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (aux_sym_5167.aux_sym_57.aux_le_lem_2419 n C₀ hm),
    aux_sym_5167.aux_sym_57.aux_lem_1510 1 (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.aux_sym_363 n C₀ := by
    have := Real.log_le_self (x := s.aux_sym_363 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.AuxNs4597 at this
    linarith
  have aux_sym_5406 : (1 : ℝ) ≤ s.aux_sym_363 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.aux_sym_363 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.aux_sym_363 n C₀ ^ (m + 1) :=
    calc ((s.aux_sym_363 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.aux_sym_363 n C₀ * s.aux_sym_363 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.aux_sym_363 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.aux_sym_363 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.AuxNs4597 n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.AuxNs4597
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem _root_.aux_sym_5167.aux_sym_57.eventually_le_lem_3 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [aux_sym_5167.aux_sym_57.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_57.aux_decl_282, 1 ≤ s.aux_sym_363 n C₀ := by
  filter_upwards [aux_sym_5167.aux_sym_57.eventually_le_lem_39 n h,
    aux_sym_5167.aux_sym_57.aux_lem_1510 1 (aux_sym_5167.aux_sym_57.aux_le_lem_720 (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.AuxNs4597, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end aux_sym_4249.aux_sym_1256.AuxNs423
