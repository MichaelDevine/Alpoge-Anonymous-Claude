import Proofs.Measure.MeasureZmodPrime3
import Proofs.Measure.MeasurePrimeEventuallyDefs4
import Proofs.Measure.MeasureEventuallyFilterLe43
import Proofs.Measure.MeasureZmodEventuallyDefs

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5947
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs1721
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_18 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (k k' : ℕ), 1 ≤ k →
        k < k' →
    AuxNs6858 s ((p.1 : ℕ) ^ n) (s.aux_decl_53 n C₀ k') (s.aux_decl_53 n C₀ k) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.zmod_eventually_le_lem_11 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 18 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with
    s aux_sym_1480 ⟨_, _, base⟩ aux_sym_5952 p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.aux_sym_363 n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.aux_sym_363 n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have aux_sym_7684 : ∀ i, 1 ≤ i → s.aux_sym_363 n C₀ ≤ s.aux_decl_53 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.aux_le_lem_3922 _ _ _, s.aux_le_lem_3922 _ _ _, fun X hX => (aux_sym_1480 _ X (aux_sym_7684 k' (by omega)) hX).2 p,
    fun Y hY => (aux_sym_1480 _ Y (aux_sym_7684 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.aux_decl_53 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.aux_decl_53, Sc.aux_decl_53]
    push_cast
    have pow : (1 : ℝ) ≤ s.aux_sym_363 n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.aux_sym_363 n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.aux_sym_363 n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k * s.aux_sym_363 n C₀ := by gcongr
      _ ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity)
        (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end aux_sym_4249.aux_sym_1256.AuxNs5947
