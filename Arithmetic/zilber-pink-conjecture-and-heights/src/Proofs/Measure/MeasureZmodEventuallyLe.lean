module
public import Proofs.Measure.MeasureZmodPrime61
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureEventuallyFilterLe30
public import Proofs.Measure.MeasureZmodEventuallyDefs8

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5947
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs1721
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : AuxNs6858 s m q q')
include h
end Box
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_65 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_14 7 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s aux_sym_5952 p
  exact_mod_cast (aux_sym_5952.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_lem_11 (n C₀ : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J,
    AuxNs149 ((p.1 : ℕ) ^ n) s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s) (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_log_le_lem_5,
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_22 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 (n * (C₀ + 1)) (aux_sym_5167.aux_sym_2357.aux_le_lem_7295 n C₀),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 1 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 80 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with
    s h_step_53267 ⟨ht, aux_sym_3877, h_step_17263⟩ aux_sym_2300 hn hl h80 aux_sym_5952 p
  have h_step_35628 : 0 < s.J := by linarith
  have h_step_17229 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have aux_sym_5854 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ ≤ (C₀ + 1) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left h_step_53267 (by positivity)
  have aux_sym_6188 : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by gcongr
      _ ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨h_step_17229.le, by unfold aux_sym_5167.aux_sym_2357.aux_sym_36; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, aux_sym_6188⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ (by linarith))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := aux_sym_2300 _ _ (by positivity) share (aux_sym_6188.trans (by linarith))
    rw [Sc.aux_sym_1530, pow_one, pow_one, ← le_div_iff₀' h_step_17229] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_18 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (p : aux_sym_4191 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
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
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end aux_sym_4249.aux_sym_1256.AuxNs5947
