module
public import Proofs.Measure.MeasureZmodPrime90
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureEventuallyFilterLe30
public import Proofs.Measure.MeasureZmodPrimeLe34

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4126
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_11 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ 1 / 100 ∧ (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [aux_sym_5167.aux_sym_2357.aux_lem_1510 10 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s ht hl
  have h₀ : 0 ≤ (aux_sym_5167.aux_sym_2357.aux_sym_36 s) := sq_nonneg _
  have h₁ : (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ 1 / 100 :=
    calc (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(aux_sym_5122 h₀ (by linarith)).trans h₁, ?_⟩
  rw [aux_sym_11024, Real.coe_toNNReal _ (by unfold aux_sym_231; positivity), aux_sym_231]
  nlinarith
theorem _root_.aux_sym_5167.aux_sym_2357.zmod_eventually_lem_3 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J,
    AuxNs96 (auxDef_10778 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.aux_sym_3125 C₀)) s.J⁻¹ := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_14 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s aux_sym_5952 p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (aux_le_lem_9914 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.aux_sym_3125 C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.aux_sym_3125 C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.aux_sym_3125 C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.aux_sym_3125 C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.aux_sym_3125 C₀ + 1 : ℕ) / (2 * s.J) + (s.aux_sym_3125 C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast finset_card_le_of_prime_lem _ _ _ c) card
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_log_le_lem_4 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k' ≤ k,
    100 * Real.log (s.aux_decl_53 n C₀ k') ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 3 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 (100 * (k * ((n + 4) * C₀ + 21) + 2)) (aux_sym_5167.aux_sym_2357.aux_le_lem_7121 n C₀ hm),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 aux_sym_5952 k' hk
  have base : (1 : ℝ) ≤ s.aux_sym_363 n C₀ := (one_le_pow₀ aux_sym_5952).trans (Nat.le_ceil _)
  have aux_sym_5406 : (1 : ℝ) ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k := one_le_pow₀ base
  have aux_sym_3425 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.aux_decl_53 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) :=
    calc Real.log (s.aux_decl_53 n C₀ k') ≤ Real.log (3 * (s.aux_sym_363 n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.aux_decl_53]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.AuxNs4597 n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.AuxNs4597]
      _ ≤ 2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) + k * (((n + 4) * C₀ + 21) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by linarith
    _ ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by gcongr
    _ ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_log_le_lem_2 (n C₀ : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_log_le_lem_5,
    aux_sym_5167.aux_sym_2357.aux_lem_28924 (n * (C₀ + 1)) 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_7295 n C₀) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13] with s h_step_53267 hl ⟨ht, _, aux_sym_5952⟩ p
  have h_step_18401 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ ≤ (C₀ + 1) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left h_step_53267 (by positivity)
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by gcongr
    _ ≤ s.J := by linarith
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_34 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ k,
    ((s.aux_sym_3125 C₀ + 1 : ℕ) * (s.aux_decl_53 n C₀ k : ℝ)) / s.aux_decl_53 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s ⟨_, _, hb⟩ aux_sym_5952 k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ aux_sym_5952
  have base : (1 : ℝ) ≤ s.aux_sym_363 n C₀ := (one_le_pow₀ aux_sym_5952).trans (Nat.le_ceil _)
  have aux_sym_5406 : (1 : ℝ) ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.aux_sym_3125 C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.aux_sym_3125 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have aux_sym_7269 : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.aux_sym_363 n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.aux_decl_53, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.aux_sym_363 n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.aux_sym_363 n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k * s.aux_sym_363 n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_8 : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, (s.aux_sym_5344 16 : ℝ) = s.aux_sym_1530 16 ∧ s.aux_sym_1530 16 * s.lam ^ 4 ≤ 1 ∧ s.aux_sym_1530 16 ≤ 1 ∧ s.aux_sym_1530 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.aux_sym_1530 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.aux_sym_1530 16 ≤ 1 / 2 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_19 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_51 80 60 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 324 4 11 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_50 2 0 16 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s hl aux_sym_5952 h₁ h₂
  have pos : 0 < s.lam := by linarith
  have h_step_1645 : 0 < s.J := lt_of_lt_of_le (by positivity) aux_sym_5952
  have h_step_35773 : ∀ c, 0 < s.aux_sym_1530 c := fun c => by unfold Sc.aux_sym_1530; positivity
  have ti₁ : ∀ c, s.aux_sym_1530 c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.aux_sym_1530 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (h_step_35773 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.aux_sym_1530, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (h_step_35773 16).le]
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_53 (a : ℕ)
    (h_step_10728 : 2 * a + 3 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, 3 + 20 * √(2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 * s.lam + 1) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a * s.lam := by
  filter_upwards [aux_sym_5167.aux_sym_2357.aux_lem_28924 (43 ^ 2) (2 * (a + 1)) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13] with s h ⟨ht, hl, _⟩
  clear h_step_10728
  have root : 43 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) * √s.lam) ^ 2 = (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 * s.lam + 1) ≤ 2 * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [aux_sym_5167.aux_sym_2357.aux_sym_5656, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ a * (43 * ((aux_sym_5167.aux_sym_2357.aux_decl_268 s) * √s.lam)) := by gcongr; linarith
    _ = 43 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end aux_sym_4249.aux_sym_1256.AuxNs4126
