module
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasurePrimeEventuallyLe2
public import Proofs.Measure.MeasureZmodEventuallyDefs9

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1721
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
structure _root_.aux_sym_5167.aux_sym_2357.aux_sym_25 (s : Sc) (n C₀ p : ℕ) : Prop where
  aux_sym_1946 : 10 ≤ s.J
  fld_360 : 2 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)
  aux_sym_9024 : (n : ℝ) + 1 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s)
  aux_sym_6560 : (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ≤ s.lam
  sq_le : (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 ≤ s.J
  aux_sym_420 : 16 * s.lam ^ 2 * aux_sym_10288 s ≤ 1
  log_fld_35 : ∀ k ≤ 2 * n + 51, Real.log (s.aux_decl_53 n C₀ k) ≤ s.J
  log_fld_18 : Real.log (p ^ n : ℕ) ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2
  ratio : ∀ k, 2 * (s.aux_decl_53 n C₀ k : ℝ) * s.J ^ 5 ≤ s.aux_decl_53 n C₀ (k + 1)
  aux_sym_3613 : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.aux_decl_53 n C₀ (k + 1)
  fld_898 : 1 ≤ p
theorem _root_.aux_sym_5167.aux_sym_2357.aux_lem_10138 (c : ℕ)
    (h_step_16647 : 4 * c + 1 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, s.lam ^ c * aux_sym_10288 s ≤ s.aux_sym_1530 c := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_22 c (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s h h0
  clear h_step_16647
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_lem_21 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, aux_sym_5167.aux_sym_2357.aux_sym_25 s n C₀ p.1 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_le_lem_14 10 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_lem_13,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 (n + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_10615 n),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 1 2 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_lem_10138 3 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_19 16 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (by omega : 1 ≤ C₀),
    aux_sym_5167.aux_sym_2357.aux_lem_28924 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_2057 n C₀) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.aux_lem_1510 ((n + 4) * C₀ + 21) (aux_sym_5167.aux_sym_2357.aux_le_lem_9426 n C₀)]
    with s aux_sym_5952 ⟨ht, aux_sym_3877, h_step_17263⟩ hn hsq hκ h_step_17156 ⟨_, h_step_54901, hbase⟩ aux_sym_5417 hc p
  set b : ℝ := (s.aux_sym_363 n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have h_step_39318 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    h_step_39318.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have aux_sym_2965 : ∀ k, (s.aux_decl_53 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.aux_decl_53, hb]
  have h_step_2843 : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨aux_sym_5952, ht, hn, aux_sym_3877, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.aux_sym_1530 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * aux_sym_10288 s ≤ s.lam * s.lam ^ 2 * aux_sym_10288 s := by gcongr; exact aux_le_lem_2907 s
      _ = s.lam ^ 3 * aux_sym_10288 s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.aux_decl_53 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [aux_sym_2965]; positivity) (by rw [aux_sym_2965, pow_succ]; nlinarith [h_step_2843 k])
      _ = (k + 1) * s.AuxNs4597 n C₀ := by rw [Real.log_pow, Sc.AuxNs4597]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.AuxNs4597 n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ 2 := by nlinarith
  · rw [aux_sym_2965, aux_sym_2965, pow_succ b]
    nlinarith [h_step_2843 k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (h_step_2843 k))]
  · rw [aux_sym_2965, pow_succ b]
    nlinarith [h_step_2843 k]
namespace aux_sym_25
variable {s : Sc} {n C₀ p : ℕ} (h : aux_sym_5167.aux_sym_2357.aux_sym_25 s n C₀ p)
include h
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_le_lem_2037 : 2 ≤ s.J := by linarith [h.aux_sym_1946]
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_sym_9855 : 0 < s.lam := by linarith [h.fld_360, h.aux_sym_6560]
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_eq_lem_372 : (s.aux_sym_9989 : ℝ) = s.lam := Real.coe_toNNReal _ h.aux_sym_9855.le
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_lem_23256 : 0 ≤ (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ∧ (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ 1 := by
  have ht : 2 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := h.fld_360
  exact ⟨by unfold aux_sym_5167.aux_sym_2357.aux_sym_36; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_le_lem_9615 : s.lam ≤ aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam ∧ (aux_sym_11024 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.aux_lem_23256
  have := h.aux_sym_9855
  rw [aux_sym_11024, Real.coe_toNNReal _ (by unfold aux_sym_231; positivity), aux_sym_231]
  constructor <;> nlinarith
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_sym_5122 : aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.aux_lem_23256
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_le_lem_9556 (r : ℕ) : 1 ≤ (aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r ∧ ((aux_sym_5167.aux_sym_2357.aux_sym_7793 s) r : ℝ) = (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r := by
  have : 1 ≤ (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ r := one_le_pow₀ (by linarith [h.fld_360])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_le_lem_2674 {ϱ : ℝ} (h_step_2350 : ϱ ≤ 2 * s.lam) : 4 * ϱ * aux_sym_10288 s ≤ 1 := by
  have := aux_le_lem_2907 s
  have h1 : 1 ≤ s.lam := by linarith [h.fld_360, h.aux_sym_6560]
  have : ϱ * aux_sym_10288 s ≤ 2 * s.lam ^ 2 * aux_sym_10288 s := by gcongr; nlinarith
  nlinarith [h.aux_sym_420, mul_nonneg (sq_nonneg s.lam) (aux_le_lem_2907 s)]
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.zmod_log_le_lem_15 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.log_fld_18.trans h.sq_le
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.zmod_log_le_lem_5 {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.aux_decl_53 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.log_fld_35 k hk
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_le_lem_62 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.aux_sym_1946]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_sym_182 (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have aux_sym_5952 : 0 < s.J := by linarith [h.aux_sym_1946]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one aux_sym_5952]; exact h.aux_sym_1946)
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_le_lem_10697 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.fld_898) (by omega)
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_le_lem_748 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.aux_decl_53 n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.aux_sym_1946]))).trans (h.aux_sym_3613 k)
theorem _root_.aux_sym_5167.aux_sym_2357.aux_sym_25.aux_le_lem_7587 (k : ℕ) : (p : ℝ) ^ n / s.aux_decl_53 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.aux_le_lem_62 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.aux_sym_3613 k))
  have := h.aux_le_lem_10697
  have : 0 < s.J := by linarith [h.aux_sym_1946]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end aux_sym_25
end aux_sym_4249.aux_sym_1256.AuxNs1721
