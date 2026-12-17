module
public import Proofs.Measure.MeasureZmodEventually10
public import Proofs.Measure.MeasureZmodEventuallyEq7
import Proofs.Measure.MeasureEventuallyFilterLe47
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureEventuallyFilterLe34
public import Proofs.Measure.MeasureEventuallyFilter27

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020
variable {A : aux_sym_279} {d : AuxNs273 A} {C : ℝ} {n C₀ : ℕ} (hA : aux_decl_646 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_log_le_lem_3 (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₁ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : κ + 6 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282, ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.AuxNs4597 n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j α) (z / 2 + s.AuxNs4597 n C₀) ε₁ D₁ →
    aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (expDef_26 z)) ε₂ D₂ →
    (aux_sym_5167.aux_sym_2357.aux_sym_2730 s) κ * (ε₁ + ε₂) ≤ √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / (16 * √n * √(aux_sym_5167.aux_sym_2357.aux_decl_268 s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j (α - 1 / (aux_sym_5167.aux_sym_2357.aux_sym_2730 s) κ)) z
      (ε₁ + ε₂ + 2 * (aux_sym_5167.aux_sym_2357.aux_sym_36 s) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / (aux_sym_5167.aux_sym_2357.aux_sym_2730 s) κ + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (κ + 5))
      (D₁ + D₂ + (aux_sym_5167.aux_sym_2357.AuxNs336 s) * Real.log (expDef_26 z) + s.lam ^ C')) := by
  obtain ⟨C', h_step_21568, h⟩ := aux_sym_5167.aux_sym_2357.aux_decl_394 (n := n) hA h₀ C₁ κ (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_63 (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j ((aux_sym_5167.aux_sym_2357.aux_sym_2730 s) κ) hj h₁ h₂
omit hA in
theorem _root_.aux_sym_5167.aux_sym_2357.eventually_le_lem_4 {j a c : ℕ} (hj : j ≤ n) (h : aux_sym_5167.aux_sym_2357.AuxNs4656 d n C₀ j (a + 1) c) (hA : aux_decl_646 d C)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] (h_step_10728 : a + 2 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∀ᶠ s : Sc in aux_sym_5167.aux_sym_2357.aux_decl_282,
    ∀ (𝒮 : aux_sym_5167.aux_sym_2357.AuxStruct302 A n C₀ s) (z : ℝ), s.AuxNs4597 n C₀ ≤ z → z ≤ 30 * s.AuxNs4597 n C₀ →
    aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.G j) z ((aux_sym_5167.aux_sym_2357.aux_sym_5656 s) a) (s.lam ^ c) := by
  filter_upwards [h,
    aux_sym_5167.aux_sym_2357.aux_sym_166 (n := n) hA h₀,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_62 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_54 2 0 a (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_48 1 (a + 1) (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_14 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))]
    with s h aux_sym_6778 aux_sym_1480 ⟨hΔ, _, hbase⟩ aux_sym_3326 hti ⟨pos, _⟩ ht aux_sym_5952 𝒮 z hz hz'
  clear h_step_10728
  have hL := aux_lem_12322 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.aux_sym_363 n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) aux_sym_5952])) (one_le_pow₀ aux_sym_5952)) hbase
  have size : Real.exp z ≤ s.aux_decl_53 n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.AuxNs4597 n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.aux_sym_363 n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.AuxNs4597, Real.exp_log (by linarith)]
      _ ≤ (s.aux_sym_363 n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (aux_sym_1480 z _ hz hL) fun ω => (aux_lem_20220 (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at aux_sym_3326
  exact aux_sym_6778 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.aux_sym_10068 j hj).eqv, (𝒮 p).T.aux_sym_5971 j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem _root_.aux_sym_5167.aux_sym_2357.aux_lem_31249 (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [aux_sym_5167.aux_sym_2357.aux_sym_5701 (n : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₀ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C₁ : ℝ)] [aux_sym_5167.aux_sym_2357.aux_sym_5701 (C : ℝ)] (h_step_10728 : a' + 10 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ aux_sym_5167.aux_sym_2357.AuxNs34.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    aux_sym_5167.aux_sym_2357.AuxNs4656 d n C₀ (j + 1) a c → aux_sym_5167.aux_sym_2357.AuxNs606 d n C₀ C₁ j a c → aux_sym_5167.aux_sym_2357.AuxNs606 d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c h_step_16647 => ?_⟩
  obtain ⟨c', h_step_21568, h_step_3655⟩ := aux_sym_5167.aux_sym_2357.eventually_log_le_lem_3 (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  obtain ⟨M, h_step_5753, hM⟩ := aux_sym_5167.aux_sym_2357.eventually_le_lem_37 n h₀ C₁ c c' (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun aux_sym_4786 hT => ?_⟩
  filter_upwards [h_step_3655,
    hM,
    hT,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_4 (n := n) h₀ hj aux_sym_4786 hA (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega)),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_20 C₁,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_63 (κ := a' + 3) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_30 (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    aux_sym_5167.aux_sym_2357.eventually_le_lem_21 a',
    aux_sym_5167.aux_sym_2357.eventually_le_lem_43,
    aux_sym_5167.aux_sym_2357.eventually_lem_24,
    aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.eventually_le_lem_39 n (C₀ := C₀) (by omega),
    aux_sym_5167.aux_sym_2357.eventually_lem_13]
    with s h_step_3655 ⟨hB, hM⟩ hT hbase h_step_30186 ⟨_, hk, hk'⟩ aux_sym_5024 aux_sym_9899 ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, aux_sym_3877, _⟩ 𝒮 z hz hzJ
  clear h_step_10728 h_step_16647 h_step_21568 h_step_5753
  change 0 ≤ (aux_sym_5167.aux_sym_2357.AuxNs336 s) at σ
  change (aux_sym_5167.aux_sym_2357.aux_decl_268 s) ^ (a' + 3) ≤ (aux_sym_5167.aux_sym_2357.aux_sym_2730 s) (a' + 3) at hk
  change ((aux_sym_5167.aux_sym_2357.aux_sym_2730 s) (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := ((aux_sym_5167.aux_sym_2357.aux_sym_2730 s) (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌋₊, (r : ℝ) ≤ 5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s) := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have aux_sym_5406 : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ (aux_sym_5167.aux_sym_2357.AuxNs336 s) * (n * (s.AuxNs4597 n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 3 + 6) + 2 * (aux_sym_5167.aux_sym_2357.aux_sym_36 s) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) / k + (aux_sym_5167.aux_sym_2357.aux_sym_5656 s) (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => aux_sym_5167.aux_sym_2357.zmodDef_297 d 𝒮 (fun p => (𝒮 p).T.aux_sym_10526 j α) z (aux_sym_5167.aux_sym_2357.aux_decl_302 s (a' + 3) k r)
    ((aux_sym_5167.aux_sym_2357.AuxNs336 s) * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.AuxNs4597 n C₀ ≤ z → z ≤ 30 * s.AuxNs4597 n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, AuxNs284.aux_eq_lem_15336]
    refine aux_sym_5167.aux_sym_2357.aux_lem_20571 (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ (aux_sym_5167.aux_sym_2357.AuxNs336 s) * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [aux_sym_5406 c', mul_nonneg r.cast_nonneg (aux_sym_5406 M)]
  have step : ∀ r < ⌊5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌋₊, ∀ α z, 30 * s.AuxNs4597 n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.AuxNs4597 n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := AuxNs284.log_le_lem_347 (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (expDef_26 z) := Real.log_natCast_nonneg _
    have aux_sym_8482 := (aux_sym_9899 k r hk r.cast_nonneg hr').1
    have h_step_1551 := (hM j (z - Real.log (expDef_26 z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine aux_sym_5167.aux_sym_2357.aux_lem_20571 (h_step_3655 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (aux_sym_5024 k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [aux_sym_5406 c'])) (le_of_eq ?_) ?_
    · simp only [aux_sym_5167.aux_sym_2357.aux_decl_302, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (AuxNs284.aux_le_lem_7313 (Δ := s.AuxNs4597 n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := AuxNs284.aux_le_lem_3107 (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (h_step_30186.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨aux_sym_8482, fin⟩ := aux_sym_9899 k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * (aux_sym_5167.aux_sym_2357.aux_decl_268 s)⌋₊ * (1 / k) * √(aux_sym_197 (aux_sym_5167.aux_sym_2357.aux_sym_36 s)) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, AuxNs6603.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := AuxNs284.dist_eq_lem_83 (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist_eq_lem_118] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem _root_.aux_sym_5167.aux_sym_2357.aux_lem_15166 (C₁ : ℝ) (a : ℕ) : aux_sym_5167.aux_sym_2357.AuxNs606 d n C₀ C₁ 0 a 0 := by
  filter_upwards [aux_sym_5167.aux_sym_2357.eventually_lt_lem_7,
    aux_sym_5167.aux_sym_2357.aux_lem_1510 0 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.aux_sym_256 hA).mono (by linarith) (by simp), AuxNs6603.aux_lem_362 (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.aux_sym_478 E hE.1, AuxNs2966.aux_eq_zero_lem_633]
  exact ((aux_eq_lem_3563 p.1 0).2.trans aux_eq_zero_lem_2150).trans_le (pos a).le
end aux_sym_4249.aux_sym_1256
