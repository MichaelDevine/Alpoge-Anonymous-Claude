module
public import Proofs.Measure.MeasureLogSqrt5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs4777.AuxNs6307
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs4777

theorem aux_lem_14086 (f : ℤ → ℕ) (k' m : ℕ) (k₀ k₁ : ℤ) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → k₀ ≤ k ∧ k < k₁) : (aux_sym_2427.aux_decl_583 fun k => f k - k').AuxNs149 m k₀ k₁ := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hj => ?_⟩
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs <;> (simp; try omega)
  · simp only [aux_sym_2427.aux_decl_583]
    split_ifs <;> simp
  · have := hm k
    simp only [aux_sym_2427.aux_decl_583]
    split_ifs with h1
    · omega
    · rfl
  · apply hs k
    intro h0
    apply hj
    simp [aux_sym_2427.aux_decl_583, h0]

theorem aux_le_lem_4455 {η : ℝ} (hη : 0 < η) {Λ : Type} {f : Λ → ℤ → ℕ} (hW : AuxNs6111 η f) (t : Λ)
    (k : ℤ) (hk : f t k ≠ 0) : 0 ≤ k ∧ k < logDef_54 η := by
  obtain ⟨h0, h1⟩ := hW t k hk
  refine ⟨h0, ?_⟩
  have h2 : ((k : ℝ) + 1) * η ≤ Real.log 1.8 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    exact h1
  have h3 : (k : ℝ) + 1 ≤ Real.log 1.8 / η := by
    rw [le_div_iff₀ hη]
    exact h2
  have h4 : ((k + 1 : ℤ) : ℝ) ≤ ((⌈Real.log 1.8 / η⌉ : ℤ) : ℝ) := by
    push_cast
    exact h3.trans (Int.le_ceil _)
  have h5 := Int.cast_le.mp h4
  show k < ⌈Real.log 1.8 / η⌉
  omega

theorem aux_le_lem_3881 (sc : AuxStruct286) : sc.lo ≤ sc.Y := by
  have aux_sym_8036 : sc.ω.S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have h1 := sc.ω.aux_sym_7409
    rw [hS, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := aux_sym_8036
  exact (sc.aux_sym_7862 P hP).1.trans (sc.aux_sym_7862 P hP).2

theorem log_sqrt_le_lem_56 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

theorem log_le_lem_73 {x b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hx1 : 1 ≤ x) (hx2 : 2 + c ≤ x)
    (hx3 : 16 * (b + 2) ^ 2 ≤ x) : (x + 2 + c) * (b + 2) * Real.log x ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl := log_sqrt_le_lem_56 hx0
  have h_step_17229 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hs : 4 * (b + 2) ≤ Real.sqrt x := by
    have h1 : (4 * (b + 2)) ^ 2 ≤ x := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc (x + 2 + c) * (b + 2) * Real.log x ≤ (2 * x) * (b + 2) * (2 * Real.sqrt x) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hl h_step_17229 (by positivity)
    _ = x * (4 * (b + 2)) * Real.sqrt x := by ring
    _ ≤ x * Real.sqrt x * Real.sqrt x := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hs hx0.le
    _ = x ^ 2 := by rw [mul_assoc, hsq]; ring

theorem log_le_lem_674 {x T : ℝ} (hx : 100 ≤ x) (hT : x ^ 6000 ≤ T) :
    x ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 2 ∧ Real.log 2 + 10 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 2 ∧
      T ^ (1 / 1000 : ℝ) ≤ T / 4 := by
  have hx0 : 0 < x := by linarith
  have h_step_18917 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hu0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_step_18917.le _
  have h_step_73 : T = (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_18917.le]
    norm_num
  set u := T ^ (1 / 1000 : ℝ) with hu
  have h_step_15339 : x ^ 6 ≤ u := by
    have h1 : (x ^ 6) ^ 1000 ≤ u ^ 1000 := by
      rw [← pow_mul, ← h_step_73]
      exact hT
    exact (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num)).mp h1
  have hx3 : (10 : ℝ) ^ 6 ≤ x ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hx 3
    norm_num at this ⊢
    linarith
  have h_step_42794 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
  have aux_sym_5336 : x ^ 3 ≤ u / 2 := by nlinarith
  have h_step_14865 : 4 ≤ u := by nlinarith
  refine ⟨aux_sym_5336, ?_, ?_⟩
  · have aux_sym_6589 : x ^ 3 ≤ Real.sqrt u := by
      have h0 : (x ^ 3) ^ 2 ≤ u := by nlinarith
      have h1 := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hlu := log_sqrt_le_lem_56 (by linarith : (0 : ℝ) < u)
    have h_step_10141 : Real.log T = 1000 * Real.log u := by
      conv_lhs => rw [h_step_73]
      rw [Real.log_pow]
      norm_num
    have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
    have aux_sym_7560 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [h_step_10141]
    nlinarith
  · have h1 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [← h_step_73] at h1
    nlinarith

theorem log_le_lem_624 : Real.log 5 ≤ 2 := by
  have h_step_47032 : (5 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.exp_one_gt_d9
    have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e]
    nlinarith
  calc Real.log 5 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h_step_47032
    _ = 2 := Real.log_exp 2

theorem aux_lem_22899 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (h η : ℝ) :
    AuxNs5949 m (P.aux_sym_3831 h η) := by
  obtain ⟨hA, h1, hz, -⟩ := hP
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_2427.aux_sym_3831
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hc : Measurable fun μ : ℝ => ⌈Real.log (μ / h) / η⌉ :=
      Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η)
    exact (Measurable.of_discrete (f := fun k : ℤ => P j (k - 1))).comp hc
  · unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact h1 _ _
    · exact zero_le_one
  · unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact hA _ (Nat.le_succ j)
    · exact le_rfl
  · funext μ
    unfold aux_sym_2427.aux_sym_3831
    split_ifs
    · exact hz _ _ hj
    · rfl

def expLogDef_10 : Prop := ∃ c₀ : ℕ, ∀ c₄ : ℕ, c₀ ≤ c₄ → ∀ (A a₄ : ℝ) (ce cS aux_sym_5078 : ℕ), c₄ ≤ ce →
    c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) ≤ aux_sym_5078 → ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 100 → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : AuxNs1686) (sc sc' : AuxStruct286) (h : ℝ) (k₀ : ℤ), AuxStruct10 aux_sym_5078 B x sc h → 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
      sc'.n = n → sc'.T = sc.T → sc'.Y = sc.Y → sc'.e = (sc.T ^ ce)⁻¹ → aux_sym_7357.auxDef_12108 sc' →
      LogStruct9 ce c₄ B x sc' (h * Real.exp (-(k₀ * η))) → logDef_103 w sc' (h * Real.exp (-(k₀ * η))) η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ aux_sym_991 cF : ℕ) (E ρ o ε D R : ℝ), 1 ≤ r → r ≤ n → 1 ≤ N → 1 ≤ M' → (e₀ : ℝ) ≤ x ^ 2 →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ → AuxNs6111 η g → (∀ t k, g t k ≤ r) →
      (r + 1) * Real.log 5 + ((cF + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      (q : ℝ) * sc.T ^ 10 ≤ 2 ^ aux_sym_991 → (2 : ℝ) ^ aux_sym_991 ≤ 2 * q * sc.T ^ 10 →
      0 ≤ E → E ≤ x ^ 6 → 0 ≤ ρ → ρ ≤ x ^ a₄ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε →
      ε ≤ x ^ (-(A + 1)) →
      logCardSumDef_2 (h * Real.exp (-(k₀ * η))) η r (fun α : Fin N × Fin M' => g α.1) (auxDef_4550 e₀ aux_sym_991) E + h ≤ D →
      x ^ (3 * a₄ + 10) ≤ R →
      sqrtCardDef_2 w sc' (h * Real.exp (-(k₀ * η))) η r (Λ := Fin N × Fin M') (fun α => g α.1) (auxDef_4550 e₀ aux_sym_991) E ρ o ε →
        (Real.log q ≤ sc'.T ^ (1 / 1000 : ℝ)) ∧
      (∀ α : Fin N × Fin n × Fin M', AuxNs5949 n ((aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1).aux_sym_3831 h η)) ∧
      (∀ α : Fin N × Fin n × Fin M', ∃ Q : ℕ, ∃ _ : NeZero Q, (q : ℝ) * sc'.T ^ 10 ≤ Q ∧
        Real.log Q ≤ sc'.T ^ (1 / 1000 : ℝ) ∧
        Nonempty (w.AuxNs3805 sc' Q ((aux_sym_2427.aux_decl_583 fun k => g α.1 k - α.2.1).aux_sym_3831 (h * Real.exp (-(k₀ * η))) η))) ∧
      (∀ α : Fin N × Fin n × Fin M', r ≤ (α.2.1 : ℕ) →
        ∃ ζ : ZmodDistLogStruct2 w sc' q ((aux_sym_2427.aux_decl_583 fun k => g α.1 k - α.2.1).aux_sym_3831 (h * Real.exp (-(k₀ * η))) η),
          aux_sym_7357.ZmodNnrealStruct ζ)

theorem aux_lem_3545 : expLogDef_10 := by
  refine ⟨6000, fun c₄ hc₄ A a₄ ce cS aux_sym_5078 hce h_step_36346 B => ?_⟩
  refine ⟨max (max 100 (2 + (cS : ℝ))) (16 * (max B 0 + 2) ^ 2), ?_⟩
  intro x hx η hη aux_sym_600 n hn hnx w sc sc' h k₀ h_step_55044 hk₀ h_step_18159 hn' hT' hY' aux_sym_7719 h_step_50137 hSE hSup q _ aux_sym_1386 aux_sym_5010
    r N M' g e₀ aux_sym_991 cF E ρ o ε D R hr1 hr hN hM' he₀ hNM h_step_38639 hg aux_sym_5417 h_step_12349 h_step_34357 h_step_4308 aux_sym_4735 h_step_22640 h_step_36804 h_step_6475 h_step_6791 hε0 aux_sym_3785
    hD hR st
  have h_step_6518 : (100 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxc : 2 + (cS : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxb : 16 * (max B 0 + 2) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have h_step_31746 : 6000 ≤ aux_sym_5078 := by
    have : c₄ ≤ c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have aux_sym_2979 : x ^ 6000 ≤ sc.T := (pow_le_pow_right₀ hx1 h_step_31746).trans h_step_55044.aux_sym_5686
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := log_le_lem_674 h_step_6518 aux_sym_2979
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_41466 : 0 < sc.T := by linarith
  have h_step_31917 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hu0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg h_step_41466.le _
  have aux_sym_2439 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hTY : sc.T ≤ sc.Y := by
    have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_55044.fld_2143
    have h_step_36435 : sc.T ≤ h * sc.T := le_mul_of_one_le_left h_step_41466.le h_step_23650
    have h_step_17128 : (1 : ℝ) ≤ h * sc.T := aux_sym_9572.trans h_step_36435
    calc sc.T ≤ h * sc.T := h_step_36435
      _ ≤ (h * sc.T) ^ aux_sym_5078 := le_self_pow₀ h_step_17128 (by omega)
      _ ≤ sc.lo := h_step_55044.aux_sym_4805
      _ ≤ sc.Y := aux_le_lem_3881 sc
  have h_step_53398 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_step_41466 hTY
  have h_step_45320 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_step_49208 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_step_44554 : 0 ≤ max B 0 := le_max_right _ _
  have h_step_38374 : Real.log sc.Y ≤ max B 0 * Real.log x :=
    h_step_55044.log_fld_51.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_45320)
  have h_step_39010 : 0 ≤ Real.log sc.Y := h_step_31917.trans h_step_53398
  have h_step_40561 : (n : ℝ) ≤ x := by
    have h1 : x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hnx.trans h1
  have hrx : (r : ℝ) ≤ x := (Nat.cast_le.mpr hr).trans h_step_40561
  have hP := log_le_lem_73 h_step_44554 (Nat.cast_nonneg cS) hx1 hxc hxb
  have h_step_14040 : (cS : ℝ) * Real.log sc.T ≤ cS * (max B 0 * Real.log x) :=
    mul_le_mul_of_nonneg_left (h_step_53398.trans h_step_38374) (Nat.cast_nonneg _)
  have h_step_27164 : 0 ≤ max B 0 * Real.log x := mul_nonneg h_step_44554 h_step_45320
  have h_step_32319 : ((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : ((n : ℝ) + 2) * Real.log sc.Y ≤ (x + 2) * (max B 0 * Real.log x) :=
      mul_le_mul (by linarith) h_step_38374 h_step_39010 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + 2 * ((x + 2 + cS) * Real.log x) := by ring
    have h2 : 0 ≤ (x + 2 + cS) * Real.log x := mul_nonneg (by linarith) h_step_45320
    linarith
  have h5 := log_le_lem_624
  have aux_sym_10575 : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ x ^ 2 := by
    have h1 : (r : ℝ) * Real.log 5 ≤ x * 2 :=
      mul_le_mul hrx h5 (Real.log_nonneg (by norm_num)) hx0.le
    have h2 : x * 2 * 1 ≤ x * 2 * Real.log x := mul_le_mul_of_nonneg_left h_step_49208 (by linarith)
    have e : (x + 2 + cS) * (max B 0 + 2) * Real.log x =
        (x + 2) * (max B 0 * Real.log x) + cS * (max B 0 * Real.log x) + x * 2 * Real.log x +
          2 * ((2 + cS) * Real.log x) := by ring
    have h3 : 0 ≤ (x + 2) * (max B 0 * Real.log x) := mul_nonneg (by linarith) h_step_27164
    have h4 : 0 ≤ (2 + cS) * Real.log x := mul_nonneg (by linarith) h_step_45320
    linarith
  have hrn : r ≤ sc'.n := hn' ▸ hr
  have h_step_33497 := hSup r hrn (((n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4)
    (by rw [hn', hY', hT']) (by rw [hT'])
  have h_step_1921 : ∀ α : Fin N × Fin n × Fin M',
      (aux_sym_2427.aux_decl_583 fun k => g α.1 k - α.2.1).AuxNs149 r 0 (logDef_54 η) := fun α =>
    aux_lem_14086 (g α.1) α.2.1 r 0 (logDef_54 η) (hg α.1) (aux_le_lem_4455 hη h_step_38639 α.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT']
    linarith
  · intro α
    have h_step_7779 : (aux_sym_2427.aux_decl_583 fun k => g α.1 (k + k₀) - α.2.1).AuxNs149 n (-k₀) (logDef_54 η - k₀) :=
      aux_lem_14086 (fun k => g α.1 (k + k₀)) α.2.1 n (-k₀) (logDef_54 η - k₀)
        (fun k => (hg α.1 _).trans hr) (fun k hk => by
          have := aux_le_lem_4455 hη h_step_38639 α.1 (k + k₀) hk
          omega)
    exact aux_lem_22899 h_step_7779 h η
  · intro α
    have hQ : NeZero (2 ^ aux_sym_991) := ⟨pow_ne_zero _ two_ne_zero⟩
    have aux_sym_9943 : ((2 ^ aux_sym_991 : ℕ) : ℝ) = (2 : ℝ) ^ aux_sym_991 := by push_cast; ring
    have h_step_17208 : (0 : ℝ) < (2 : ℝ) ^ aux_sym_991 := by positivity
    have h_step_53901 : (0 : ℝ) < sc.T ^ 10 := by positivity
    have aux_sym_8976 : Real.log q + 10 * Real.log sc.T ≤ Real.log ((2 ^ aux_sym_991 : ℕ) : ℝ) := by
      rw [aux_sym_9943]
      have h1 := Real.log_le_log (mul_pos aux_sym_2439 h_step_53901) h_step_12349
      rw [Real.log_mul aux_sym_2439.ne' h_step_53901.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have aux_sym_10764 : Real.log ((2 ^ aux_sym_991 : ℕ) : ℝ) ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
      rw [aux_sym_9943]
      have h1 := Real.log_le_log h_step_17208 h_step_34357
      rw [Real.log_mul (by positivity) h_step_53901.ne', Real.log_mul (by norm_num) aux_sym_2439.ne', Real.log_pow sc.T 10] at h1
      push_cast at h1
      linarith
    have h_step_30635 : Real.log ((2 ^ aux_sym_991 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
    refine ⟨2 ^ aux_sym_991, hQ, ?_, ?_, ?_⟩
    · rw [hT', aux_sym_9943]
      exact h_step_12349
    · rw [hT']
      exact h_step_30635
    · refine (h_step_33497 _ (h_step_1921 α)).1 (2 ^ aux_sym_991) ?_ ?_
      · linarith
      · exact h_step_30635.trans aux_sym_3657
  · intro α _
    refine (h_step_33497 _ (h_step_1921 α)).2 q ?_ ?_
    · rw [hT']
      exact aux_sym_10575.trans aux_sym_1386
    · linarith

end aux_sym_10207.AuxNs4777.AuxNs6307
