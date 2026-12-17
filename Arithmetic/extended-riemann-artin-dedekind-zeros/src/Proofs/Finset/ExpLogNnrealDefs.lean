module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasurableMeasureExp13
public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs819

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs259

open Classical

structure LogCardStruct2 (ce c : ℕ) (Θ B x : ℝ) (sc : AuxStruct286) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ)
    (P : τ → aux_sym_2427) (E : τ → ℕ) (U : ℝ) : Prop where
  aux_sym_4392 : AuxNs4777.LogStruct9 ce c B x sc h
  n_eq : sc.n = n
  step : LogStruct c Θ sc h η M
  nonempty : Nonempty τ
  card_le : (Fintype.card τ : ℝ) ≤ 2 * Θ
  aux_sym_3267 : Θ ^ 25 ≤ N
  aux_sym_9794 : (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ)
  aux_sym_2600 : (m : ℝ) ≤ n
  fld_615 : ∀ α, (P α).AuxNs149 m 0 (logDef_54 η)
  aux_sym_5133 : ∀ α, E α ≤ e
  fld_2372 : ∀ α, sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ E α
  log_fld_63 : e * Real.log 2 ≤ Θ
  log_fld_47 : η ≤ (e * Real.log 2) ^ (-3 : ℝ)
  log_fld_9 : c * Real.log (h * sc.T) ≤ n
  aux_sym_9825 : sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U

namespace ExpLogNs41

theorem log_le_lem_742 (sc : AuxStruct286) : (7 : ℝ) ≤ sc.Y ∧ 1 ≤ Real.log sc.Y := by
  have hY : (7 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty := by
      by_contra aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
      have h1 := sc.ω.aux_sym_7409
      rw [aux_sym_8036, Finset.sum_empty] at h1
      norm_num at h1
    have h7 : (7 : ℝ) ≤ ((P₀ : ℕ) : ℝ) := by exact_mod_cast sc.ω.aux_sym_9979 P₀ hP₀
    exact h7.trans (sc.aux_sym_7862 P₀ hP₀).2
  refine ⟨hY, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem aux_le_lem_4538 {X : ℝ} (hX : 1 ≤ X) : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k ≤ 2 * X := by
  have hex : ∃ k : ℕ, X ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt X (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases hk : Nat.find hex with _ | j
  · rw [pow_zero]
    linarith
  · have hlt : (2 : ℝ) ^ j < X := not_le.mp (Nat.find_min hex (by omega))
    rw [pow_succ]
    linarith

theorem aux_le_lem_2625 {h η Θ : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (hΘ : 100 ≤ Θ) (h_step_55422 : η⁻¹ ≤ Θ) :
    (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).β = h ∧
      ((AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).K : ℝ) ≤ Θ ∧
      Real.exp ((AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).K * (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).η)
        ≤ 2 := by
  set g := AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η) with hg
  have hβ : g.β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_step_25110 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have h_step_1865 : Real.log 1.8 ≤ 0.8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have h_step_1751 : (0 : ℤ) ≤ logDef_54 η - 0 := by
    rw [sub_zero]
    exact Int.ceil_nonneg (div_nonneg h_step_25110.le hη.le)
  have h_step_51392 : ((g.K : ℕ) : ℤ) = logDef_54 η := by
    show (((logDef_54 η - 0).toNat : ℕ) : ℤ) = _
    rw [Int.toNat_of_nonneg h_step_1751, sub_zero]
  have h_step_11496 : (g.K : ℝ) = ((logDef_54 η : ℤ) : ℝ) := by
    have h2 : ((g.K : ℕ) : ℝ) = (((g.K : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [h2, h_step_51392]
  have hK1 : (g.K : ℝ) ≤ Real.log 1.8 / η + 1 := by
    rw [h_step_11496]
    exact (Int.ceil_lt_add_one _).le
  have h_step_27655 : (g.K : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right hK1 hη.le
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have h_step_32399 : (g.K : ℝ) ≤ Θ := by
    have h1 : Real.log 1.8 / η = Real.log 1.8 * η⁻¹ := div_eq_mul_inv _ _
    have h2 := mul_le_mul h_step_1865 h_step_55422 (inv_nonneg.2 hη.le) (by norm_num)
    linarith
  have h_step_19736 : Real.exp (1 / 50) ≤ 10 / 9 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_of_pos (by norm_num)]; norm_num)
    linarith [(abs_le.1 h1).2]
  refine ⟨hβ, h_step_32399, ?_⟩
  show Real.exp ((g.K : ℝ) * η) ≤ 2
  have h1 : Real.exp ((g.K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h_step_27655
  rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
  have h2 : Real.exp η ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 aux_sym_600
  linarith

theorem aux_sym_4140 {ce c : ℕ} {Θ B x : ℝ} {sc : AuxStruct286} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → aux_sym_2427} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : LogCardStruct2 ce c Θ B x sc h η n m τ M N e P E U) : aux_sym_7357.auxDef_12108 sc := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have aux_sym_5406 : Θ ^ c ≤ sc.T := H.step.pow_le
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
    rw [h1]
    have h2 : ((10 : ℝ) ^ 2) ^ 2500 ≤ Θ ^ 2500 :=
      pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
    exact h2.trans ((pow_le_pow_right₀ h_step_36657 hc).trans aux_sym_5406)
  · have h1 : Θ ^ (1000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_5406
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact H.step.aux_sym_4386.trans h2
  · rw [H.aux_sym_4392.aux_sym_3761, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hce)

theorem mid {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : AuxStruct286} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → aux_sym_2427} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50) (hce : c₀ ≤ ce)
    (hc : 2 * c₀ + 3000 ≤ c) (H : LogCardStruct2 ce c Θ B x sc h η n m τ M N e P E U) :
    aux_sym_10207.aux_sym_7899 c₀ sc (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)) (2 * Θ) (e * Real.log 2) := by
  have hcc : c₀ ≤ c := by omega
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have aux_sym_7601 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_step_36657 (by omega)) H.step.pow_le
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans H.aux_sym_4392.fld_2143
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  obtain ⟨hβ, h_step_32399, h_step_34463⟩ := aux_le_lem_2625 hh hη aux_sym_600 hΘ H.step.eta
  set g := AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η) with hg
  have h_step_46863 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c₀)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hcc)
  have h_step_4520 : AuxNs1240 c₀ sc g := by
    show (_ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, h_step_32399.trans aux_sym_7601, h_step_34463.trans (by linarith [sc.aux_sym_5686]), ?_, ?_, ?_, H.aux_sym_4392.fld_1650,
      fun Q hQ => ⟨(H.aux_sym_4392.thin Q hQ).1, (H.aux_sym_4392.thin Q hQ).2.trans ?_⟩, H.aux_sym_4392.aux_sym_3345⟩
    · rw [H.aux_sym_4392.aux_sym_3761]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hce)
    · rw [hβ]
      exact H.aux_sym_4392.fld_2017
    · rw [hβ]
      exact (pow_le_pow_right₀ aux_sym_9572 hcc).trans H.aux_sym_4392.fld_2143
    · rw [hβ]
      exact (pow_le_pow_right₀ h_step_36435 hcc).trans H.aux_sym_4392.aux_sym_4805
    · rw [hβ]
      exact (pow_le_pow_right₀ h_step_36435 hcc).trans H.aux_sym_4392.fld_1990
    · exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  obtain ⟨h_step_10118, h_step_8188⟩ := log_le_lem_742 sc
  have h_step_33655 : 0 < sc.Y := by linarith
  have h_step_8625 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    have : (100 : ℝ) ≤ h * sc.T := by nlinarith [sc.aux_sym_5686]
    linarith
  obtain ⟨α₀⟩ := H.nonempty
  have hz : 3 * sc.n * Real.log sc.Y + c * Real.log (h * sc.T) ≤ e * Real.log 2 := by
    have h1 := H.fld_2372 α₀
    have h2 : (2 : ℝ) ^ E α₀ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (H.aux_sym_5133 α₀)
    have h3 := Real.log_le_log (mul_pos (pow_pos h_step_33655 _) (pow_pos (by linarith) _)) (h1.trans h2)
    rw [Real.log_mul (pow_pos h_step_33655 _).ne' (pow_pos (by linarith) _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at h3
    push_cast at h3
    linarith
  have h_step_49417 : (100 : ℝ) ≤ c * Real.log (h * sc.T) := by
    have : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by omega)
    nlinarith
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_step_55190 : (sc.n : ℝ) ≤ sc.n * Real.log sc.Y := by nlinarith
  have h_step_37268 : 2 * Θ ≤ Θ ^ 2 := by nlinarith
  refine ⟨h_step_4520, by nlinarith, H.log_fld_63.trans (by linarith), ?_, by nlinarith, by nlinarith, by linarith, h_step_34463,
    ?_, ?_⟩
  · calc (2 * Θ) ^ c₀ ≤ (Θ ^ 2) ^ c₀ := pow_le_pow_left₀ (by linarith) h_step_37268 c₀
      _ = Θ ^ (2 * c₀) := by rw [← pow_mul]
      _ ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 (by omega)
      _ ≤ sc.T := H.step.pow_le
  · show η ≤ ((e * Real.log 2) ^ 3)⁻¹
    have h1 := H.log_fld_47
    have h_step_18726 : (0 : ℝ) ≤ e * Real.log 2 := by nlinarith
    rwa [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg h_step_18726, Real.rpow_natCast] at h1
  · rw [hβ]
    exact (pow_le_pow_right₀ h_step_36435 hcc).trans H.aux_sym_4392.fld_2759

theorem aux_sym_288 {c₀ ce c : ℕ} {Θ B x : ℝ} {sc : AuxStruct286} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → aux_sym_2427} {E : τ → ℕ} {U : ℝ} (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50)
    (hc : 2 * c₀ + 3000 ≤ c) (H : LogCardStruct2 ce c Θ B x sc h η n m τ M N e P E U) :
    ∃ Ω : τ → ℕ, aux_sym_10207.Frame c₀ sc (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)) (2 * Θ) (e * Real.log 2) N
      (fun α => (P α).aux_sym_3831 h η) (fun α => 2 ^ E α) Ω := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hΘ : (100 : ℝ) ≤ Θ := H.step.ge
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans H.aux_sym_4392.fld_2143
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_step_19523 : sc.T ≤ h * sc.T := by nlinarith
  obtain ⟨h_step_10118, -⟩ := log_le_lem_742 sc
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := by linarith
  have hβ : (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)).β = h := (aux_le_lem_2625 hh hη aux_sym_600 hΘ H.step.eta).1
  have hq : ∀ α, sc.Y ^ sc.n * (h * sc.T) ^ c₀ ≤ (2 : ℝ) ^ E α := by
    intro α
    have h1 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ h_step_40752 (by omega)
    have h2 : (h * sc.T) ^ c₀ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_36435 (by omega)
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans (H.fld_2372 α)
  have h_step_34580 : ∀ α, (h * sc.T) ^ c ≤ (2 : ℝ) ^ E α := fun α =>
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h_step_40752)).trans (H.fld_2372 α)
  have htwo : 2 * sc.T ^ c₀ ≤ (h * sc.T) ^ c := by
    have h0 : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc 2 * sc.T ^ c₀ ≤ sc.T * sc.T ^ c₀ := by nlinarith [sc.aux_sym_5686]
      _ = sc.T ^ (c₀ + 1) := by ring
      _ ≤ (h * sc.T) ^ (c₀ + 1) := pow_le_pow_left₀ (by linarith) h_step_19523 _
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_36435 (by omega)
  obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := aux_le_lem_4538 (one_le_pow₀ aux_sym_9572 : (1 : ℝ) ≤ sc.T ^ c₀)
  have h_step_33441 : ∀ α, k ≤ E α := fun α =>
    (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ((aux_sym_969.trans htwo).trans (h_step_34580 α))
  have hsplit : ∀ α, ((2 ^ E α : ℕ) : ℝ) = (2 : ℝ) ^ k * ((2 ^ (E α - k) : ℕ) : ℝ) := by
    intro α
    push_cast
    rw [← pow_add, Nat.add_sub_cancel' (h_step_33441 α)]
  refine ⟨fun α => 2 ^ (E α - k), H.card_le, ?_, ?_,
    fun α => (AuxNs5409.aux_ne_zero_lem_597 (P α) (H.fld_615 α) hh hη aux_sym_600).2.2.1,
    fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · have h_step_17156 : (2 : ℝ) ^ 20 ≤ Θ ^ 5 :=
      calc (2 : ℝ) ^ 20 = 16 ^ 5 := by norm_num
        _ ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    calc (2 * Θ) ^ 20 = 2 ^ 20 * Θ ^ 20 := mul_pow _ _ _
      _ ≤ Θ ^ 5 * Θ ^ 20 := mul_le_mul_of_nonneg_right h_step_17156 (by positivity)
      _ = Θ ^ 25 := by ring
      _ ≤ N := H.aux_sym_3267
  · exact H.aux_sym_9794.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  · rw [hβ]
    push_cast
    exact hq α
  · push_cast
    rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast H.aux_sym_5133 α) (Real.log_nonneg (by norm_num))
  · exact pow_dvd_pow 2 (Nat.sub_le _ _)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right aux_sym_6640 (by positivity)
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right aux_sym_969 (by positivity)

theorem aux_lem_11044 {ce c : ℕ} {Θ B x : ℝ} {sc : AuxStruct286} {h η : ℝ} {n m : ℕ} {τ : Type} [Fintype τ] {M N e : ℕ}
    {P : τ → aux_sym_2427} {E : τ → ℕ} {U : ℝ} (hce : 20 ≤ ce) (hc : 2500 ≤ c)
    (H : LogCardStruct2 ce c Θ B x sc h η n m τ M N e P E U) : AuxStruct74 ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans H.aux_sym_4392.fld_2143
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have h_step_19523 : sc.T ≤ h * sc.T := by nlinarith
  have h_step_6216 : sc.T ^ 4 ≤ h := (pow_le_pow_right₀ aux_sym_9572 (by omega)).trans H.aux_sym_4392.fld_2143
  have h_step_5649 : (10 : ℝ) ^ 9 ≤ sc.T :=
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 9 ≤ 5000)).trans (aux_sym_4140 hce hc H).1
  refine ⟨?_, h_step_5649, ?_, ?_, le_rfl, (div_le_one (by linarith)).2 aux_sym_9572, ⟨sc.ω, ?_⟩⟩
  · have : (100 : ℝ) ≤ h * sc.T := by linarith [sc.aux_sym_5686]
    nlinarith
  · nlinarith
  · calc sc.T ^ 8 ≤ sc.T ^ 10 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      _ = (sc.T ^ 4 * sc.T) ^ 2 := by ring
      _ ≤ (h * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_step_6216 (by linarith)) 2
  · rw [← pow_mul]
    exact (pow_le_pow_right₀ h_step_36435 (by omega)).trans H.aux_sym_4392.fld_1990

end ExpLogNs41

theorem log_le_lem_732 : ∀ c₀ : ℕ, ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (n m : ℕ) (τ : Type) [Fintype τ] (M N e : ℕ) (P : τ → aux_sym_2427)
      (E : τ → ℕ) (U : ℝ) (hh : 0 < h) (hη : 0 < η) (aux_sym_600 : η ≤ 1 / 50),
    LogCardStruct2 ce c Θ B x sc h η n m τ M N e P E U →
    aux_sym_7357.auxDef_12108 sc ∧ aux_sym_10207.aux_sym_7899 c₀ sc (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)) (2 * Θ) (e * Real.log 2) ∧
      (∃ Ω : τ → ℕ, aux_sym_10207.Frame c₀ sc (AuxNs5409.expDef_68 hh hη aux_sym_600 0 (logDef_54 η)) (2 * Θ) (e * Real.log 2) N
        (fun α => (P α).aux_sym_3831 h η) (fun α => 2 ^ E α) Ω) ∧
      AuxStruct74 ((h * sc.T) ^ 2) sc.T (1 / sc.T) := by
  intro c₀
  refine ⟨c₀ + 20, fun ce hce => ⟨2 * c₀ + 3000, fun c hc => ?_⟩⟩
  intro Θ B x _ sc h η n m τ _ M N e P E U hh hη aux_sym_600 H
  exact ⟨ExpLogNs41.aux_sym_4140 (by omega) (by omega) H, ExpLogNs41.mid hh hη aux_sym_600 (by omega) hc H,
    ExpLogNs41.aux_sym_288 hh hη aux_sym_600 hc H, ExpLogNs41.aux_lem_11044 (by omega) (by omega) H⟩

end aux_sym_10207.AuxNs259.AuxNs819
