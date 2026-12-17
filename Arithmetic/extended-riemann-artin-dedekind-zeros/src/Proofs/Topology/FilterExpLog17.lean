module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Topology.FilterExpLogIff
public import Proofs.General.ExpLogNnreal3
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.ZMod.ZmodLogNnreal
public import Proofs.Measure.MeasureZmodLogLe6
public import Proofs.Measure.MeasureZmodLogLe3
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDist23
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureExpLogLe8

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs6398.AuxNs1891

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter aux_sym_10207.Base

theorem of_nnreal_lem_379 {P : aux_sym_2427} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AuxNs149 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (aux_sym_706 : f 0 = 0) (hf1 : ∀ z, z ≤ 1 → f z ≤ 1) : aux_sym_2427.AuxNs149 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨hanti, hle, aux_sym_6647, hsupp⟩ := hP
  refine ⟨fun k i j hij => hf (hanti k hij), fun j k => hf1 _ (hle j k),
    fun j k hj => by simp only [aux_sym_6647 j k hj, aux_sym_706], fun j k aux_sym_8036 => hsupp j k ?_⟩
  intro h0
  apply aux_sym_8036
  simp only [h0, aux_sym_706]

theorem eq_of_nnreal_lem_289 (P : aux_sym_2427) (f : ℝ≥0 → ℝ≥0) (aux_sym_706 : f 0 = 0) (h η : ℝ) :
    aux_sym_2427.aux_sym_3831 (fun j k => f (P j k)) h η = fun j μ => f (P.aux_sym_3831 h η j μ) := by
  funext j μ
  unfold aux_sym_2427.aux_sym_3831
  split_ifs <;> simp [aux_sym_706]

theorem log_le_lem_275 {S : ℝ} (hS : (10 : ℝ) ^ 20 ≤ S) : 1000000 * Real.log S ≤ S := by
  have hS0 : 0 < S := lt_of_lt_of_le (by positivity) hS
  have ht := Real.sqrt_nonneg S
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have h_step_6817 : (10000000000 : ℝ) ≤ Real.sqrt S := by
    have := Real.sqrt_le_sqrt hS
    rwa [show ((10 : ℝ) ^ 20) = (10000000000 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have aux_sym_5417 : Real.log S = 2 * Real.log (Real.sqrt S) := by
    rw [Real.log_sqrt hS0.le]; ring
  have hl := Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) h_step_6817)
  have hm : (10000000000 : ℝ) * Real.sqrt S ≤ Real.sqrt S * Real.sqrt S :=
    mul_le_mul_of_nonneg_right h_step_6817 ht
  linarith

theorem nnreal_le_lem_48 {z : ℝ≥0} (hz : z ≤ 2) : (1 / 2 : ℝ≥0) * z ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem aux_le_lem_4300 {sc : AuxStruct286} (aux_sym_9572 : 1 ≤ sc.T) (hS : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    10 * aux_sym_7357.aux_decl_302 sc 4 + 11 * aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_755 : aux_sym_7357.aux_decl_302 sc 4 = aux_sym_7357.aux_decl_302 sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ := by
    unfold aux_sym_7357.aux_decl_302
    rw [← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_add aux_sym_4786]
    norm_num
  have h_step_24143 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 4 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hE : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (242 / 19683 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hpos : 0 < sc.T ^ (242 / 19683 : ℝ) := Real.rpow_pos_of_pos aux_sym_4786 _
  have hinv : 21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    linarith
  have h_step_256 : 0 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_nonneg aux_sym_4786.le _
  have h21 : 21 * aux_sym_7357.aux_decl_302 sc 4 ≤ aux_sym_7357.aux_decl_302 sc 9 := by
    rw [aux_sym_755]
    calc 21 * (aux_sym_7357.aux_decl_302 sc 9 * (sc.T ^ (242 / 19683 : ℝ))⁻¹)
        = aux_sym_7357.aux_decl_302 sc 9 * (21 * (sc.T ^ (242 / 19683 : ℝ))⁻¹) := by ring
      _ ≤ aux_sym_7357.aux_decl_302 sc 9 * 1 := mul_le_mul_of_nonneg_left hinv h_step_256
      _ = aux_sym_7357.aux_decl_302 sc 9 := mul_one _
  linarith

theorem aux_le_lem_1311 (r i j : ℕ) (k : ℤ) : aux_sym_165 r i j k ≤ 1 := by
  unfold aux_sym_165
  rw [Real.toNNReal_le_one]
  have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
  linarith

theorem aux_le_lem_6105 (η : ℝ) (m i j : ℕ) (k : ℤ) : auxDef_12788 η m i j k ≤ 1 := by
  unfold auxDef_12788
  split_ifs
  · exact aux_le_lem_1311 _ _ _ _
  · exact zero_le_one

theorem le_of_nnreal_lem_68 {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 / 5 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  linarith

theorem le_of_nnreal_lem_140 {z : ℝ≥0} (hz : z ≤ 1) : z / 5 ≤ 1 := by
  rw [← NNReal.coe_le_coe] at hz ⊢
  push_cast at hz ⊢
  have := z.2
  linarith

theorem aux_lem_25978 {η : ℝ} (hη : 0 < η) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (auxDef_3719 η m i).AuxNs149 m 0 (AuxNs5455.logDef_54 η) := by
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => ?_⟩
  · simp only [auxDef_3719, auxDef_12788]
    split_ifs
    · unfold aux_sym_165
      gcongr
    · exact le_rfl
  · simp only [auxDef_3719]
    exact le_of_nnreal_lem_140 (aux_le_lem_6105 η m i j k)
  · simp only [auxDef_3719, auxDef_12788]
    split_ifs
    · unfold aux_sym_165
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have h1 : (1 : ℝ) ≤ ((i : ℝ) + j) / m := by
        rw [le_div_iff₀ hm0]
        have : (m : ℝ) ≤ j := by exact_mod_cast hj
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      simp [Real.toNNReal_eq_zero.2 (by linarith : (1 : ℝ) - ((i : ℝ) + j) / m ≤ 0)]
    · simp
  · have hb : expDef_75 η k := by
      by_contra hk
      apply aux_sym_8036
      simp [auxDef_3719, auxDef_12788, hk]
    obtain ⟨h1, h2⟩ := hb
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.1 hk))
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hk' hη.le)
      linarith
    · have hl : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := (Real.le_log_iff_exp_le (by norm_num)).2 h2
      have aux_sym_7560 : Real.log (8 / 5) < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hlt : (k : ℝ) + 1 < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have : k + 1 < AuxNs5455.logDef_54 η := by
        unfold AuxNs5455.logDef_54
        exact Int.lt_ceil.2 (by push_cast; exact hlt)
      omega

theorem aux_le_lem_3288 {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) : (auxDef_3719 η m i).aux_sym_3831 h η j μ ≤ 1 := by
  unfold aux_sym_2427.aux_sym_3831
  split_ifs
  · exact le_of_nnreal_lem_140 (aux_le_lem_6105 η m i j _)
  · exact zero_le_one

theorem aux_le_lem_4651 {η : ℝ} (h : ℝ) (m i j : ℕ) (μ : ℝ) :
    (auxDef_3719 η m i).aux_sym_3831 h η j μ ≤ 1 / 5 := by
  unfold aux_sym_2427.aux_sym_3831
  split_ifs
  · exact le_of_nnreal_lem_68 (aux_le_lem_6105 η m i j _)
  · exact zero_le

theorem nnreal_eq_lem_40 {η : ℝ} (h : ℝ) (m i : ℕ) :
    (auxDef_12788 η m i).aux_sym_3831 h η = (5 : ℝ≥0) • (auxDef_3719 η m i).aux_sym_3831 h η := by
  funext j μ
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold aux_sym_2427.aux_sym_3831
  split_ifs
  · simp only [auxDef_3719]
    field_simp
  · simp

end aux_sym_10207.Base.AuxNs6398.AuxNs1891

namespace aux_sym_10207.Base.AuxNs6398

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter aux_sym_10207.Base

set_option maxHeartbeats 800000 in
open AuxNs1891 in
theorem log_le_lem_859 (hH : aux_sym_9833.expNnrealDef_4) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ) [NeZero N],
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R →
    ∀ (W : ℕ) [NeZero W], (W : ℝ) * sc.T ^ 10 ≤ N → (16 / ε) ^ m * sc.T ^ c ≤ W →
    ∀ (y : AuxStruct302 w (aux_sym_5838.Box fun _ : AuxStruct196 κ m => N)) (R' D o U δ e₁ S Λ e : ℝ),
      1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 0 ≤ o → 0 ≤ δ → 0 ≤ e₁ → 0 ≤ e →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → S ≤ sc.T ^ (1 / 1000 : ℝ) →
      sc.T ^ (1 / 1000 : ℝ) / 20 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      AuxNs243 y R' D o → AuxNs462 y S Λ e →
      AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_3719 η m α.2).aux_sym_3831 h η) y (3 * sc.n * Real.log sc.Y) U δ →
      (∀ ζ : ∀ α : AuxStruct196 κ m, ZmodDistLogStruct2 w sc W ((nnrealDef_30 kl aux_sym_2565 m α.2).aux_sym_3831 h η), (∀ α, ZmodNnrealStruct (ζ α)) →
        Le zmodDef_292 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) e₁) →
      AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_12788 η m α.2).aux_sym_3831 h η) (AuxStruct302.smul 5 (zmod_nnreal_aux_2 (1 / 5) (fun _ : AuxStruct196 κ m => W) y)) (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (5 * δ + aux_decl_302 sc 9) := by
  obtain ⟨aux_sym_6769, hC⟩ := aux_sym_10207.AuxNs259.aux_sym_6797.AuxNs1891.log_le_lem_811 hH
  refine ⟨aux_sym_6769, fun ce hce => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC ce hce
  refine ⟨0, c₁ + 10000, fun C c _ hc => ?_⟩
  intro B x w sc h η ε Θ m κ kl aux_sym_2565 N R _ H W _ h_step_31419 h_step_47706 y R' D o U δ e₁ S Λ e _ _ _ _ _ _ _ _ _ _ _ aux_sym_8118 aux_sym_3777
    _ _ h_step_40959 _
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_14704 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have hΘ : (100 : ℝ) ≤ Θ := H.aux_sym_1209
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_41210 : Θ ^ 10000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_step_36657 (by omega)) H.fld_2450
  have h_step_11765 : Θ ^ 10 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : ((Θ ^ 10) ^ 1000) ^ ((1000 : ℕ) : ℝ)⁻¹ = Θ ^ 10 :=
      Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    have e2 : (Θ ^ 10) ^ 1000 = Θ ^ 10000 := by rw [← pow_mul]
    rw [e2] at e1
    rw [← e1, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_le_rpow (by positivity) h_step_41210 (by positivity)
  have h_step_14798 : (10 : ℝ) ^ 20 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (100 : ℝ) ^ 10 ≤ Θ ^ 10 := pow_le_pow_left₀ (by norm_num) hΘ 10
    have e : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have h_step_39578 := log_le_lem_275 h_step_14798
  have h_step_8625 : Real.log sc.T = 1000 * Real.log (sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.log_rpow aux_sym_4786]; ring
  have h_step_7507 : Θ ^ 3 ≤ Θ ^ 10 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_16562 : (100 : ℝ) ≤ Θ ^ 9 := le_trans hΘ (le_self_pow₀ h_step_36657 (by norm_num))
  have h_step_30238 : 100 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e : Θ ^ 10 = Θ ^ 9 * Θ := by ring
    have := mul_le_mul_of_nonneg_right h_step_16562 (by linarith : (0 : ℝ) ≤ Θ)
    linarith
  have hST : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_step_50137 : aux_sym_7357.auxDef_12108 sc := H.aux_sym_4140
  have hcard : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ Θ * (2 * Θ) := by
    simp only [AuxStruct196, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hm : (m : ℝ) ≤ Θ := H.fld_2815
    have hκ : (κ : ℝ) ≤ Θ := H.fld_1792
    exact mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have hσ : (Fintype.card (AuxStruct196 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : Θ * (2 * Θ) ≤ Θ ^ 3 := by nlinarith
    linarith
  have hU' : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hθ : (1 / 5 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe]; push_cast; norm_num
  have h_step_54337 : (sc.T)⁻¹ ≤ ((1 / 5 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_step_49552
    have e : ((1 / 5 : ℝ≥0) : ℝ) = 1 / 5 := by push_cast; ring
    rw [e]; linarith
  have hη : 0 < η := H.hη
  have aux_sym_600 : η ≤ 1 / 50 := H.aux_sym_600
  have h_step_39700 : η⁻¹ ≤ sc.T - 1 := by linarith [H.fld_144]
  have hmn : m ≤ sc.n := H.aux_sym_2600
  have hm1 : 1 ≤ m := H.m_pos
  have aux_sym_2448 : ∀ α : AuxStruct196 κ m, (auxDef_3719 η m α.2).AuxNs149 m 0 (AuxNs5455.logDef_54 η) := fun α => aux_lem_25978 hη hm1 _
  have hp : ∀ (α : AuxStruct196 κ m) j μ, (auxDef_3719 η m α.2).aux_sym_3831 h η j μ ≤ 1 := fun α j μ =>
    aux_le_lem_3288 h m α.2 j μ
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have h_step_30850 : (0 : ℝ) < W := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne W))
  have h_step_23626 : (W : ℝ) ≤ N := le_trans (le_mul_of_one_le_right h_step_30850.le (one_le_pow₀ aux_sym_9572)) h_step_31419
  have hq4 : (W : ℝ) * sc.T ^ 4 ≤ N :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (Nat.cast_nonneg _)) h_step_31419
  have h_step_33088 : Real.log N ≤ Θ := H.aux_sym_9794
  have h_step_51167 : Real.log N + 30 * Real.log sc.T ≤ U := by linarith
  have h_step_40926 : sc.lo ≤ sc.Y := by
    obtain ⟨aux_sym_7730, h_step_50477⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
    exact ((sc.aux_sym_7862 aux_sym_7730 h_step_50477).1).trans (sc.aux_sym_7862 aux_sym_7730 h_step_50477).2
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) H.aux_sym_4392.fld_2143
  have h_step_17128 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
  have h_step_33416 : (h * sc.T) ^ c ≤ sc.Y := le_trans H.aux_sym_4392.aux_sym_4805 h_step_40926
  have h_step_40752 : 1 ≤ sc.Y := le_trans (one_le_pow₀ h_step_17128) h_step_33416
  have h_step_33655 : 0 < sc.Y := by linarith
  have h_step_5984 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_step_40752
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have h_step_34892 : ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q := by
    intro Q _ hQ
    have h_step_17208 : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
    have hpos : 0 < sc.Y ^ sc.n * (h * sc.T) ^ c := by positivity
    rw [← Real.log_le_log_iff hpos h_step_17208, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hc' : Real.log ((h * sc.T) ^ c) ≤ Real.log sc.Y := Real.log_le_log (by positivity) h_step_33416
    nlinarith [mul_nonneg (sub_nonneg.2 hn1) h_step_5984]
  have aux_sym_10492 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ z, z ≤ 1 → f z ≤ 1) →
      ∀ (gg : ℕ → ℝ → ℝ≥0) (α : AuxStruct196 κ m),
      (∀ j μ, gg j μ = f ((auxDef_3719 η m α.2).aux_sym_3831 h η j μ)) →
      ∀ (Q : ℕ) [NeZero Q], 3 * sc.n * Real.log sc.Y ≤ Real.log Q → Real.log Q ≤ sc.T →
      Nonempty (w.AuxNs3805 sc Q gg) := by
    intro f hf aux_sym_706 hf1 gg α hg Q _ hQ h_step_28002
    have aux_sym_1561 : gg = fun j μ => f ((auxDef_3719 η m α.2).aux_sym_3831 h η j μ) :=
      funext fun j => funext fun μ => hg j μ
    subst aux_sym_1561
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => f (auxDef_3719 η m α.2 j k))
      H.aux_sym_4392 hη aux_sym_600 h_step_39700 hmn (of_nnreal_lem_379 (aux_sym_2448 α) f hf aux_sym_706 hf1)).1 Q (h_step_34892 Q hQ) h_step_28002
    rwa [eq_of_nnreal_lem_289 _ _ aux_sym_706] at key
  have hex : ∀ (Q : AuxStruct196 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) ((auxDef_3719 η m α.2).aux_sym_3831 h η)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun j μ => min ((auxDef_3719 η m α.2).aux_sym_3831 h η j μ) (1 / 5))) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun j μ => (auxDef_3719 η m α.2).aux_sym_3831 h η j μ - 1 / 5)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (auxDef_3719 η m α.2).aux_sym_3831 h η)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • ((auxDef_3719 η m α.2).aux_sym_3831 h η +
          fun j μ => min ((auxDef_3719 η m α.2).aux_sym_3831 h η j μ) (1 / 5)))) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • ((auxDef_3719 η m α.2).aux_sym_3831 h η +
          fun j μ => (auxDef_3719 η m α.2).aux_sym_3831 h η j μ - 1 / 5))) := by
    intro Q _ _ h_step_28002 α
    have h_step_17494 := (h_step_28002 α).1
    have h_step_31693 : Real.log (Q α) ≤ sc.T := by linarith [(h_step_28002 α).2]
    refine ⟨aux_sym_10492 (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => min z (1 / 5)) (fun _ _ h_step_45611 => min_le_min_right _ h_step_45611) (min_eq_left (by positivity))
        (fun z hz => (min_le_left _ _).trans hz) _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => z - 1 / 5) (fun _ _ h_step_45611 => tsub_le_tsub_right h_step_45611 _) (zero_tsub _)
        (fun z hz => tsub_le_self.trans hz) _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => (1 / 2 : ℝ≥0) * z) (fun _ _ h_step_45611 => by dsimp only; gcongr) (mul_zero _)
        (fun z hz => nnreal_le_lem_48 (hz.trans one_le_two)) _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => (1 / 2 : ℝ≥0) * (z + min z (1 / 5)))
        (fun _ _ h_step_45611 => by dsimp only; gcongr) (by simp)
        (fun z hz => nnreal_le_lem_48 ((add_le_add hz ((min_le_left _ _).trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693,
      aux_sym_10492 (fun z => (1 / 2 : ℝ≥0) * (z + (z - 1 / 5)))
        (fun _ _ h_step_45611 => by dsimp only; gcongr) (by simp)
        (fun z hz => nnreal_le_lem_48 ((add_le_add hz (tsub_le_self.trans hz)).trans_eq one_add_one_eq_two))
        _ α (fun _ _ => rfl) (Q α) h_step_17494 h_step_31693⟩
  have hcell : ∀ α : AuxStruct196 κ m, ∃ ζ : ZmodDistLogStruct2 w sc W
      (fun j μ => (auxDef_3719 η m α.2).aux_sym_3831 h η j μ - 1 / 5), aux_sym_7357.ZmodNnrealStruct ζ := by
    intro α
    have hε0 : 0 < ε := H.ε_pos
    have h5 : (5 : ℝ) ≤ 16 / ε := by
      rw [le_div_iff₀ hε0]; linarith [H.aux_sym_4997]
    have key := (hc₁ c (by omega) B x w sc h η m (fun j k => auxDef_3719 η m α.2 j k - 1 / 5)
      H.aux_sym_4392 hη aux_sym_600 h_step_39700 hmn (of_nnreal_lem_379 (aux_sym_2448 α) (fun z => z - 1 / 5) (fun _ _ h_step_45611 => tsub_le_tsub_right h_step_45611 _)
        (zero_tsub _) (fun z hz => tsub_le_self.trans hz))).2 W ?_ ?_
    · rwa [eq_of_nnreal_lem_289 _ (fun z => z - 1 / 5) (zero_tsub _)] at key
    · exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h5 m) (by positivity)) h_step_47706
    · have := Real.log_le_log h_step_30850 h_step_23626
      linarith
  have aux_sym_6793 := aux_sym_7357.log_of_zmod_nnreal_lem_10 (p := fun α : AuxStruct196 κ m => (auxDef_3719 η m α.2).aux_sym_3831 h η)
    (θ := (1 / 5 : ℝ≥0)) (q' := fun _ : AuxStruct196 κ m => W)
    h_step_50137 hσ hU' hθ h_step_54337 hp (fun _ => hq4) (fun _ => h_step_51167) y hex hcell h_step_40959
  have h_step_40401 : AuxNs6750 sc (fun α : AuxStruct196 κ m => (auxDef_3719 η m α.2).aux_sym_3831 h η)
      (zmod_nnreal_aux_2 (1 / 5) (fun _ : AuxStruct196 κ m => W) y) (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (δ + aux_decl_302 sc 4) := by
    convert aux_sym_6793 using 2 with α
    funext j μ
    exact (inf_of_le_left (aux_le_lem_4651 h m _ _ _)).symm
  have h_step_49787 : U - 10 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_3240 : ∀ (Q : AuxStruct196 κ m → ℕ) [∀ α, NeZero (Q α)], (∀ α, (N : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q α) ∧
        Real.log (Q α) ≤ U - 10 * Real.log sc.T + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) ((auxDef_3719 η m α.2).aux_sym_3831 h η)) := by
    intro Q _ _ h_step_28002 α
    exact aux_sym_10492 (fun z => z) monotone_id rfl (fun z hz => hz) _ α (fun _ _ => rfl) (Q α)
      (h_step_28002 α).1 (by linarith [(h_step_28002 α).2])
  have aux_sym_4295 := aux_sym_7357.of_zmod_log_lem_16 (q := fun _ : AuxStruct196 κ m => N) (y := zmod_nnreal_aux_2 (1 / 5) (fun _ : AuxStruct196 κ m => W) y)
    (p := fun α : AuxStruct196 κ m => (auxDef_3719 η m α.2).aux_sym_3831 h η) (lo := 3 * sc.n * Real.log sc.Y)
    (U := U - 10 * Real.log sc.T) (δ := δ + aux_decl_302 sc 4) h_step_50137 hσ h_step_49787 5
  have h_step_3251 := aux_sym_4295 h_step_3240
  have h_step_32319 := h_step_3251 h_step_40401
  have h_step_55675 : (fun α : AuxStruct196 κ m => (auxDef_12788 η m α.2).aux_sym_3831 h η) =
      fun α => (5 : ℝ≥0) • (auxDef_3719 η m α.2).aux_sym_3831 h η := by
    funext α
    exact nnreal_eq_lem_40 h m α.2
  rw [h_step_55675]
  refine aux_sym_5838.of_nnreal_lem_6 le_rfl ?_ h_step_32319
  have hb := aux_le_lem_4300 aux_sym_9572 (by linarith : (21 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
  have h4 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg aux_sym_4786.le _
  have h1 : 0 ≤ aux_sym_7357.aux_decl_302 sc 1 := by unfold aux_sym_7357.aux_decl_302; exact Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_6595 : ((5 : ℝ≥0) : ℝ) = 5 := by norm_num
  rw [aux_sym_6595]
  linarith

end aux_sym_10207.Base.AuxNs6398
