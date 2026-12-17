module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureExpLog2
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Measure.MeasurableMeasureExp13

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs3392

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs5455

open Classical

theorem aux_lem_24343 {σ₀ : Type} {η : ℝ} {m r : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hr : 1 ≤ r)
    (h_step_29959 : expDef_21 η m g) (a : σ₀) (l : ℕ) :
    (nnrealDef_104 r (g a) l).AuxNs149 m 0 ⌈Real.log 1.47 / η⌉ := by
  have hr' : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [nnrealDef_104]
    split_ifs with h1 h2 h2
    · apply div_le_div_of_nonneg_right _ hr'.le
      exact_mod_cast (by omega)
    all_goals first | positivity | exact le_rfl | (exfalso; omega)
  · intro j k
    simp only [nnrealDef_104]
    split_ifs with h1
    · rw [div_le_one hr']
      have : (5 * r + (r - (l + j)) - (l + j + 1 - g a k) : ℕ) ≤ 10 * r := by omega
      exact_mod_cast this
    · positivity
  · intro j k hj
    have : ¬ j < g a k := by have := h_step_29959.1 a k; omega
    simp [nnrealDef_104, this]
  · intro j k aux_sym_8036
    have hj : j < g a k := by
      by_contra hj
      exact aux_sym_8036 (by simp [nnrealDef_104, hj])
    obtain ⟨h1, h2⟩ := h_step_29959.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : (k : ℝ) + 1 ≤ Real.log 1.47 / η := by rw [le_div_iff₀ hη]; exact h3
      have h5 : ((k + 1 : ℤ) : ℝ) ≤ ⌈Real.log 1.47 / η⌉ := by
        push_cast
        exact le_trans h4 (Int.le_ceil _)
      have aux_sym_10106 : k + 1 ≤ ⌈Real.log 1.47 / η⌉ := by exact_mod_cast h5
      omega

theorem log_card_le_lem_54 (hH : expNnrealDef_4) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m g → 0 < η → η ≤ 1 / 10000 → aux_sym_7357.auxDef_12108 sc →
    ∀ (Q₀ : ℕ) [NeZero Q₀], sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ → Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (∀ α : σ₀ × Fin (r + 1), w.AuxNs3805 sc Q₀ ((nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 hH ce
  refine ⟨max cF 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g h_step_55044 h_step_49494 h1r hrm hmn h_step_29959 h_step_25833 h_step_21851 _ Q₀ _ h_step_38679 h_step_52877
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_55044.fld_2143
  have aux_sym_8602 : 0 < h := by linarith
  have h_step_17128 : 1 ≤ h * sc.T := by nlinarith
  have h_step_5704 : η ≤ 1 / 50 := by linarith
  have aux_sym_7601 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith [h_step_49494.ge]) (by omega)) h_step_49494.pow_le
  have h_step_38236 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_17128 hcF
  have h_step_40752 : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.aux_sym_7409]; norm_num)
    have h1 := (sc.aux_sym_7862 P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ h_step_17128) h_step_55044.aux_sym_4805
    linarith [h1.1, h1.2]
  set k₁ : ℤ := ⌈Real.log 1.47 / η⌉ with hk₁
  set aux_sym_8744 := aux_sym_5838.AuxNs5409.expDef_68 aux_sym_8602 h_step_25833 h_step_5704 0 k₁ with hgr
  have hβ : aux_sym_8744.β = h := by simp [aux_sym_8744, aux_sym_5838.AuxNs5409.expDef_68]
  have aux_sym_5417 : Real.log 1.47 ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.47)
    linarith
  have hx0 : 0 ≤ Real.log 1.47 / η := div_nonneg (Real.log_nonneg (by norm_num)) h_step_25833.le
  have h_step_3198 : 0 ≤ k₁ := Int.ceil_nonneg hx0
  have hK : (aux_sym_8744.K : ℝ) = k₁ := by
    simp only [aux_sym_8744, aux_sym_5838.AuxNs5409.expDef_68, sub_zero]
    exact_mod_cast Int.toNat_of_nonneg h_step_3198
  have h_step_49473 : (k₁ : ℝ) < Real.log 1.47 / η + 1 := Int.ceil_lt_add_one _
  have h_step_27380 : aux_sym_8744.η = η := by simp [aux_sym_8744, aux_sym_5838.AuxNs5409.expDef_68]
  have h_step_36235 : aux_sym_4585 cF sc aux_sym_8744 sc.T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, h_step_55044.fld_1650, ?_, h_step_55044.aux_sym_3345⟩
    · rw [hK]
      have h1 : Real.log 1.47 / η ≤ 1 / 2 * η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right aux_sym_5417 (inv_nonneg.2 h_step_25833.le)
      have h2 := h_step_49494.eta
      have h3 := h_step_49494.ge
      nlinarith
    · rw [hK, h_step_27380]
      have h1 : (k₁ : ℝ) * η ≤ 1 := by
        have : (k₁ : ℝ) * η < (Real.log 1.47 / η + 1) * η := mul_lt_mul_of_pos_right h_step_49473 h_step_25833
        rw [add_mul, div_mul_cancel₀ _ h_step_25833.ne'] at this
        linarith
      have h2 : Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      have h3 := Real.exp_one_lt_d9
      linarith
    · rw [hβ]; exact le_trans (pow_le_pow_right₀ aux_sym_9572 hcF) h_step_55044.fld_2143
    · rw [hβ]; exact le_trans h_step_38236 h_step_55044.aux_sym_4805
    · rw [hβ]; exact le_trans h_step_38236 h_step_55044.fld_1990
    · intro P hP
      obtain ⟨h1, h2⟩ := h_step_55044.thin P hP
      refine ⟨h1, le_trans h2 ?_⟩
      have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ aux_sym_9572 hcF)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (aux_sym_8744.β * sc.T) ^ cF ≤ sc.G := by rw [hβ]; exact le_trans h_step_38236 h_step_55044.fld_2759
  have hτ : aux_sym_8744.β⁻¹ ≤ sc.τ := by rw [hβ]; exact h_step_55044.fld_2017
  have hmn' : m ≤ sc.n := by exact_mod_cast hmn
  have h_step_30366 : sc.Y ^ sc.n * (aux_sym_8744.β * sc.T) ^ cF ≤ Q₀ := by
    rw [hβ]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ h_step_40752 (by omega)) h_step_38236 (by positivity)
      (by positivity)) h_step_38679
  have h_step_8625 : Real.log Q₀ ≤ sc.T := by
    refine le_trans h_step_52877 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨fun α => Classical.choice ?_⟩
  obtain ⟨hIs, hle, h_step_23016, -⟩ := aux_sym_5838.AuxNs5409.aux_ne_zero_lem_597 (nnrealDef_104 r (g α.1) α.2)
    (aux_lem_24343 h_step_25833 h1r h_step_29959 α.1 α.2) aux_sym_8602 h_step_25833 h_step_5704
  have h_step_30743 : AuxNs5949 sc.n ((nnrealDef_104 r (g α.1) α.2).aux_sym_3831 h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hmn' hj)⟩
  exact hF w sc aux_sym_8744 h_step_36235 hG h_step_55044.aux_sym_3761 hτ _ Q₀ h_step_30743 h_step_23016 hle h_step_30366 h_step_8625

end aux_sym_10207.AuxNs259.AuxNs3392
