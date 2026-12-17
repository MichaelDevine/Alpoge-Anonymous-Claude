module
public import Proofs.Topology.ZmodFilterLog6
public import Proofs.Measure.MeasureExpLogLe3
public import Proofs.Measure.MeasurableMeasureExp13
public import Proofs.Finset.FinsetLe13

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.ExpLogNs27

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.Base

theorem of_log_lem_29 {η : ℝ} {m i kl aux_sym_2565 : ℕ} (hη : 0 < η) (hm : 1 ≤ m) (h_step_22961 : Real.log 2 / η ≤ aux_sym_2565) :
    (auxDef_12788 η m i).AuxNs149 m (-(kl : ℤ)) aux_sym_2565 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [auxDef_12788, AuxNs259.aux_sym_165]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h1 : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
      have h2 := div_le_div_of_nonneg_right (by linarith : (i : ℝ) + j ≤ i + j') hm0.le
      linarith
    · exact le_rfl
  · intro j k
    simp only [auxDef_12788, AuxNs259.aux_sym_165]
    split_ifs
    · rw [Real.toNNReal_le_one]
      have : 0 ≤ ((i : ℝ) + j) / m := by positivity
      linarith
    · exact zero_le_one
  · intro j k hj
    simp only [auxDef_12788, AuxNs259.aux_sym_165]
    split_ifs
    · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hm0]
      have h1 : (m : ℝ) ≤ j := by exact_mod_cast hj
      have h2 : (0 : ℝ) ≤ i := by positivity
      linarith
    · rfl
  · intro j k aux_sym_8036
    have hb : AuxNs259.expDef_75 η k := by
      by_contra hb
      exact aux_sym_8036 (by simp [auxDef_12788, hb])
    obtain ⟨h1, h2⟩ := hb
    constructor
    · have aux_sym_6142 : (0 : ℤ) ≤ k := by
        by_contra hk
        have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        linarith
      omega
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log (8 / 5) := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : Real.log (8 / 5) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
      have aux_sym_10106 : (k : ℝ) + 1 < Real.log 2 / η := by
        rw [lt_div_iff₀ hη]
        linarith
      have h7 : (k : ℝ) < ((aux_sym_2565 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h7

theorem log_le_lem_199 (hH : aux_sym_9833.expNnrealDef_4) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (C : ℕ) (B x : ℝ) (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (h η ε Θ : ℝ) (m κ kl aux_sym_2565 N R : ℕ),
    AuxNs3334 ce C c B x sc h η ε Θ m κ kl aux_sym_2565 N R →
    ∀ (Q : ℕ) [NeZero Q], (h * sc.T) ^ c ≤ Q → 3 * sc.n * Real.log sc.Y ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ i : ℕ, Nonempty (w.AuxNs3805 sc Q ((auxDef_12788 η m i).aux_sym_3831 h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 hH ce
  refine ⟨max (2 * cF) 1, fun c hc => ?_⟩
  intro C B x w sc h η ε Θ m κ kl aux_sym_2565 N R hS Q _ hQ h3 h_step_6634 i
  have h_step_35650 : 2 * cF ≤ c := le_trans (le_max_left _ _) hc
  have hcF : cF ≤ c := by omega
  have h_step_55044 := hS.aux_sym_4392
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_23650 : 1 ≤ h := le_trans (one_le_pow₀ aux_sym_9572) h_step_55044.fld_2143
  have aux_sym_8602 : 0 < h := hS.hh
  have h_step_17128 : 1 ≤ h * sc.T := by nlinarith
  have h_step_25833 : 0 < η := hS.hη
  have h_step_5704 : η ≤ 1 / 50 := hS.aux_sym_600
  have h_step_40752 : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.aux_sym_7409]; norm_num)
    have h1 := (sc.aux_sym_7862 P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ h_step_17128) h_step_55044.aux_sym_4805
    linarith [h1.1, h1.2]
  have h_step_41195 : aux_sym_5838.AuxNs5409.expDef_68 aux_sym_8602 h_step_25833 h_step_5704 (-(kl : ℤ)) (aux_sym_2565 : ℤ) = hS.aux_sym_7090 := by
    simp only [AuxNs3334.aux_sym_7090, expDef_50, aux_sym_5838.AuxNs5409.expDef_68]
    congr 1
    · push_cast
      ring_nf
    · first
        | omega
        | (rw [show ((aux_sym_2565 : ℤ) - -(kl : ℤ)) = ((kl + aux_sym_2565 : ℕ) : ℤ) by push_cast; ring]
           exact Int.toNat_natCast _)
  have h_step_51269 : hS.aux_sym_7090.β ≤ h := by
    simp only [AuxNs3334.aux_sym_7090, expDef_50]
    have aux_sym_8910 : (0 : ℝ) ≤ kl * η := by positivity
    have : Real.exp (-(kl * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have h_step_45916 : 0 < hS.aux_sym_7090.β := hS.aux_sym_7090.fld_2271
  have h_step_22961 : Real.log 2 / η ≤ aux_sym_2565 := by rw [hS.log_fld_28]; exact Nat.le_ceil _
  obtain ⟨hIs, hle, h_step_23016, -⟩ := aux_sym_5838.AuxNs5409.aux_ne_zero_lem_597 (auxDef_12788 η m i) (of_log_lem_29 h_step_25833 hS.m_pos h_step_22961)
    aux_sym_8602 h_step_25833 h_step_5704
  rw [h_step_41195] at h_step_23016
  have h_step_30743 : AuxNs5949 sc.n ((auxDef_12788 η m i).aux_sym_3831 h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hS.aux_sym_2600 hj)⟩
  have h_step_45884 : 0 ≤ hS.aux_sym_7090.β * sc.T := by positivity
  have hB : (hS.aux_sym_7090.β * sc.T) ^ cF ≤ (h * sc.T) ^ cF :=
    pow_le_pow_left₀ h_step_45884 (mul_le_mul_of_nonneg_right h_step_51269 (by linarith)) cF
  have hG : (hS.aux_sym_7090.β * sc.T) ^ cF ≤ sc.G := by
    rcases le_total (hS.aux_sym_7090.β * sc.T) 1 with h_step_22516 | h_step_42344
    · exact le_trans (pow_le_one₀ h_step_45884 h_step_22516) (le_trans (one_le_pow₀ h_step_17128) h_step_55044.fld_2759)
    · exact le_trans (pow_le_pow_right₀ h_step_42344 hcF) hS.aux_sym_8111
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne Q)
  have h_step_17208 : (0 : ℝ) < Q := by linarith
  have h_step_29079 : 0 < sc.Y ^ sc.n := by positivity
  have hA : (sc.Y ^ sc.n) ^ 3 ≤ (Q : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) h_step_17208, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have aux_sym_4104 : ((hS.aux_sym_7090.β * sc.T) ^ cF) ^ 2 ≤ (Q : ℝ) := by
    calc ((hS.aux_sym_7090.β * sc.T) ^ cF) ^ 2 ≤ ((h * sc.T) ^ cF) ^ 2 := pow_le_pow_left₀ (by positivity) hB 2
      _ = (h * sc.T) ^ (2 * cF) := by rw [← pow_mul, Nat.mul_comm cF 2]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_step_17128 h_step_35650
      _ ≤ Q := hQ
  have h_step_30366 : sc.Y ^ sc.n * (hS.aux_sym_7090.β * sc.T) ^ cF ≤ Q := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) h_step_17208.le ?_
    calc (sc.Y ^ sc.n * (hS.aux_sym_7090.β * sc.T) ^ cF) ^ 6
        = ((sc.Y ^ sc.n) ^ 3) ^ 2 * (((hS.aux_sym_7090.β * sc.T) ^ cF) ^ 2) ^ 3 := by ring
      _ ≤ (Q : ℝ) ^ 2 * (Q : ℝ) ^ 3 :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hA 2) (pow_le_pow_left₀ (by positivity) aux_sym_4104 3)
          (by positivity) (by positivity)
      _ = (Q : ℝ) ^ 5 := by ring
      _ ≤ (Q : ℝ) ^ 6 := pow_le_pow_right₀ h_step_8187 (by norm_num)
  have h_step_8625 : Real.log Q ≤ sc.T := by
    refine le_trans h_step_6634 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc hS.aux_sym_7090 (aux_sym_142.AuxNs1394.AuxNs2957.aux_lem_15531 hcF hS.wide) hG h_step_55044.aux_sym_3761 hS.fld_1356 _ Q h_step_30743 h_step_23016 hle
    h_step_30366 h_step_8625

end aux_sym_10207.Base.ExpLogNs27
